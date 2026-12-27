// Modified for Venticorn.
use super::atom::Atom;
use serde::{Deserialize, Serialize};

/// An atomic head or a length-prefixed application in an argument position.
/// The span includes the marker, the head and every descendant.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub enum ThinTermComponent {
    #[serde(alias = "Composite")]
    Application {
        span: u16,
    },
    Atom(Atom),
}

use ThinTermComponent::{Application, Atom as Leaf};

/// A head followed by its arguments. Only nested applications carry markers.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(try_from = "Components")]
pub struct ThinTerm {
    components: Vec<ThinTermComponent>,
}

#[derive(Deserialize)]
struct Components {
    components: Vec<ThinTermComponent>,
}

impl TryFrom<Components> for ThinTerm {
    type Error = &'static str;
    fn try_from(value: Components) -> Result<Self, Self::Error> {
        Self::new(value.components)
    }
}

impl ThinTerm {
    /// Validate nested boundaries before any traversal, including on deserialization.
    pub fn new(components: Vec<ThinTermComponent>) -> Result<Self, &'static str> {
        if !matches!(components.first(), Some(Leaf(_))) {
            return Err("missing term head");
        }
        let mut ends = Vec::new();
        for (i, component) in components.iter().enumerate().skip(1) {
            while ends.last() == Some(&i) {
                ends.pop();
            }
            if let Application { span } = component {
                let limit = ends.last().copied().unwrap_or(components.len());
                if *span < 3
                    || usize::from(*span) > limit - i
                    || !matches!(components.get(i + 1), Some(Leaf(_)))
                {
                    return Err("invalid application span");
                }
                ends.push(i + usize::from(*span));
            }
        }
        Ok(Self { components })
    }

    pub fn atom(atom: Atom) -> Self {
        Self {
            components: vec![Leaf(atom)],
        }
    }
    pub fn components(&self) -> &[ThinTermComponent] {
        &self.components
    }
    pub fn get_head_atom(&self) -> &Atom {
        let Leaf(head) = &self.components[0] else {
            unreachable!("checked head")
        };
        head
    }
}

#[test]
fn validate_nested_spans_on_input() {
    let a = Leaf(Atom::True);
    let mark = |span| Application { span };
    for input in [
        vec![],
        vec![mark(3), a, a],
        vec![a, mark(0)],
        vec![a, mark(2), a],
        vec![a, mark(4), a, a],
        vec![a, mark(3), mark(3), a],
        vec![a, mark(4), a, mark(3), a, a],
    ] {
        assert!(ThinTerm::new(input).is_err());
    }
    let t = ThinTerm::new(vec![a, mark(5), a, mark(3), a, a, a]).unwrap();
    let encoded = serde_json::to_string(&t).unwrap();
    assert_eq!(serde_json::from_str::<ThinTerm>(&encoded).unwrap(), t);
    assert!(
        serde_json::from_str::<ThinTerm>(&encoded.replace("\"span\":3", "\"span\":0")).is_err()
    );
}

use super::atom::AtomId;
use super::local_context::LocalContext;
use super::symbol::Symbol;
use super::symbol_table::SymbolTable;
use crate::term::ClosedType;
#[cfg(test)]
use crate::term::BOOL;

impl ThinTerm {
    pub fn is_atomic(&self) -> bool {
        self.components.len() == 1
    }
    pub fn is_true(&self) -> bool {
        self.is_atomic() && *self.get_head_atom() == Atom::True
    }
    pub fn atomic_variable(&self) -> Option<AtomId> {
        match self.components.as_slice() {
            [Leaf(Atom::Variable(i))] => Some(*i),
            _ => None,
        }
    }
    pub fn is_variable(&self) -> bool {
        self.atomic_variable().is_some()
    }
    pub fn has_variable(&self, index: AtomId) -> bool {
        self.iter_atoms().any(|a| *a == Atom::Variable(index))
    }
    pub fn has_any_variable(&self) -> bool {
        self.iter_atoms().any(Atom::is_variable)
    }
    pub fn has_scoped_constant(&self) -> bool {
        self.iter_atoms().any(Atom::is_scoped_constant)
    }
    pub fn has_synthetic(&self) -> bool {
        self.iter_atoms()
            .any(|a| matches!(a, Atom::Symbol(Symbol::Synthetic(_))))
    }
    pub fn atom_count(&self) -> usize {
        self.iter_atoms().filter(|a| **a != Atom::True).count()
    }
    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> {
        self.components.iter().filter_map(|c| match c {
            Leaf(a) => Some(a),
            _ => None,
        })
    }
    pub fn num_args(&self) -> usize {
        self.iter_args().count()
    }
    pub fn max_variable(&self) -> Option<AtomId> {
        self.iter_atoms()
            .filter_map(|a| match a {
                Atom::Variable(i) => Some(*i),
                _ => None,
            })
            .max()
    }
    pub fn least_unused_variable(&self) -> usize {
        self.max_variable().map_or(0, |x| usize::from(x) + 1)
    }

    pub fn replace_atom(&self, old: &Atom, new: &Atom) -> Self {
        let mut out = self.clone();
        for c in &mut out.components {
            if *c == Leaf(*old) {
                *c = Leaf(*new);
            }
        }
        out
    }

    pub fn remap_variables(&self, map: &[AtomId]) -> Result<Self, &'static str> {
        let mut out = self.clone();
        for c in &mut out.components {
            if let Leaf(Atom::Variable(i)) = c {
                *i = *map.get(usize::from(*i)).ok_or("missing variable mapping")?;
            }
        }
        Ok(out)
    }

    /// Splice a partial application directly into a head position. In an
    /// argument position wrap it in a span, then resize all enclosing spans.
    pub fn replace_variable(&self, id: AtomId, value: &Self) -> Result<Self, &'static str> {
        self.substitute(|v| (v == id).then_some(value))
    }
    /// Simultaneous substitution. Newly inserted variables are already in output scope.
    pub fn replace_variables(
        &self,
        values: &super::variable_map::Bindings<Self>,
    ) -> Result<Self, &'static str> {
        self.substitute(|v| values.get_mapping(v))
    }
    fn substitute<'a>(
        &self,
        lookup: impl Fn(AtomId) -> Option<&'a Self>,
    ) -> Result<Self, &'static str> {
        let mut out = Vec::with_capacity(self.components.len());
        let mut open = Vec::<(usize, usize)>::new();
        for (i, &component) in self.components.iter().enumerate() {
            match component {
                Application { span } => {
                    open.push((i + usize::from(span), out.len()));
                    out.push(component);
                }
                Leaf(Atom::Variable(v)) => {
                    if let Some(value) = lookup(v) {
                        let head = i == 0 || matches!(self.components[i - 1], Application { .. });
                        if !head && !value.is_atomic() {
                            let span = u16::try_from(value.components.len() + 1)
                                .map_err(|_| "application span overflow")?;
                            out.push(Application { span });
                        }
                        out.extend_from_slice(value.components());
                    } else {
                        out.push(component);
                    }
                }
                _ => out.push(component),
            }
            while open.last().is_some_and(|(end, _)| *end == i + 1) {
                let (_, start) = open.pop().unwrap();
                let span =
                    u16::try_from(out.len() - start).map_err(|_| "application span overflow")?;
                out[start] = Application { span };
            }
        }
        Self::new(out)
    }

    pub(super) fn head_type(
        head: Atom,
        context: &LocalContext,
        table: &SymbolTable,
    ) -> Result<ClosedType, &'static str> {
        let id = match head {
            Atom::Variable(i) => context
                .get_var_type(usize::from(i))
                .ok_or("unbound variable")?,
            Atom::Symbol(s) => table.symbol_type(s).ok_or("unknown symbol")?,
        };
        table.try_get_type(id).ok_or("unknown type")?;
        Ok(id)
    }

    pub fn get_head_type(
        &self,
        context: &LocalContext,
        table: &SymbolTable,
    ) -> Result<ClosedType, &'static str> {
        Self::head_type(*self.get_head_atom(), context, table)
    }

    /// Reconstruct each typed node for the checked conversion boundary.
    pub fn materialize(
        &self,
        context: &LocalContext,
        table: &SymbolTable,
    ) -> Result<crate::term::Term, &'static str> {
        use crate::term::Term;
        let mut terms = Vec::<Term>::new();
        self.resolve(context, table, |head, head_type, result, arity| {
            let args = terms.split_off(terms.len() - arity);
            terms.push(Term::new(result, head_type, head, args));
        })?;
        terms.pop().ok_or("missing root")
    }

    /// Walk from the leaves up, with one stack entry per open application.
    /// The result of a partial application must already exist in this store.
    pub fn get_term_type(
        &self,
        context: &LocalContext,
        table: &SymbolTable,
    ) -> Result<ClosedType, &'static str> {
        self.resolve(context, table, |_, _, _, _| {})
    }
    fn resolve(
        &self,
        context: &LocalContext,
        table: &SymbolTable,
        mut visit: impl FnMut(Atom, ClosedType, ClosedType, usize),
    ) -> Result<ClosedType, &'static str> {
        let root = self.get_head_type(context, table)?;
        // Keep both the original head and the remaining type. A partial
        // application needs the former for reconstruction and the latter for checking.
        let mut stack = vec![(
            self.components.len(),
            *self.get_head_atom(),
            root,
            0usize,
            root,
        )];
        let mut i = 1;
        loop {
            let &(end, atom, head, arity, ty) = stack.last().unwrap();
            let result = if i == end {
                stack.pop();
                visit(atom, head, ty, arity);
                if stack.is_empty() {
                    return Ok(ty);
                }
                ty
            } else {
                match self.components[i] {
                    Application { span } => {
                        let Leaf(a) = self.components[i + 1] else {
                            unreachable!("checked head")
                        };
                        // The typed representation owns nested arguments recursively.
                        if stack.len() >= 256 {
                            return Err("application nesting limit");
                        }
                        let head = Self::head_type(a, context, table)?;
                        stack.push((i + usize::from(span), a, head, 0, head));
                        i += 2;
                        continue;
                    }
                    Leaf(a) => {
                        i += 1;
                        let ty = Self::head_type(a, context, table)?;
                        visit(a, ty, ty, 0);
                        ty
                    }
                }
            };
            let (_, _, _, n, residual) = stack.last_mut().unwrap();
            *residual = table.type_store().apply_argument(*residual, result)?;
            *n += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acorn_type::AcornType;
    #[test]
    fn applied_variables_resize_both_spines() {
        let x = Leaf(Atom::Variable(0));
        let f = Leaf(Atom::Variable(1));
        let a = Leaf(Atom::True);
        let span = |span| Application { span };
        let term = ThinTerm::new(vec![x, span(3), x, x, a]).unwrap();
        let value = ThinTerm::new(vec![f, a]).unwrap();
        let result = term.replace_variable(0, &value).unwrap();
        assert_eq!(
            result.components(),
            &[f, a, span(6), f, a, span(3), f, a, a]
        );
        assert_eq!(result.num_args(), 3);
        assert!(!result.has_variable(0));
        assert!(result.remap_variables(&[1]).is_err());
        assert_eq!(
            ThinTerm::atom(Atom::Variable(u16::MAX)).least_unused_variable(),
            65536
        );
        let huge = ThinTerm::new(vec![a; 65535]).unwrap();
        assert!(term.replace_variable(0, &huge).is_err());
    }

    #[test]
    fn checked_applications_require_a_known_signature_and_matching_arguments() {
        let mut table = SymbolTable::new();
        let ty = table.add_type(&AcornType::new_functional(
            vec![AcornType::Bool],
            AcornType::Bool,
        ));
        let f = Leaf(Atom::Symbol(table.declare_synthetic(ty).unwrap()));
        let a = Leaf(Atom::True);
        let v = Leaf(Atom::Variable(0));
        let ctx = LocalContext::new(vec![ty]);
        let nested = ThinTerm::new(vec![f, Application { span: 3 }, v, a]).unwrap();
        assert_eq!(nested.get_term_type(&ctx, &table), Ok(BOOL));
        assert!(nested
            .get_term_type(&LocalContext::empty(), &table)
            .is_err());
        for parts in [
            vec![a, a],
            vec![f, v],
            vec![f, a, a],
            vec![Leaf(Atom::Symbol(Symbol::Synthetic(9)))],
        ] {
            assert!(ThinTerm::new(parts)
                .unwrap()
                .get_term_type(&ctx, &table)
                .is_err());
        }
    }
}

use std::cmp::Ordering;
impl ThinTerm {
    fn weight<const COUNT: bool>(&self) -> super::ordering::Weight {
        let mut w = super::ordering::Weight::default();
        for a in self.iter_atoms() {
            w.add::<COUNT>(*a);
        }
        w
    }
    pub fn kbo_cmp(&self, other: &Self) -> Ordering {
        self.weight::<true>()
            .compare::<true>(&other.weight::<true>())
    }
    pub fn extended_kbo_cmp(&self, other: &Self) -> Ordering {
        self.weight::<false>()
            .compare::<false>(&other.weight::<false>())
            .then_with(|| self.partial_key().cmp(other.partial_key()))
            .then_with(|| other.iter_atoms().cmp(self.iter_atoms()))
    }
    // For equal partial keys only variable indices can differ. Compare those
    // in reverse preorder, matching the typed term tie break.
    fn partial_key(&self) -> impl Iterator<Item = (Atom, std::cmp::Reverse<usize>)> + '_ {
        self.components.iter().enumerate().filter_map(|(i, c)| {
            let Leaf(mut a) = *c else { return None };
            if matches!(a, Atom::Variable(_)) {
                a = Atom::Variable(0);
            }
            let end = if i == 0 {
                self.components.len()
            } else if let Application { span } = self.components[i - 1] {
                i - 1 + usize::from(span)
            } else {
                i + 1
            };
            let mut arity = 0;
            let mut next = i + 1;
            while next < end {
                arity += 1;
                next += match self.components[next] {
                    Application { span } => usize::from(span),
                    _ => 1,
                };
            }
            Some((a, std::cmp::Reverse(arity)))
        })
    }
}
#[test]
fn repeated_variables_keep_exact_multiplicities() {
    let x = Leaf(Atom::Variable(0));
    let mut many = vec![x; 257];
    let one = ThinTerm::atom(Atom::Variable(0));
    let repeated = ThinTerm::new(many.clone()).unwrap();
    many[0] = Leaf(Atom::new("g2"));
    let heavier = ThinTerm::new(many).unwrap();
    assert_eq!(heavier.kbo_cmp(&one), Ordering::Greater);
    assert_eq!(heavier.kbo_cmp(&repeated), Ordering::Equal);
    assert_eq!(heavier.extended_kbo_cmp(&repeated), Ordering::Greater);
    let args = vec![crate::term::Term::parse("x0"); 256];
    let typed = crate::term::Term::new(
        crate::term::EMPTY,
        crate::term::EMPTY,
        Atom::new("g2"),
        args,
    );
    assert_eq!(
        typed.kbo_cmp(&crate::term::Term::parse("x0")),
        Ordering::Greater
    );
}

/// Borrow a validated term without copying its descendants.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct ThinTermRef<'a> {
    components: &'a [ThinTermComponent],
}
impl ThinTerm {
    pub fn as_ref(&self) -> ThinTermRef<'_> {
        ThinTermRef {
            components: &self.components,
        }
    }
    pub fn iter_args(&self) -> ThinTermRefArgsIterator<'_> {
        self.as_ref().iter_args()
    }
    pub fn get_arg(&self, index: usize) -> Option<ThinTermRef<'_>> {
        self.as_ref().get_arg(index)
    }
}
impl<'a> ThinTermRef<'a> {
    pub fn get_arg(self, index: usize) -> Option<Self> {
        self.iter_args().nth(index)
    }
    pub fn get_term_at_path(self, path: &[usize]) -> Option<Self> {
        path.iter().try_fold(self, |t, &i| t.get_arg(i))
    }
    pub fn is_atomic(self) -> bool {
        self.components.len() == 1
    }
    pub fn get_head_atom(self) -> &'a Atom {
        let Leaf(a) = &self.components[0] else {
            unreachable!("validated head")
        };
        a
    }
    pub fn iter_args(self) -> ThinTermRefArgsIterator<'a> {
        ThinTermRefArgsIterator(&self.components[1..])
    }
    pub fn iter_atoms(self) -> impl Iterator<Item = &'a Atom> {
        self.components
            .iter()
            .filter_map(|c| if let Leaf(a) = c { Some(a) } else { None })
    }
    pub fn to_owned(self) -> ThinTerm {
        ThinTerm {
            components: self.components.to_vec(),
        }
    }
}
pub struct ThinTermRefArgsIterator<'a>(&'a [ThinTermComponent]);
impl<'a> Iterator for ThinTermRefArgsIterator<'a> {
    type Item = ThinTermRef<'a>;
    fn next(&mut self) -> Option<Self::Item> {
        let (skip, len) = match self.0.first()? {
            Application { span } => (1, usize::from(*span)),
            Leaf(_) => (0, 1),
        };
        let (child, rest) = self.0.split_at(len);
        self.0 = rest;
        Some(ThinTermRef {
            components: &child[skip..],
        })
    }
}
#[test]
fn arguments_share_the_original_buffer() {
    let t = ThinTerm::new(vec![
        Leaf(Atom::new("g0")),
        Application { span: 3 },
        Leaf(Atom::new("c1")),
        Leaf(Atom::True),
    ])
    .unwrap();
    let nested = t.get_arg(0).unwrap();
    assert!(std::ptr::eq(
        nested.components.as_ptr(),
        t.components[2..].as_ptr()
    ));
    assert_eq!(
        nested.iter_args().next().unwrap().get_head_atom(),
        &Atom::True
    );
    assert!(t.get_arg(1).is_none());
}

impl std::fmt::Display for ThinTermRef<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Emit closing parentheses iteratively even for deeply nested input.
        let mut ends = Vec::new();
        for (i, c) in self.components.iter().enumerate() {
            let end = if i == 0 {
                self.components.len()
            } else if let Application { span } = self.components[i - 1] {
                i - 1 + usize::from(span)
            } else {
                i + 1
            };
            if i > 0
                && !matches!(self.components[i - 1], Application { .. })
                && (i >= 2 && !matches!(self.components[i - 2], Application { .. }))
            {
                f.write_str(", ")?;
            }
            if let Leaf(a) = c {
                write!(f, "{a}")?;
                if end > i + 1 {
                    f.write_str("(")?;
                    ends.push(end);
                }
            }
            while ends.last() == Some(&(i + 1)) {
                f.write_str(")")?;
                ends.pop();
            }
        }
        Ok(())
    }
}
impl std::fmt::Display for ThinTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_ref().fmt(f)
    }
}
#[test]
fn display_uses_sibling_boundaries() {
    let t = ThinTerm::new(vec![
        Leaf(Atom::new("g0")),
        Application { span: 4 },
        Leaf(Atom::new("c1")),
        Leaf(Atom::True),
        Leaf(Atom::new("x0")),
        Leaf(Atom::new("c2")),
    ])
    .unwrap();
    assert_eq!(t.to_string(), "g0(c1(true, x0), c2)");
}

impl ThinTerm {
    /// Parse the kernel display notation. Names and types are resolved separately.
    pub fn try_parse(s: &str) -> Result<Self, &'static str> {
        let mut out = Vec::new();
        let mut rest = s.trim();
        let mut frames = Vec::new();
        loop {
            let n = rest.find(['(', ')', ',']).unwrap_or(rest.len());
            let atom = Atom::parse(&rest[..n]).ok_or("invalid atom")?;
            rest = rest[n..].trim_start();
            if let Some(tail) = rest.strip_prefix('(') {
                if !out.is_empty() {
                    out.push(Application { span: 0 });
                }
                frames.push(out.len());
                out.push(Leaf(atom));
                rest = tail.trim_start();
                continue;
            }
            out.push(Leaf(atom));
            while let Some(tail) = rest.strip_prefix(')') {
                let start = frames.pop().ok_or("unmatched close")?;
                if start > 0 {
                    let span = u16::try_from(out.len() - start + 1)
                        .map_err(|_| "application span overflow")?;
                    out[start - 1] = Application { span };
                }
                rest = tail.trim_start();
            }
            if rest.is_empty() && frames.is_empty() {
                return Self::new(out);
            }
            if frames.is_empty() {
                return Err("trailing term");
            }
            rest = rest
                .strip_prefix(',')
                .ok_or("expected comma or closing parenthesis")?
                .trim_start();
        }
    }
    pub fn parse(s: &str) -> Self {
        Self::try_parse(s).expect("invalid compact term")
    }
}
#[test]
fn parse_nested_applications_without_ambiguous_suffixes() {
    let s = "g5(c0(x1), g9(true, m1(x65535)))";
    assert_eq!(ThinTerm::try_parse(s).unwrap().to_string(), s);
    for bad in [
        "", "g0(", "c1()", "x0(x0,)", "x0, x1", "x1(c2))", "g1(g2)g3", "λ",
    ] {
        assert!(ThinTerm::try_parse(bad).is_err(), "{bad}");
    }
}

impl ThinTerm {
    pub fn get_head_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<ClosedType, &'static str> {
        self.get_head_type(local, kernel)
    }
    pub fn get_term_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<ClosedType, &'static str> {
        self.get_term_type(local, kernel)
    }
}

impl ThinTerm {
    /// Encode a typed tree after its annotations have been checked by the caller.
    pub(super) fn encode(term: &crate::term::Term) -> Result<Self, &'static str> {
        fn append(
            out: &mut Vec<ThinTermComponent>,
            t: &crate::term::Term,
            depth: usize,
        ) -> Result<(), &'static str> {
            if depth > 256 {
                return Err("application nesting limit");
            }
            out.push(Leaf(t.head()));
            for arg in t.args() {
                let start = out.len();
                if !arg.is_atomic() {
                    out.push(Application { span: 0 });
                }
                append(out, arg, depth + 1)?;
                if !arg.is_atomic() {
                    out[start] = Application {
                        span: u16::try_from(out.len() - start)
                            .map_err(|_| "application too large")?,
                    };
                }
            }
            Ok(())
        }
        let mut components = Vec::new();
        append(&mut components, term, 0)?;
        Self::new(components)
    }
}

impl ThinTerm {
    pub fn new_true() -> Self {
        Self::atom(Atom::True)
    }
    pub fn new_variable(id: AtomId) -> Self {
        Self::atom(Atom::Variable(id))
    }

    pub fn collect_vars(
        &self,
        local: &LocalContext,
    ) -> Result<Vec<(AtomId, ClosedType)>, &'static str> {
        self.iter_atoms()
            .filter_map(|a| match a {
                Atom::Variable(i) => Some(*i),
                _ => None,
            })
            .map(|i| Ok((i, local.get_var_type(i.into()).ok_or("unbound variable")?)))
            .collect()
    }

    pub fn with_variable_prefix(
        &self,
        prefix: &super::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        let mut result = self.clone();
        for c in &mut result.components {
            if let Leaf(atom) = c {
                *atom = prefix.convert(*atom)?;
            }
        }
        Ok(result)
    }
}
#[test]
fn substitution_does_not_rewrite_inserted_variables() {
    let mut m = super::variable_map::Bindings::new();
    m.set(0, ThinTerm::parse("c1(x1)"));
    m.set(1, ThinTerm::parse("c2(c3)"));
    let t = ThinTerm::parse("c0(x0(x1), x0, c4(x2))");
    let r = t.replace_variables(&m).unwrap();
    assert_eq!(r, ThinTerm::parse("c0(c1(x1, c2(c3)), c1(x1), c4(x2))"));
}

impl ThinTerm {
    pub fn get_term_at_path(&self, path: &[usize]) -> Option<ThinTermRef<'_>> {
        self.as_ref().get_term_at_path(path)
    }

    pub fn from_spine(mut spine: impl Iterator<Item = Self>) -> Result<Self, &'static str> {
        let mut t = spine.next().ok_or("empty application spine")?;
        for arg in spine {
            if !arg.is_atomic() {
                let span = u16::try_from(arg.components.len() + 1)
                    .map_err(|_| "application span overflow")?;
                t.components.push(Application { span });
            }
            t.components.extend(arg.components);
        }
        Ok(t)
    }

    /// Replace one encoded argument range and adjust only enclosing markers.
    pub fn replace_at_path(&self, path: &[usize], replacement: Self) -> Result<Self, &'static str> {
        if path.is_empty() {
            return Ok(replacement);
        }
        let mut ancestors = Vec::with_capacity(path.len() - 1);
        let mut start = 0;
        let mut end = self.components.len();
        for (depth, &index) in path.iter().enumerate() {
            start += 1;
            for _ in 0..index {
                if start >= end {
                    return Err("invalid argument path");
                }
                start += match self.components[start] {
                    Leaf(_) => 1,
                    Application { span } => usize::from(span),
                };
            }
            if start >= end {
                return Err("invalid argument path");
            }
            end = start
                + match self.components[start] {
                    Leaf(_) => 1,
                    Application { span } => usize::from(span),
                };
            if depth + 1 < path.len() {
                if !matches!(self.components[start], Application { .. }) {
                    return Err("invalid argument path");
                }
                ancestors.push(start);
                start += 1;
            }
        }
        let len = replacement.components.len() + usize::from(!replacement.is_atomic());
        let mut out = Vec::with_capacity(self.components.len() - (end - start) + len);
        out.extend_from_slice(&self.components[..start]);
        for i in ancestors {
            let Application { span } = out[i] else {
                unreachable!()
            };
            let span = u16::try_from(usize::from(span) - (end - start) + len)
                .map_err(|_| "application span overflow")?;
            out[i] = Application { span };
        }
        if len > 1 {
            out.push(Application {
                span: u16::try_from(len).map_err(|_| "application span overflow")?,
            });
        }
        out.extend(replacement.components);
        out.extend_from_slice(&self.components[end..]);
        Ok(Self { components: out })
    }
}
#[test]
fn path_replacement_resizes_only_enclosing_applications() {
    let t = ThinTerm::parse("c0(c1(x0, c2), c4)");
    let arg = ThinTerm::parse("c3(c6, c5)");
    assert_eq!(
        t.get_term_at_path(&[0, 1]).unwrap().to_owned(),
        ThinTerm::parse("c2")
    );
    assert!(t.replace_at_path(&[0, 2], arg.clone()).is_err());
    assert_eq!(
        t.replace_at_path(&[0, 0], arg).unwrap(),
        ThinTerm::parse("c0(c1(c3(c6, c5), c2), c4)")
    );
}

impl ThinTerm {
    pub fn parse_with_context(
        s: &str,
        local: &LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let term = Self::try_parse(s)?;
        term.get_term_type_with_context(local, kernel)?;
        Ok(term)
    }
}

#[test]
fn nested_argument_heads_and_order_agree_with_typed_trees() {
    use crate::term::Term;
    let a = "c0(c1(c2), c4(x0, c5(c6)), c7)";
    let b = "c0(c1(c3), c4(x0, c5(c6)), c7)";
    let left = ThinTerm::parse(a);
    let right = ThinTerm::parse(b);
    let args: Vec<_> = left.iter_args().map(|a| a.to_owned()).collect();
    assert_eq!(
        args,
        ["c1(c2)", "c4(x0, c5(c6))", "c7"].map(ThinTerm::parse)
    );
    assert_eq!(
        left.get_arg(1)
            .unwrap()
            .iter_args()
            .nth(1)
            .unwrap()
            .get_head_atom(),
        ThinTerm::parse("c5").get_head_atom()
    );
    assert_eq!(
        left.extended_kbo_cmp(&right),
        Term::parse(a).extended_kbo_cmp(&Term::parse(b))
    );
    assert_ne!(left.extended_kbo_cmp(&right), std::cmp::Ordering::Equal);
}

impl ThinTerm {
    pub fn normalize_var_ids_with_types(
        &mut self,
        local: &LocalContext,
    ) -> Result<LocalContext, &'static str> {
        let (slots, out) = local.variable_projection(self.iter_atoms())?;
        *self = self.remap_variables(&slots)?;
        Ok(out)
    }
}
#[test]
fn applied_variable_projection_matches_typed_order() {
    use crate::acorn_type::AcornType;
    let mut k = super::kernel_context::KernelContext::new();
    let f = k.add_type(&AcornType::new_functional(
        vec![AcornType::Bool],
        AcornType::Bool,
    ));
    let scope = LocalContext::new(vec![BOOL, BOOL, f]);
    let mut t = ThinTerm::parse_with_context("x2(x0)", &scope, &k).unwrap();
    let mut typed = t.materialize(&scope, &k).unwrap();
    let out = t.normalize_var_ids_with_types(&scope).unwrap();
    assert_eq!(out, typed.normalize_var_ids_with_types(&scope).unwrap());
    assert_eq!(t.materialize(&out, &k).unwrap(), typed);
    assert_eq!(out.types(), vec![f, BOOL]);
}

#[test]
fn replacing_a_leaf_with_an_application_keeps_its_siblings() {
    let replacement = ThinTerm::parse("c2(c3, c4)");
    for (input, expected) in [
        ("c0(x0)", "c0(c2(c3, c4))"),
        ("c0(c1(x0, x0), c5)", "c0(c1(c2(c3, c4), c2(c3, c4)), c5)"),
        ("x0(x0)", "c2(c3, c4, c2(c3, c4))"),
    ] {
        let output = ThinTerm::parse(input)
            .replace_variable(0, &replacement)
            .unwrap();
        assert_eq!(output, ThinTerm::parse(expected));
        assert_eq!(output.iter_args().count(), output.num_args());
    }
}

#[test]
fn inspect_paths_relative_to_a_borrowed_argument() {
    let t = ThinTerm::parse("c0(c1, c2(c3, c4(x0)))");
    let arg = t.get_arg(1).unwrap();
    let leaf = arg.get_term_at_path(&[1, 0]).unwrap();
    assert!(leaf.is_atomic());
    assert!(std::ptr::eq(
        leaf.get_head_atom(),
        t.iter_atoms().last().unwrap()
    ));
    assert!(arg.get_term_at_path(&[1, 1]).is_none());
}

#[test]
fn shrinking_a_deep_argument_preserves_all_outer_spans() {
    let t = ThinTerm::parse("c0(c1(c2(x0, c3(c4)), c5), c6)");
    let small = t
        .replace_at_path(&[0, 0, 1], ThinTerm::parse("x1"))
        .unwrap();
    assert_eq!(small, ThinTerm::parse("c0(c1(c2(x0, x1), c5), c6)"));
    assert!(small
        .replace_at_path(&[0, 0, 1, 0], ThinTerm::new_true())
        .is_err());
    assert_eq!(t.replace_at_path(&[], small.clone()).unwrap(), small);
    assert!(t
        .replace_at_path(
            &[0, 0, 1],
            ThinTerm::new(vec![Leaf(Atom::True); 65534]).unwrap()
        )
        .is_err());
}

#[test]
fn read_legacy_application_spans_with_the_same_checks() {
    let t = ThinTerm::parse("c0(c1(c2))");
    let old = serde_json::to_string(&t)
        .unwrap()
        .replace("Application", "Composite");
    assert!(old.contains("Composite"));
    assert_eq!(serde_json::from_str::<ThinTerm>(&old).unwrap(), t);
    assert!(serde_json::from_str::<ThinTerm>(&old.replace("\"span\":3", "\"span\":2")).is_err());
}

#[test]
fn partial_application_retains_the_full_head_signature() {
    use crate::acorn_type::AcornType;
    let mut k = super::kernel_context::KernelContext::new();
    let f = k.add_type(&AcornType::functional(
        vec![AcornType::Bool; 2],
        AcornType::Bool,
    ));
    let local = LocalContext::new(vec![f]);
    let term = ThinTerm::parse("x0(true)").materialize(&local, &k).unwrap();
    assert_eq!(term.get_head_type(), f);
    assert_eq!(
        term.get_term_type(),
        f.kind(k.type_store()).unwrap().as_pi().unwrap().1
    );
    assert_eq!(
        term.get_term_type_with_context(&local, &k),
        Ok(term.get_term_type())
    );
}

impl<'a> ThinTermRef<'a> {
    /// Split off the last argument while borrowing both parts from the same buffer.
    pub fn split_application(self) -> Option<(Self, Self)> {
        let mut args = self.iter_args();
        let mut offset = self.components.len() - args.0.len();
        while let Some(arg) = args.next() {
            if args.0.is_empty() {
                return Some((
                    Self {
                        components: &self.components[..offset],
                    },
                    arg,
                ));
            }
            offset = self.components.len() - args.0.len();
        }
        None
    }

    pub fn at_path(self, path: &[crate::term::PathStep]) -> Option<Self> {
        use crate::term::PathStep;
        path.iter().try_fold(self, |term, step| {
            let (f, arg) = term.split_application()?;
            Some(match step {
                PathStep::Function => f,
                PathStep::Argument => arg,
            })
        })
    }
}
#[test]
fn binary_paths_cross_nested_compact_arguments() {
    use crate::term::PathStep::{Argument as A, Function as F};
    let t = ThinTerm::parse("c0(c1(c2),c3(c4,c5))");
    for (p, text) in [
        (&[F, A][..], "c1(c2)"),
        (&[A, F], "c3(c4)"),
        (&[A, F, A], "c4"),
        (&[F, F], "c0"),
    ] {
        assert_eq!(
            t.as_ref().at_path(p).unwrap().to_owned(),
            ThinTerm::parse(text)
        );
    }
    assert!(t.as_ref().at_path(&[A, A, F]).is_none());
}

impl ThinTermRef<'_> {
    /// Encode a whole spine once. Reserve the markers before emitting
    /// children so adding another argument never copies the function.
    pub fn expression(self) -> Result<super::expression::Expression<Atom>, &'static str> {
        use super::expression::{Component, Expression};
        fn emit(
            term: ThinTermRef<'_>,
            out: &mut Vec<Component<Atom>>,
            depth: usize,
        ) -> Result<(), &'static str> {
            if depth > 256 {
                return Err("application nesting limit");
            }
            let count = term.iter_args().count();
            let start = out.len();
            if start + count + 1 > usize::from(u16::MAX) {
                return Err("expression too large");
            }
            out.resize(start + count, Component::Apply { right_offset: 0 });
            out.push(Component::Atom(*term.get_head_atom()));
            for (index, arg) in (start..start + count).rev().zip(term.iter_args()) {
                let right_offset =
                    u16::try_from(out.len() - index).map_err(|_| "expression too large")?;
                out[index] = Component::Apply { right_offset };
                emit(arg, out, depth + 1)?;
            }
            Ok(())
        }
        let mut out = Vec::new();
        emit(self, &mut out, 0)?;
        Expression::from_components(out)
    }
}
#[test]
fn compact_and_binary_application_paths_agree() {
    use crate::term::PathStep::{Argument as A, Function as F};
    let term = ThinTerm::parse("c0(c1(c2),c3(c4,c5))");
    let binary = term.as_ref().expression().unwrap();
    for path in [
        vec![],
        vec![F],
        vec![F, A],
        vec![F, A, F],
        vec![A, F, A],
        vec![A, A, F],
    ] {
        let old = term
            .as_ref()
            .at_path(&path)
            .map(|v| v.expression().unwrap());
        let new = path.iter().try_fold(binary.view(), |v, p| {
            let (f, x) = v.split_application()?;
            Some(if *p == F { f } else { x })
        });
        assert_eq!(old.as_ref().map(|t| t.view()), new);
    }
}

#[test]
fn a_binary_spine_retains_the_original_head_and_argument_order() {
    let t = ThinTerm::parse("g0(c1(x0),c2,c3(c4))");
    let tree = t.as_ref().expression().unwrap();
    let (head, args) = tree.view().spine();
    assert_eq!(head.atom(), Some(*t.get_head_atom()));
    assert_eq!(args.len(), t.num_args());
    for (arg, original) in args.into_iter().zip(t.iter_args()) {
        assert_eq!(arg, original.expression().unwrap().view());
    }
}
