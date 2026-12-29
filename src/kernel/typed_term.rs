// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

use crate::atom::{Atom, AtomId};

pub use super::closed_type::{ClosedType, BOOL, EMPTY};

#[test]
fn closed_type_wire_format_and_bounds() {
    assert_eq!(std::mem::size_of::<ClosedType>(), 2);
    assert_eq!(serde_json::to_string(&ClosedType::MAX).unwrap(), "65535");
    assert_eq!(serde_json::from_str::<ClosedType>("1").unwrap(), BOOL);
    assert!(serde_json::from_str::<ClosedType>("65536").is_err());
}

// A term with no args is a plain atom.
#[derive(Clone, Debug, Eq, PartialEq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Term {
    // The term type is the type of the entire term.
    // For example "2 < 3" has type "Bool".
    term_type: ClosedType,

    // The head type is the type of just the head atom.
    // For example the head type of "2 < 3" is "(int, int) -> bool".
    head_type: ClosedType,

    head: Atom,
    args: Vec<Term>,
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let tf = TermFormatter {
            term: self,
            var: 'x',
        };
        write!(f, "{}", tf)
    }
}

// Formatting terms with slight changes.
struct TermFormatter<'a> {
    term: &'a Term,
    var: char,
}

impl fmt::Display for TermFormatter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.term.head {
            Atom::Variable(i) => write!(f, "{}{}", self.var, i)?,
            _ => write!(f, "{}", self.term.head)?,
        }
        if self.term.args.len() > 0 {
            write!(f, "(")?;
            for (i, arg) in self.term.args.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(
                    f,
                    "{}",
                    TermFormatter {
                        term: &arg,
                        var: self.var
                    }
                )?;
            }
            write!(f, ")")?;
        }
        Ok(())
    }
}

impl Term {
    pub fn new(term_type: ClosedType, head_type: ClosedType, head: Atom, args: Vec<Term>) -> Term {
        Term {
            term_type,
            head_type,
            head,
            args,
        }
    }

    /// Rebuild an application, appending arguments to any existing partial application.
    pub fn from_spine(spine: Vec<Term>, result: ClosedType) -> Result<Term, String> {
        let mut parts = spine.into_iter();
        let head = parts.next().ok_or("missing application head")?;
        if parts.len() == 0 && head.term_type != result {
            return Err("wrong type for application head".into());
        }
        Ok(head.apply_args(parts, result))
    }

    /// Append to a typed partial application without copying its existing arguments.
    pub(crate) fn apply_args(
        mut self,
        parts: impl Iterator<Item = Term>,
        result: ClosedType,
    ) -> Self {
        self.args.extend(parts);
        self.term_type = result;
        self
    }

    pub fn get_term_type(&self) -> ClosedType {
        self.term_type
    }

    pub fn get_head_type(&self) -> ClosedType {
        self.head_type
    }

    pub fn get_head(&self) -> &Atom {
        &self.head
    }

    pub fn head(&self) -> Atom {
        self.head
    }

    pub fn args(&self) -> &[Term] {
        &self.args
    }

    pub fn get_arg(&self, index: usize) -> &Term {
        &self.args[index]
    }

    pub fn num_args(&self) -> usize {
        self.args.len()
    }

    // This creates a mistyped term, okay for testing but not for real use.
    // For example, this parses
    //   c0(c1, c2(x0, x1))
    // into a term with head c0 and args [c1, c2(x0, x1)].
    /// Parse a structural term fixture without checking declarations.
    /// Use parse_with_context for type-checked input.
    pub fn parse(s: &str) -> Term {
        if matches!(s, "true" | "false") {
            return Term::atom(BOOL, Atom::new(s));
        }

        let first_paren = match s.find('(') {
            Some(i) => i,
            None => return Term::atom(EMPTY, Atom::new(s)),
        };

        // Figure out which commas are inside precisely one level of parentheses.
        let mut terminator_indices = vec![];
        let mut num_parens = 0;
        for (i, c) in s.chars().enumerate() {
            match c {
                '(' => num_parens += 1,
                ')' => {
                    num_parens -= 1;
                    if num_parens == 0 {
                        terminator_indices.push(i);
                    }
                }
                ',' => {
                    if num_parens == 1 {
                        terminator_indices.push(i);
                    }
                }
                _ => (),
            }
        }

        // Split the string into the head and the args.
        let head = &s[0..first_paren];
        let mut args = vec![];
        for (i, comma_index) in terminator_indices.iter().enumerate() {
            let start = if i == 0 {
                first_paren + 1
            } else {
                terminator_indices[i - 1] + 1
            };
            args.push(Term::parse(&s[start..*comma_index]));
        }

        Term {
            term_type: EMPTY,
            head_type: EMPTY,
            head: Atom::new(head),
            args,
        }
    }

    pub fn atom(ty: ClosedType, atom: Atom) -> Term {
        Term {
            term_type: ty,
            head_type: ty,
            head: atom,
            args: vec![],
        }
    }

    pub fn is_atomic(&self) -> bool {
        self.args.len() == 0
    }

    // Whether this term is structurally identical to the atom "true".
    pub fn is_true(&self) -> bool {
        self.head == Atom::True
    }

    pub(crate) fn boolean_data(value: bool) -> Self {
        if value {
            Self::new_true()
        } else {
            Self::atom(BOOL, Atom::Symbol(crate::atom::Symbol::False))
        }
    }

    pub fn new_true() -> Term {
        Term::atom(BOOL, Atom::True)
    }

    // Whether this term contains a variable with this index, anywhere in its body, recursively.
    pub fn has_variable(&self, index: AtomId) -> bool {
        if let Atom::Variable(i) = self.head {
            if i == index {
                return true;
            }
        }
        for arg in &self.args {
            if arg.has_variable(index) {
                return true;
            }
        }
        false
    }

    /// Largest variable in this term, including applied heads and nested arguments.
    pub fn max_variable(&self) -> Option<AtomId> {
        let head = match self.head {
            Atom::Variable(i) => Some(i),
            _ => None,
        };
        self.args
            .iter()
            .filter_map(Term::max_variable)
            .fold(head, |largest, i| largest.max(Some(i)))
    }

    pub fn has_any_variable(&self) -> bool {
        if self.head.is_variable() {
            return true;
        }
        for arg in &self.args {
            if arg.has_any_variable() {
                return true;
            }
        }
        false
    }

    pub fn has_scoped_constant(&self) -> bool {
        if self.head.is_scoped_constant() {
            return true;
        }
        for arg in &self.args {
            if arg.has_scoped_constant() {
                return true;
            }
        }
        false
    }

    pub fn has_synthetic(&self) -> bool {
        if matches!(self.head, Atom::Symbol(crate::atom::Symbol::Synthetic(_))) {
            return true;
        }
        for arg in &self.args {
            if arg.has_synthetic() {
                return true;
            }
        }
        false
    }

    // If this term is a variable with the given index, return that index.
    pub fn atomic_variable(&self) -> Option<AtomId> {
        if self.args.len() > 0 {
            return None;
        }
        match self.head {
            Atom::Variable(i) => Some(i),
            _ => None,
        }
    }

    pub fn is_variable(&self) -> bool {
        self.atomic_variable().is_some()
    }

    pub fn var_type(&self, index: AtomId) -> Option<ClosedType> {
        if self.head == Atom::Variable(index) {
            return Some(self.head_type);
        }
        for arg in &self.args {
            if let Some(t) = arg.var_type(index) {
                return Some(t);
            }
        }
        None
    }

    /// Traverse in first-occurrence order using one reusable argument stack.
    pub(crate) fn subterms(&self) -> impl Iterator<Item = &Self> {
        let mut pending = vec![self];
        std::iter::from_fn(move || {
            let term = pending.pop()?;
            pending.extend(term.args.iter().rev());
            Some(term)
        })
    }

    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> {
        self.subterms().map(|t| &t.head)
    }
    /// Include applied variable heads at their original function type.
    pub(crate) fn iter_vars(&self) -> impl Iterator<Item = (AtomId, ClosedType)> + '_ {
        self.subterms().filter_map(|t| match t.head {
            Atom::Variable(i) => Some((i, t.head_type)),
            _ => None,
        })
    }

    // value should have no instances of this variable.
    pub fn replace_variable(&self, id: AtomId, value: &Term) -> Term {
        // Start with just the head (but keep the ty correct for the answer)
        let mut answer = if self.head == Atom::Variable(id) {
            Term {
                term_type: self.term_type,
                head_type: value.head_type,
                head: value.head.clone(),
                args: value.args.clone(),
            }
        } else {
            Term {
                term_type: self.term_type,
                head_type: self.head_type,
                head: self.head,
                args: vec![],
            }
        };

        for arg in &self.args {
            answer.args.push(arg.replace_variable(id, value));
        }

        answer
    }

    pub fn replace_atom(&self, atom: &Atom, new_atom: &Atom) -> Term {
        let new_head = if self.head == *atom {
            new_atom.clone()
        } else {
            self.head.clone()
        };

        let new_args = self
            .args
            .iter()
            .map(|arg| arg.replace_atom(atom, new_atom))
            .collect();

        Term {
            term_type: self.term_type,
            head_type: self.head_type,
            head: new_head,
            args: new_args,
        }
    }

    pub fn replace_args(&self, new_args: Vec<Term>) -> Term {
        Term {
            term_type: self.term_type,
            head_type: self.head_type,
            head: self.head,
            args: new_args,
        }
    }

    // The lowest variable number this term doesn't use.
    pub fn least_unused_variable(&self) -> AtomId {
        let mut answer = match self.head {
            Atom::Variable(i) => i + 1,
            _ => 0,
        };
        for arg in &self.args {
            answer = answer.max(arg.least_unused_variable());
        }
        answer
    }

    fn accumulate<const COUNT: bool>(&self, w: &mut super::ordering::Weight) {
        w.add::<COUNT>(self.head);
        for arg in &self.args {
            arg.accumulate::<COUNT>(w);
        }
    }
    fn kbo_helper<const COUNT: bool>(&self, other: &Self) -> Ordering {
        let mut left = super::ordering::Weight::default();
        let mut right = super::ordering::Weight::default();
        self.accumulate::<COUNT>(&mut left);
        other.accumulate::<COUNT>(&mut right);
        left.compare::<COUNT>(&right)
    }
    // "true" counts as 0.
    pub fn atom_count(&self) -> u32 {
        let mut answer = if self.head == Atom::True { 0 } else { 1 };
        for arg in &self.args {
            answer += arg.atom_count();
        }
        answer
    }

    // A "reduction order" is stable under variable substitution.
    // This implements a Knuth-Bendix partial reduction ordering.
    // Returns Greater if self > other.
    // Returns Less if other > self.
    // Returns Equal if they cannot be ordered. (This is not "Equal" in the usual sense.)
    pub fn kbo_cmp(&self, other: &Term) -> Ordering {
        self.kbo_helper::<true>(other)
    }

    /// Compare shape and weight independently of the variable numbering.
    /// A tie here is not evidence of term equality.
    pub(crate) fn stable_cmp(&self, other: &Term) -> Ordering {
        let kbo_cmp = self.kbo_helper::<false>(other);
        if kbo_cmp != Ordering::Equal {
            return kbo_cmp;
        }

        self.partial_tiebreak(other)
    }

    pub fn extended_kbo_cmp(&self, other: &Term) -> Ordering {
        self.stable_cmp(other)
            .then_with(|| self.total_tiebreak(other))
    }

    // Does a partial ordering that is stable under variable renaming.
    // This is less good than using a weight, so just use it as a tiebreak.
    fn partial_tiebreak(&self, other: &Term) -> Ordering {
        let head_cmp = self.head.stable_partial_order(&other.head);
        if head_cmp != Ordering::Equal {
            return head_cmp;
        }

        // I feel like a top-level function with more arguments is more "flattened",
        // and thus simpler.
        let len_cmp = other.args.len().cmp(&self.args.len());
        if len_cmp != Ordering::Equal {
            return len_cmp;
        }

        for (arg1, arg2) in self.args.iter().zip(other.args.iter()) {
            let arg_cmp = arg1.partial_tiebreak(arg2);
            if arg_cmp != Ordering::Equal {
                return arg_cmp;
            }
        }

        Ordering::Equal
    }

    // Does a total ordering, not stable under variable renaming.
    // Only run this after the partial tiebreak.
    fn total_tiebreak(&self, other: &Term) -> Ordering {
        let head_cmp = other.head.cmp(&self.head);
        if head_cmp != Ordering::Equal {
            return head_cmp;
        }

        // The partial tiebreak should have caught this
        assert!(self.args.len() == other.args.len());

        for (arg1, arg2) in self.args.iter().zip(other.args.iter()) {
            let arg_cmp = arg1.extended_kbo_cmp(arg2);
            if arg_cmp != Ordering::Equal {
                return arg_cmp;
            }
        }

        Ordering::Equal
    }

    /// Index arguments of complete terms only. Proofs use binary paths.
    pub fn get_argument_at_path(&self, path: &[usize]) -> Option<&Term> {
        let mut current_term = self;
        for &i in path {
            if i >= current_term.args.len() {
                return None;
            }
            current_term = &current_term.args[i];
        }
        Some(current_term)
    }

    /// Replace an indexed argument, preserving the function signature.
    pub fn replace_argument_at_path(&self, path: &[usize], replacement: Term) -> Term {
        if path.is_empty() {
            return replacement;
        }
        let (index, tail) = path.split_first().unwrap();
        let (prefix, suffix) = self.args.split_at(*index);
        let mut new_args = Vec::with_capacity(self.args.len());
        new_args.extend_from_slice(prefix);
        new_args.push(suffix[0].replace_argument_at_path(tail, replacement));
        new_args.extend_from_slice(&suffix[1..]);
        Term {
            term_type: self.term_type,
            head_type: self.head_type,
            head: self.head.clone(),
            args: new_args,
        }
    }

    /// Replace a function prefix or a complete argument, keeping the
    /// original trailing arguments in order. The caller checks the type.
    pub fn replace_at_path(&self, path: &[PathStep], replacement: Term) -> Option<Self> {
        let skip = path
            .iter()
            .take_while(|&&step| step == PathStep::Function)
            .count();
        let split = self.args.len().checked_sub(skip)?;
        if skip == path.len() {
            return Some(if skip == 0 {
                replacement
            } else {
                replacement.apply_args(self.args[split..].iter().cloned(), self.term_type)
            });
        }
        let index = split.checked_sub(1)?;
        let mut args = Vec::with_capacity(self.args.len());
        args.extend_from_slice(&self.args[..index]);
        args.push(self.args[index].replace_at_path(&path[skip + 1..], replacement)?);
        args.extend_from_slice(&self.args[split..]);
        Some(Self::new(self.term_type, self.head_type, self.head, args))
    }

    /// Visit the function, argument and application in postorder. Keep
    /// whole terms borrowed and recover partial result types from arrows.
    pub(crate) fn visit_rewritable(
        &self,
        arrows: &[Option<(ClosedType, ClosedType)>],
        mut visit: impl FnMut(&[PathStep], &Term),
    ) {
        fn walk(
            t: &Term,
            arrows: &[Option<(ClosedType, ClosedType)>],
            path: &mut Vec<PathStep>,
            visit: &mut impl FnMut(&[PathStep], &Term),
        ) {
            if t.is_true() {
                return;
            }
            debug_assert!(!t.is_variable());
            let base = path.len();
            path.resize(base + t.args.len(), PathStep::Function);
            let mut ty = Some(t.head_type);
            for (i, arg) in t.args.iter().enumerate() {
                if let Some(head) = ty {
                    let arrow = arrows.get(usize::from(head)).copied().flatten();
                    ty = arrow
                        .filter(|(input, _)| *input == arg.term_type)
                        .map(|(_, out)| out);
                    if ty.is_some() {
                        visit(
                            path,
                            &Term::new(head, t.head_type, t.head, t.args[..i].to_vec()),
                        );
                    }
                }
                *path.last_mut().unwrap() = PathStep::Argument;
                walk(arg, arrows, path, visit);
                path.pop();
            }
            visit(path, t);
        }
        walk(self, arrows, &mut vec![], &mut visit)
    }

    // Replaces x_i with x_{var_map[i]}.
    pub fn remap_variables(&self, var_map: &[AtomId]) -> Term {
        Term {
            head_type: self.head_type,
            term_type: self.term_type,
            head: self.head.remap_variables(var_map),
            args: self
                .args
                .iter()
                .map(|arg| arg.remap_variables(var_map))
                .collect(),
        }
    }

    // var_ids tracks the order each input variable is seen.
    // Replace each var id with its index in var_ids.
    pub fn normalize_var_ids(&mut self, var_ids: &mut Vec<AtomId>) {
        if let Atom::Variable(i) = self.head {
            let pos = var_ids.iter().position(|&x| x == i);
            match pos {
                Some(j) => self.head = Atom::Variable(j as AtomId),
                None => {
                    self.head = Atom::Variable(var_ids.len() as AtomId);
                    var_ids.push(i);
                }
            }
        }
        for arg in &mut self.args {
            arg.normalize_var_ids(var_ids);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_term_kbo_cmp() {
        assert_eq!(
            Term::parse("c0").extended_kbo_cmp(&Term::parse("c1")),
            Ordering::Less
        );
        assert_eq!(
            Term::parse("c2").extended_kbo_cmp(&Term::parse("c0(c1)")),
            Ordering::Less
        );
        assert_eq!(
            Term::parse("x0(x1)").extended_kbo_cmp(&Term::parse("x0(c0(x0))")),
            Ordering::Less
        );
    }

    #[test]
    fn test_remap_variables() {
        let old_term = Term::parse("c2(x0, x1)");
        let var_map = vec![3, 2];
        let new_term = old_term.remap_variables(&var_map);
        assert_eq!(new_term, Term::parse("c2(x3, x2)"));
    }

    #[test]
    fn test_replace_argument_at_path() {
        let old_term = Term::parse("c2(x0, x1)");
        let new_term = Term::parse("c0(x0)");
        let replaced = old_term.replace_argument_at_path(&[1], new_term);
        assert_eq!(replaced, Term::parse("c2(x0, c0(x0))"));
    }
}

impl Term {
    /// Change only the atoms. Function heads retain their full type.
    pub fn with_variable_prefix(
        &self,
        prefix: &crate::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        Ok(Self {
            term_type: self.term_type,
            head_type: self.head_type,
            head: prefix.convert(self.head)?,
            args: self
                .args
                .iter()
                .map(|arg| arg.with_variable_prefix(prefix))
                .collect::<Result<_, _>>()?,
        })
    }
}

#[cfg(test)]
#[test]
fn rebuild_partial_spines_in_order() {
    let mut head = Term::parse("c0(c1)");
    head.term_type = ClosedType::new(4);
    let app = Term::from_spine(vec![head.clone(), Term::parse("c2")], ClosedType::new(2)).unwrap();
    assert_eq!(app.args, vec![Term::parse("c1"), Term::parse("c2")]);
    assert_eq!(
        (app.head_type, app.term_type),
        (head.head_type, ClosedType::new(2))
    );
    assert!(Term::from_spine(vec![head], ClosedType::new(3)).is_err());
    assert!(Term::from_spine(vec![], ClosedType::new(3)).is_err());
}

/// The fully typed representation used in search and certificate checking.
pub use Term as FatTerm;

impl Term {
    pub fn get_head_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<ClosedType, &'static str> {
        let declared = super::compact_term::ThinTerm::head_type(self.head(), local, kernel)?;
        if declared != self.get_head_type() {
            return Err("head annotation disagrees with declaration");
        }
        Ok(declared)
    }

    /// Check every argument before trusting the cached result, including partial applications.
    /// Expand the type only after validating every annotation in this scope.
    pub fn type_expression(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<super::type_expression::TypeExpression, &'static str> {
        kernel
            .type_store()
            .type_expression(self.get_term_type_with_context(local, kernel)?)
    }
    pub fn get_term_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<ClosedType, &'static str> {
        let head = self.get_head_type_with_context(local, kernel)?;
        let mut result = head;
        for arg in self.args() {
            let argument = arg.get_term_type_with_context(local, kernel)?;
            result = kernel.type_store().apply_argument(result, argument)?;
        }
        if result != self.get_term_type() {
            return Err("wrong result annotation");
        }
        Ok(result)
    }
}
#[test]
fn check_variable_annotations_against_their_scope() {
    let kernel = super::kernel_context::KernelContext::new();
    let local = super::local_context::LocalContext::new(vec![BOOL]);
    let t = Term::atom(BOOL, Atom::Variable(0));
    assert_eq!(t.get_term_type_with_context(&local, &kernel), Ok(BOOL));
    assert_eq!(
        t.type_expression(&local, &kernel),
        Ok(super::type_expression::TypeExpression::boolean())
    );
    assert!(Term::atom(EMPTY, Atom::Variable(0))
        .type_expression(&local, &kernel)
        .is_err());
    assert!(Term::atom(EMPTY, Atom::Variable(0))
        .get_head_type_with_context(&local, &kernel)
        .is_err());
    assert!(Term::new(EMPTY, BOOL, Atom::True, vec![])
        .get_term_type_with_context(&local, &kernel)
        .is_err());
}

impl Term {
    /// Rewrite existing arguments before adding the replacement prefix.
    /// Variables inside that prefix belong to the replacement, not the input.
    pub(crate) fn substitute_in_place(&mut self, id: AtomId, value: &Term) {
        self.substitute_outputs(&|slot| (id == slot).then_some(value));
    }

    /// Apply bindings simultaneously. Variables in the replacement are in
    /// the destination scope and are never looked up again.
    pub(crate) fn substitute_outputs<'a>(&mut self, lookup: &impl Fn(AtomId) -> Option<&'a Term>) {
        for arg in &mut self.args {
            arg.substitute_outputs(lookup);
        }
        let Atom::Variable(id) = self.head else {
            return;
        };
        if let Some(value) = lookup(id) {
            self.head = value.head;
            self.head_type = value.head_type;
            if !value.args.is_empty() {
                let mut args = Vec::with_capacity(value.args.len() + self.args.len());
                args.extend_from_slice(&value.args);
                args.append(&mut self.args);
                self.args = args;
            }
        }
    }
}
#[test]
fn destructive_substitution_preserves_original_suffix_and_new_prefix() {
    let mut term = Term::parse("x0(c1(x0), c2)");
    let value = Term::parse("c3(x0)");
    let expected = term.replace_variable(0, &value);
    term.substitute_in_place(0, &value);
    assert_eq!(term, expected);
}

impl Term {
    pub fn normalize_var_ids_with_types(
        &mut self,
        local: &super::local_context::LocalContext,
    ) -> Result<super::local_context::LocalContext, &'static str> {
        for (id, ty) in self.iter_vars() {
            if local.get_var_type(id.into()) != Some(ty) {
                return Err("variable type mismatch");
            }
        }
        let mut ids = vec![];
        self.normalize_var_ids(&mut ids);
        local.project(&ids)
    }
}
#[test]
fn failed_renumbering_preserves_a_typed_term() {
    use super::local_context::LocalContext;
    let mut t = Term::atom(BOOL, Atom::Variable(2));
    let original = t.clone();
    assert!(t
        .normalize_var_ids_with_types(&LocalContext::empty())
        .is_err());
    assert_eq!(t, original);
    let scope = t
        .normalize_var_ids_with_types(&LocalContext::new(vec![EMPTY, EMPTY, BOOL]))
        .unwrap();
    assert_eq!(scope.types(), vec![BOOL]);
    assert_eq!(t.atomic_variable(), Some(0));
}

impl Term {
    /// Preserve repeated occurrences and the original function type of applied heads.
    pub fn collect_vars(
        &self,
        local: &super::local_context::LocalContext,
    ) -> Result<Vec<(AtomId, ClosedType)>, &'static str> {
        self.iter_vars()
            .map(|(id, ty)| {
                if local.get_var_type(id.into()) != Some(ty) {
                    return Err("variable type mismatch");
                }
                Ok((id, ty))
            })
            .collect()
    }
}

impl Term {
    pub fn parse_with_context(
        s: &str,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        super::compact_term::ThinTerm::try_parse(s)?.materialize(local, kernel)
    }
}

#[test]
fn a_deep_rewrite_preserves_both_sibling_ranges() {
    let t = Term::parse("c0(c1, c2(c3, c4, c5), c6)");
    let updated = t.replace_argument_at_path(&[1, 1], Term::parse("c7(c8)"));
    assert_eq!(updated, Term::parse("c0(c1, c2(c3, c7(c8), c5), c6)"));
    assert_eq!(t.get_argument_at_path(&[1, 1]), Some(&Term::parse("c4")));
}

#[test]
fn borrowed_rewrite_positions_keep_postorder_and_omit_true() {
    let term = Term::parse("c0(c1(c2), true)");
    use PathStep::{Argument as A, Function as F};
    let mut paths = vec![];
    term.visit_rewritable(&[], |p, t| {
        assert!(std::ptr::eq(
            term.application().at_path(p).unwrap().whole().unwrap(),
            t
        ));
        paths.push(p.to_vec());
    });
    assert_eq!(paths, [vec![F, A, A], vec![F, A], vec![]]);
}

/// A borrowed part of a left-associated application. A function prefix
/// can be inspected without constructing an intermediate typed term.
#[derive(Clone, Copy)]
pub struct ApplicationRef<'a> {
    term: &'a Term,
    args: &'a [Term],
}
impl Term {
    pub fn application(&self) -> ApplicationRef<'_> {
        ApplicationRef {
            term: self,
            args: self.args(),
        }
    }
}
/// The outermost constructor of a borrowed term, including a proper prefix.
#[derive(Clone, Copy)]
pub enum Decomposition<'a> {
    Atom(Atom),
    Application(ApplicationRef<'a>, &'a Term),
}
impl<'a> ApplicationRef<'a> {
    pub fn decompose(self) -> Decomposition<'a> {
        match self.split() {
            None => Decomposition::Atom(self.head()),
            Some((f, x)) => Decomposition::Application(f, x),
        }
    }
    /// Borrow the function before the final n arguments, plus those
    /// arguments in source order. No intermediate application is built.
    pub(crate) fn split_suffix(self, n: usize) -> Option<(Self, &'a [Term])> {
        let (args, suffix) = self.args.split_at(self.args.len().checked_sub(n)?);
        Some((Self { args, ..self }, suffix))
    }
    pub(crate) fn split(self) -> Option<(Self, &'a Term)> {
        let (last, args) = self.args.split_last()?;
        Some((Self { args, ..self }, last))
    }
    pub(crate) fn head(self) -> Atom {
        self.term.head()
    }
    pub(crate) fn whole(self) -> Option<&'a Term> {
        (self.args.len() == self.term.args().len()).then_some(self.term)
    }
}
#[test]
fn split_from_the_last_argument_without_copying() {
    let t = Term::parse("c1(c2,c3)");
    let (f, x) = t.application().split().unwrap();
    assert!(std::ptr::eq(x, &t.args()[1]));
    assert!(f.whole().is_none());
    let (h, y) = f.split().unwrap();
    assert!(std::ptr::eq(y, &t.args()[0]));
    assert!(h.split().is_none());
    assert_eq!(h.head(), t.head());
}

#[test]
fn peel_an_application_without_changing_argument_order() {
    let t = Term::parse("c1(c2,c3)");
    let Decomposition::Application(f, y) = t.application().decompose() else {
        panic!()
    };
    let Decomposition::Application(h, x) = f.decompose() else {
        panic!()
    };
    assert!(std::ptr::eq(y, &t.args()[1]) && std::ptr::eq(x, &t.args()[0]));
    assert!(matches!(h.decompose(),Decomposition::Atom(a) if a==t.head()));
}

/// One step down a left-associated application.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum PathStep {
    Function,
    Argument,
}

impl<'a> ApplicationRef<'a> {
    pub(crate) fn to_term_with_result(self, result: ClosedType) -> Term {
        Term::new(result, self.term.head_type, self.head(), self.args.to_vec())
    }
    pub(crate) fn step(self, step: PathStep) -> Option<Self> {
        let (function, argument) = self.split()?;
        Some(match step {
            PathStep::Function => function,
            PathStep::Argument => argument.application(),
        })
    }
    pub fn at_path(self, path: &[PathStep]) -> Option<Self> {
        path.iter().try_fold(self, |term, &step| term.step(step))
    }
    /// A proper prefix has no stored result annotation. Recover it from
    /// the declared arrows before exposing the prefix as a typed term.
    pub fn materialize(
        self,
        types: &crate::type_store::TypeStore,
    ) -> Option<std::borrow::Cow<'a, Term>> {
        use std::borrow::Cow;
        if let Some(term) = self.whole() {
            return Some(Cow::Borrowed(term));
        }
        let head = self.term.head_type;
        let result = self
            .args
            .iter()
            .try_fold(head, |ty, x| ty.apply(types, x.term_type))?;
        Some(Cow::Owned(Term::new(
            result,
            head,
            self.head(),
            self.args.to_vec(),
        )))
    }
}
#[test]
fn binary_paths_recover_typed_prefixes_without_copying_arguments() {
    use crate::acorn_type::AcornType;
    use PathStep::{Argument as A, Function as F};
    let mut types = crate::type_store::TypeStore::new();
    let ty = types.add_type(&AcornType::functional(
        vec![AcornType::Bool, AcornType::Bool],
        AcornType::Bool,
    ));
    let t = Term::new(
        BOOL,
        ty,
        Atom::new("c1"),
        vec![Term::new_true(), Term::atom(BOOL, Atom::new("c2"))],
    );
    let at = |p: &[PathStep]| {
        t.application()
            .at_path(p)
            .and_then(|v| v.materialize(&types))
    };
    assert_eq!(
        at(&[F]).unwrap().get_term_type(),
        ty.apply(&types, BOOL).unwrap()
    );
    assert_eq!(at(&[F, F]).unwrap().get_term_type(), ty);
    assert!(std::ptr::eq(at(&[F, A]).unwrap().as_ref(), &t.args[0]));
    assert!(std::ptr::eq(at(&[A]).unwrap().as_ref(), &t.args[1]));
    assert!(at(&[A, F]).is_none());
}

#[test]
fn rewriting_a_function_keeps_the_trailing_arguments() {
    use PathStep::{Argument as A, Function as F};
    let t = Term::parse("c0(c1,c2(c3),c4)");
    let replace = |p: &[PathStep]| t.replace_at_path(p, Term::parse("c5(c6)"));
    assert_eq!(replace(&[F]), Some(Term::parse("c5(c6,c4)")));
    assert_eq!(
        replace(&[F, A, F]),
        Some(Term::parse("c0(c1,c5(c6,c3),c4)"))
    );
    assert_eq!(replace(&[A, F]), None);
    assert_eq!(replace(&[F, F, F, F]), None);
}
#[test]
fn registered_arrows_enable_all_curried_rewrite_positions() {
    let mut types = crate::type_store::TypeStore::new();
    use crate::acorn_type::AcornType;
    let ty = types.add_type(&AcornType::functional(
        vec![AcornType::Bool, AcornType::Bool],
        AcornType::Bool,
    ));
    let t = Term::new(
        BOOL,
        ty,
        Atom::new("c1"),
        vec![
            Term::atom(BOOL, Atom::new("c2")),
            Term::atom(BOOL, Atom::new("c3")),
        ],
    );
    let mut terms = vec![];
    t.visit_rewritable(&types.arrows(), |p, v| {
        assert_eq!(
            t.application()
                .at_path(p)
                .unwrap()
                .materialize(&types)
                .unwrap()
                .as_ref(),
            v
        );
        assert_eq!(t.replace_at_path(p, v.clone()).unwrap(), t);
        terms.push(v.to_string());
    });
    assert_eq!(terms, ["c1", "c2", "c1(c2)", "c3", "c1(c2, c3)"]);
}

#[test]
fn split_suffix_keeps_the_arguments_in_source_order() {
    let t = Term::parse("c1(c2,c3,c4)");
    let (prefix, suffix) = t.application().split_suffix(2).unwrap();
    assert_eq!(prefix.to_term_with_result(EMPTY), Term::parse("c1(c2)"));
    assert_eq!(suffix, &t.args()[1..]);
    assert!(t.application().split_suffix(4).is_none());
}
