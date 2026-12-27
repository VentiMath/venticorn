// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

use crate::atom::{Atom, AtomId};

/// Index into the type store. The on-disk representation remains a 16-bit integer.
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    PartialEq,
    Ord,
    PartialOrd,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(transparent)]
#[repr(transparent)]
pub struct TypeId(u16);

impl TypeId {
    pub const MAX: Self = Self(u16::MAX);
    pub const fn new(id: u16) -> Self {
        Self(id)
    }
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl From<TypeId> for usize {
    fn from(id: TypeId) -> Self {
        usize::from(id.0)
    }
}

impl fmt::Display for TypeId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.0.fmt(f)
    }
}

pub const EMPTY: TypeId = TypeId::new(0);
pub const BOOL: TypeId = TypeId::new(1);

#[test]
fn type_id_wire_format_and_bounds() {
    assert_eq!(std::mem::size_of::<TypeId>(), 2);
    assert_eq!(serde_json::to_string(&TypeId::MAX).unwrap(), "65535");
    assert_eq!(serde_json::from_str::<TypeId>("1").unwrap(), BOOL);
    assert!(serde_json::from_str::<TypeId>("65536").is_err());
}

// A term with no args is a plain atom.
#[derive(Clone, Debug, Eq, PartialEq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Term {
    // The term type is the type of the entire term.
    // For example "2 < 3" has type "Bool".
    term_type: TypeId,

    // The head type is the type of just the head atom.
    // For example the head type of "2 < 3" is "(int, int) -> bool".
    head_type: TypeId,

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
    pub fn new(term_type: TypeId, head_type: TypeId, head: Atom, args: Vec<Term>) -> Term {
        Term {
            term_type,
            head_type,
            head,
            args,
        }
    }

    /// Rebuild an application, appending arguments to any existing partial application.
    pub fn from_spine(spine: Vec<Term>, result: TypeId) -> Result<Term, String> {
        let mut parts = spine.into_iter();
        let head = parts.next().ok_or("missing application head")?;
        if parts.len() == 0 && head.term_type != result {
            return Err("wrong type for application head".into());
        }
        Ok(head.apply_args(parts, result))
    }

    /// Append to a typed partial application without copying its existing arguments.
    pub(crate) fn apply_args(mut self, parts: impl Iterator<Item = Term>, result: TypeId) -> Self {
        self.args.extend(parts);
        self.term_type = result;
        self
    }

    pub fn get_term_type(&self) -> TypeId {
        self.term_type
    }

    pub fn get_head_type(&self) -> TypeId {
        self.head_type
    }

    pub fn get_head(&self) -> &Atom {
        &self.head
    }

    pub fn head(&self) -> Atom {
        self.head
    }

    pub(crate) fn into_arguments(self) -> Vec<Term> {
        self.args
    }

    pub fn args(&self) -> &[Term] {
        &self.args
    }

    pub fn get_arg(&self, index: usize) -> &Term {
        &self.args[index]
    }

    pub fn iter_args(&self) -> impl Iterator<Item = &Term> {
        self.args.iter()
    }

    pub fn num_args(&self) -> usize {
        self.args.len()
    }

    // This creates a mistyped term, okay for testing but not for real use.
    // For example, this parses
    //   c0(c1, c2(x0, x1))
    // into a term with head c0 and args [c1, c2(x0, x1)].
    pub fn parse(s: &str) -> Term {
        if s == "true" {
            return Term::atom(BOOL, Atom::True);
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

    pub fn atom(type_id: TypeId, atom: Atom) -> Term {
        Term {
            term_type: type_id,
            head_type: type_id,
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

    /// Does a variable occur as the head of a nonempty application?
    pub fn has_any_applied_variable(&self) -> bool {
        (self.head.is_variable() && !self.args.is_empty())
            || self.args.iter().any(Self::has_any_applied_variable)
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

    pub fn var_type(&self, index: AtomId) -> Option<TypeId> {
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

    // A higher order term is one that has a variable as its head.
    pub fn is_higher_order(&self) -> bool {
        matches!(self.head, Atom::Variable(_))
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
    pub(crate) fn iter_vars(&self) -> impl Iterator<Item = (AtomId, TypeId)> + '_ {
        self.subterms().filter_map(|t| match t.head {
            Atom::Variable(i) => Some((i, t.head_type)),
            _ => None,
        })
    }

    pub fn atoms_for_type(&self, type_id: TypeId) -> Vec<Atom> {
        let mut answer = vec![];
        if self.term_type == type_id {
            answer.push(self.head);
        }
        for arg in &self.args {
            answer.append(&mut arg.atoms_for_type(type_id));
        }
        answer
    }

    // Does not deduplicate
    pub fn typed_atoms(&self) -> Vec<(TypeId, Atom)> {
        self.subterms().map(|t| (t.head_type, t.head)).collect()
    }

    // value should have no instances of this variable.
    pub fn replace_variable(&self, id: AtomId, value: &Term) -> Term {
        // Start with just the head (but keep the type_id correct for the answer)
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

    // Extends the kbo comparison to be a total ordering, so that the only equal things
    // are identical terms.
    pub fn extended_kbo_cmp(&self, other: &Term) -> Ordering {
        let kbo_cmp = self.kbo_helper::<false>(other);
        if kbo_cmp != Ordering::Equal {
            return kbo_cmp;
        }

        let tiebreak = self.partial_tiebreak(other);
        if tiebreak != Ordering::Equal {
            return tiebreak;
        }

        self.total_tiebreak(other)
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

    pub fn get_term_at_path(&self, path: &[usize]) -> Option<&Term> {
        let mut current_term = self;
        for &i in path {
            if i >= current_term.args.len() {
                return None;
            }
            current_term = &current_term.args[i];
        }
        Some(current_term)
    }

    pub fn replace_at_path(&self, path: &[usize], replacement: Term) -> Term {
        if path.is_empty() {
            return replacement;
        }
        let (index, tail) = path.split_first().unwrap();
        let (prefix, suffix) = self.args.split_at(*index);
        let mut new_args = Vec::with_capacity(self.args.len());
        new_args.extend_from_slice(prefix);
        new_args.push(suffix[0].replace_at_path(tail, replacement));
        new_args.extend_from_slice(&suffix[1..]);
        Term {
            term_type: self.term_type,
            head_type: self.head_type,
            head: self.head.clone(),
            args: new_args,
        }
    }

    /// Visit children before their parent. A path is borrowed until the next visit.
    pub(crate) fn visit_rewritable<'a>(&'a self, mut visit: impl FnMut(&[usize], &'a Term)) {
        fn walk<'a>(
            t: &'a Term,
            prefix: &mut Vec<usize>,
            visit: &mut impl FnMut(&[usize], &'a Term),
        ) {
            if t.is_true() {
                return;
            }
            assert!(!t.is_variable(), "expected no variables");
            for (i, arg) in t.iter_args().enumerate() {
                prefix.push(i);
                walk(arg, prefix, visit);
                prefix.pop();
            }
            visit(prefix, t);
        }
        walk(self, &mut vec![], &mut visit)
    }

    pub fn rewritable_subterms(&self) -> Vec<(Vec<usize>, &Term)> {
        let mut answer = vec![];
        self.visit_rewritable(|path, t| answer.push((path.to_vec(), t)));
        answer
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
    fn test_replace_at_path() {
        let old_term = Term::parse("c2(x0, x1)");
        let new_term = Term::parse("c0(x0)");
        let replaced = old_term.replace_at_path(&[1], new_term);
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
    head.term_type = TypeId::new(4);
    let app = Term::from_spine(vec![head.clone(), Term::parse("c2")], TypeId::new(2)).unwrap();
    assert_eq!(app.args, vec![Term::parse("c1"), Term::parse("c2")]);
    assert_eq!(
        (app.head_type, app.term_type),
        (head.head_type, TypeId::new(2))
    );
    assert!(Term::from_spine(vec![head], TypeId::new(3)).is_err());
    assert!(Term::from_spine(vec![], TypeId::new(3)).is_err());
}

/// The fully typed representation used in search and certificate checking.
pub use Term as FatTerm;

impl Term {
    pub fn get_head_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<TypeId, &'static str> {
        let declared = super::compact_term::ThinTerm::head_type(self.head(), local, kernel)?;
        if declared != self.get_head_type() {
            return Err("head annotation disagrees with declaration");
        }
        Ok(declared)
    }

    /// Check every argument before trusting the cached result, including partial applications.
    pub fn get_term_type_with_context(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<TypeId, &'static str> {
        let head = self.get_head_type_with_context(local, kernel)?;
        let mut result = head;
        for arg in self.iter_args() {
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
        for arg in &mut self.args {
            arg.substitute_in_place(id, value);
        }
        if self.head == Atom::Variable(id) {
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
    assert_eq!(scope.var_types, vec![BOOL]);
    assert_eq!(t.atomic_variable(), Some(0));
}

impl Term {
    /// Preserve repeated occurrences and the original function type of applied heads.
    pub fn collect_vars(
        &self,
        local: &super::local_context::LocalContext,
    ) -> Result<Vec<(AtomId, TypeId)>, &'static str> {
        self.iter_vars()
            .map(|(id, ty)| {
                if local.get_var_type(id.into()) != Some(ty) {
                    return Err("variable type mismatch");
                }
                Ok((id, ty))
            })
            .collect()
    }

    pub fn typed_atoms_in(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Vec<(TypeId, Atom)>, &'static str> {
        self.get_term_type_with_context(local, kernel)?;
        Ok(self.typed_atoms())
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
    let updated = t.replace_at_path(&[1, 1], Term::parse("c7(c8)"));
    assert_eq!(updated, Term::parse("c0(c1, c2(c3, c7(c8), c5), c6)"));
    assert_eq!(t.get_term_at_path(&[1, 1]), Some(&Term::parse("c4")));
}

#[test]
fn borrowed_rewrite_positions_keep_postorder_and_omit_true() {
    let term = Term::parse("c0(c1(c2), true)");
    let paths = term.rewritable_subterms();
    assert_eq!(
        paths.iter().map(|(p, _)| p.clone()).collect::<Vec<_>>(),
        [vec![0, 0], vec![0], vec![]]
    );
    for (path, t) in paths {
        assert!(std::ptr::eq(term.get_term_at_path(&path).unwrap(), t));
    }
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
