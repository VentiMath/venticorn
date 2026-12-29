// Modified for Venticorn.
use super::{typed_clause::Clause, typed_literal::Literal, typed_term::Term};
use crate::atom::{Atom, AtomId};
use crate::term::ClosedType;

// A VariableMap finds substitutions that instantiate, to turn a more general term
// into a more specific one.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Bindings<T> {
    map: Vec<Option<T>>,
}

pub type VariableMap = Bindings<Term>;
pub type KernelVariableMap = Bindings<super::compact_term::ThinTerm>;

impl<T> Default for Bindings<T> {
    fn default() -> Self {
        Self { map: Vec::new() }
    }
}
impl<T: Clone + Eq> Bindings<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get_mapping(&self, i: AtomId) -> Option<&T> {
        let i = i as usize;
        if i >= self.map.len() {
            None
        } else {
            self.map[i].as_ref()
        }
    }

    pub fn match_var(&mut self, var_id: AtomId, special_term: &T) -> bool {
        let var_id = var_id as usize;
        if var_id >= self.map.len() {
            self.map.resize(var_id + 1, None);
        }
        match &self.map[var_id] {
            None => {
                self.map[var_id] = Some(special_term.clone());
                true
            }
            Some(general_term) => general_term == special_term,
        }
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn get(&self, i: usize) -> Option<&T> {
        self.map.get(i).and_then(|opt| opt.as_ref())
    }

    pub fn set(&mut self, i: AtomId, term: T) {
        let i = i as usize;
        if i >= self.map.len() {
            self.map.resize(i + 1, None);
        }
        self.map[i] = Some(term);
    }

    pub fn has_mapping(&self, i: AtomId) -> bool {
        let i = i as usize;
        i < self.map.len() && self.map[i].is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = (usize, &T)> {
        self.map
            .iter()
            .enumerate()
            .filter_map(|(i, opt)| opt.as_ref().map(|term| (i, term)))
    }

    pub fn apply_to_all<F>(&mut self, mut f: F)
    where
        F: FnMut(&T) -> T,
    {
        for opt in &mut self.map {
            if let Some(term) = opt {
                *term = f(term);
            }
        }
    }

    pub fn push_none(&mut self) {
        self.map.push(None);
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}
impl VariableMap {
    pub(crate) fn substitute_in_place(&mut self, id: AtomId, term: &Term) {
        for current in self.map.iter_mut().flatten() {
            current.substitute_in_place(id, term);
        }
    }

    pub(crate) fn compose_outputs<'a>(&mut self, lookup: impl Fn(AtomId) -> Option<&'a Term>) {
        for term in self.map.iter_mut().flatten() {
            term.substitute_outputs(&lookup);
        }
    }

    pub fn max_output_variable(&self) -> Option<AtomId> {
        self.iter().filter_map(|(_, t)| t.max_variable()).max()
    }

    fn match_atoms(&mut self, atom_type: ClosedType, general: &Atom, special: &Atom) -> bool {
        if let Atom::Variable(i) = general {
            self.match_var(*i, &Term::atom(atom_type, *special))
        } else {
            general == special
        }
    }

    pub fn match_terms(&mut self, general: &Term, special: &Term) -> bool {
        self.match_term(general, special, false)
    }

    /// Match both sides in the pattern's own slot numbering. Each
    /// orientation starts from an empty map, including after a partial miss.
    /// The orientation of an expanded equation may change after substitution.
    /// Keep explicit trace directions on the stricter for_literal path.
    pub fn match_equation(pattern: &Literal, actual: &Literal) -> Option<Self> {
        if pattern.positive != actual.positive {
            return None;
        }
        Self::for_literal(pattern, actual, false)
            .or_else(|| Self::for_literal(pattern, actual, true))
    }

    pub fn for_literal(pattern: &Literal, actual: &Literal, flipped: bool) -> Option<Self> {
        let (a, b) = actual.oriented_terms(!flipped);
        let mut map = Self::new();
        (map.match_replacement(&pattern.left, a) && map.match_replacement(&pattern.right, b))
            .then_some(map)
    }

    // The proof checker matches only towards a known ground instance. Unlike
    // search, no variable in the submitted line can acquire a binding.
    pub(crate) fn match_ground_instance(&mut self, general: &Term, special: &Term) -> bool {
        debug_assert!(!special.has_any_variable());
        self.match_term(general, special, true)
    }

    /// Match a pattern into a replacement which may contain fresh output variables.
    /// The original input variable numbers need not survive a reversed rewrite.
    pub(crate) fn match_replacement(&mut self, pattern: &Term, term: &Term) -> bool {
        self.match_term(pattern, term, true)
    }

    fn match_term(&mut self, general: &Term, special: &Term, partial: bool) -> bool {
        if general.get_term_type() != special.get_term_type() {
            return false;
        }

        // Handle the case where a general variable is specializing to the whole term
        if let Some(i) = general.atomic_variable() {
            return self.match_var(i, special);
        }

        if partial && !general.args().is_empty() && special.args().len() > general.args().len() {
            if let Atom::Variable(i) = general.head() {
                let (prefix, suffix) = special
                    .application()
                    .split_suffix(general.args().len())
                    .expect("longer application");
                let bound = prefix.to_term_with_result(general.get_head_type());
                return self.match_var(i, &bound)
                    && general
                        .args()
                        .iter()
                        .zip(suffix)
                        .all(|(a, b)| self.match_term(a, b, true));
            }
        }
        if general.get_head_type() != special.get_head_type() {
            return false;
        }
        if general.args().len() != special.args().len() {
            return false;
        }

        if !self.match_atoms(general.get_head_type(), &general.head(), &special.head()) {
            return false;
        }

        for (g, s) in general.args().iter().zip(special.args().iter()) {
            if !self.match_term(g, s, partial) {
                return false;
            }
        }
        true
    }

    /// Assigned terms must be ground. An unassigned slot is harmless until read.
    pub fn output_has_any_variable(&self) -> bool {
        self.map.iter().flatten().any(Term::has_any_variable)
    }

    /// Preserve unbound slots explicitly in a partial specialization.
    /// Callers must still ground them before passing a clause to the checker.
    pub fn keep_unmapped(&mut self, clause: &Clause) -> Result<(), &'static str> {
        let mut missing = std::collections::BTreeMap::new();
        for (id, ty) in clause
            .literals
            .iter()
            .flat_map(|lit| lit.left.iter_vars().chain(lit.right.iter_vars()))
        {
            if let Some(term) = self.get_mapping(id) {
                if term.get_term_type() != ty {
                    return Err("mistyped proof substitution");
                }
            } else if missing.insert(id, ty).is_some_and(|prior| prior != ty) {
                return Err("conflicting types for unmapped proof variable");
            }
        }
        for (id, ty) in missing {
            self.set(id, Term::atom(ty, Atom::Variable(id)));
        }
        Ok(())
    }

    /// Ground the output scope without confusing output numbers with the
    /// indices of the input substitution. Check every replacement first.
    pub fn fill_unresolved(
        &mut self,
        choices: &std::collections::BTreeMap<AtomId, Term>,
    ) -> Result<(), &'static str> {
        let mut slots = std::collections::BTreeMap::new();
        self.unresolved_types(&mut slots)?;
        for (&id, ty) in &slots {
            let replacement = choices.get(&id).ok_or("unresolved proof variable")?;
            if replacement.has_any_variable() || replacement.get_term_type() != *ty {
                return Err("invalid arbitrary value");
            }
        }
        if !slots.is_empty() {
            self.compose_outputs(|id| choices.get(&id));
        }
        Ok(())
    }

    /// Collect outstanding variable slots in the output scope, including
    /// higher-order heads. A slot must have a single type throughout.
    pub fn unresolved_types(
        &self,
        slots: &mut std::collections::BTreeMap<AtomId, ClosedType>,
    ) -> Result<(), &'static str> {
        for (_, term) in self.iter() {
            if term.is_atomic() && !term.is_variable() {
                continue;
            }
            for (id, ty) in term.iter_vars() {
                // Output identifiers are independent of the input map. A
                // conflicting use must not overwrite the original constraint.
                if *slots.entry(id).or_insert(ty) != ty {
                    return Err("conflicting types for unresolved proof variable");
                }
            }
        }
        Ok(())
    }

    /// Include unused bindings, which may otherwise escape from a local scope.
    pub(crate) fn check_ground_arguments(&self) -> Result<(), String> {
        if let Some((id, _)) = self.iter().find(|(_, term)| term.has_any_variable()) {
            return Err(format!("certificate argument x{id} is not ground"));
        }
        Ok(())
    }

    /// Specialize every literal with one consistent ground substitution.
    /// Incomplete and mistyped substitutions cannot produce concrete evidence.
    pub fn specialize_clause(&self, clause: &Clause) -> Option<Clause> {
        let mut result = self.specialize_for_replay(clause)?;
        result.normalize();
        Some(result)
    }

    /// Preserve the literal positions of a premise until it has been checked.
    /// Substitution can turn two different literals into the same one.
    pub(crate) fn specialize_for_replay(&self, clause: &Clause) -> Option<Clause> {
        let mut output = Vec::with_capacity(clause.len());
        for l in &clause.literals {
            output.push(Literal::new(
                l.positive,
                self.ground_term(&l.left)?,
                self.ground_term(&l.right)?,
            ));
        }
        Some(Clause { literals: output })
    }

    /// Check bindings without constructing a temporary term.
    pub(crate) fn grounds(&self, t: &Term) -> bool {
        if let Atom::Variable(i) = t.head() {
            let Some(bound) = self.get_mapping(i) else {
                return false;
            };
            if bound.get_term_type() != t.get_head_type() || bound.has_any_variable() {
                return false;
            }
        }
        t.args().iter().all(|a| self.grounds(a))
    }

    /// Preserve side positions until trace replay has accounted for direction.
    pub(crate) fn ground_literal(&self, literal: &Literal) -> Option<Literal> {
        Some(Literal {
            positive: literal.positive,
            left: self.ground_term(&literal.left)?,
            right: self.ground_term(&literal.right)?,
        })
    }

    pub(crate) fn ground_term(&self, t: &Term) -> Option<Term> {
        let replacement = if let Atom::Variable(i) = t.head() {
            let bound = self.get_mapping(i)?;
            if bound.get_term_type() != t.get_head_type() || bound.has_any_variable() {
                return None;
            }
            Some(bound)
        } else {
            None
        };
        let head = replacement.unwrap_or(t);
        let mut args =
            Vec::with_capacity(t.args().len() + replacement.map_or(0, |p| p.args().len()));
        if let Some(prefix) = replacement {
            args.extend_from_slice(prefix.args());
        }
        for arg in t.args() {
            args.push(self.ground_term(arg)?);
        }
        Some(Term::new(
            t.get_term_type(),
            head.get_head_type(),
            head.head(),
            args,
        ))
    }

    /// Apply a possibly partial substitution once, without normalization.
    /// Unmapped input variables keep their identity. Variables in a replacement
    /// already belong to the output scope and must never be substituted again.
    /// Use ground_term when building evidence for replay.
    pub fn instantiate(&self, term: &Term) -> Term {
        let replacement = match term.head() {
            Atom::Variable(i) => self.get_mapping(i),
            _ => None,
        };
        let mut args =
            Vec::with_capacity(term.args().len() + replacement.map_or(0, |p| p.args().len()));
        if let Some(prefix) = replacement {
            args.extend_from_slice(prefix.args());
        }
        args.extend(term.args().iter().map(|arg| self.instantiate(arg)));
        let head = replacement.unwrap_or(term);
        Term::new(
            term.get_term_type(),
            head.get_head_type(),
            head.head(),
            args,
        )
    }
}

impl From<Vec<Option<Term>>> for VariableMap {
    fn from(map: Vec<Option<Term>>) -> Self {
        Self { map }
    }
}

impl std::fmt::Display for VariableMap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "(")?;
        let mut first = true;
        for (i, term) in self.iter() {
            if !first {
                write!(f, ", ")?;
            }
            write!(f, "x{} -> {}", i, term)?;
            first = false;
        }
        write!(f, ")")
    }
}

#[test]
fn unresolved_types_include_nested_arguments_and_heads() {
    let mut map = VariableMap::new();
    let term = Term::new(
        crate::term::BOOL,
        crate::term::ClosedType::new(3),
        Atom::Variable(7),
        vec![Term::atom(
            crate::term::ClosedType::new(2),
            Atom::Variable(4),
        )],
    );
    map.set(1, term);
    let mut slots = std::collections::BTreeMap::new();
    map.unresolved_types(&mut slots).unwrap();
    assert_eq!(
        slots.into_iter().collect::<Vec<_>>(),
        vec![(4, ClosedType::new(2)), (7, ClosedType::new(3))]
    );
    map.set(
        2,
        Term::atom(crate::term::ClosedType::new(4), Atom::Variable(7)),
    );
    assert!(map
        .unresolved_types(&mut std::collections::BTreeMap::new())
        .is_err());
}

#[test]
fn preserving_unmapped_slots_does_not_make_a_clause_ground() {
    let clause = Clause::parse("c0(x0, x1)");
    let mut map = VariableMap::new();
    map.set(0, Term::parse("c1"));
    map.keep_unmapped(&clause).unwrap();
    assert_eq!(map.get_mapping(0), Some(&Term::parse("c1")));
    assert_eq!(map.get_mapping(1), Some(&Term::parse("x1")));
    assert!(map.specialize_clause(&clause).is_none());
    assert!(map
        .fill_unresolved(&[(1, Term::parse("x2"))].into())
        .is_err());
    assert!(map
        .fill_unresolved(
            &[(
                1,
                Term::atom(
                    crate::term::ClosedType::new(9),
                    Atom::Symbol(crate::atom::Symbol::Synthetic(0))
                )
            )]
            .into()
        )
        .is_err());
    assert_eq!(map.get_mapping(1), Some(&Term::parse("x1")));
    map.fill_unresolved(&[(1, Term::parse("c2"))].into())
        .unwrap();
    assert_eq!(
        map.specialize_clause(&clause),
        Some(Clause::parse("c0(c1, c2)"))
    );
}

#[test]
fn proof_instances_keep_original_alternatives_until_checked() {
    let premise = Clause::parse("c1(x0) != c1(x1) or c2(x0) or c2(x1)");
    let mut values = VariableMap::new();
    values.set(0, Term::parse("c0"));
    assert!(values.specialize_for_replay(&premise).is_none());
    values.set(1, Term::parse("c0"));
    let mut instance = values.specialize_for_replay(&premise).unwrap();
    assert_eq!(instance.len(), 3);
    assert!(instance.literals.iter().any(Literal::is_impossible));
    instance.normalize();
    assert_eq!(instance, Clause::parse("c2(c0)"));
    assert_eq!(Some(instance), values.specialize_clause(&premise));
}

#[test]
fn partial_instantiation_preserves_missing_heads_and_output_slots() {
    let mut map = VariableMap::new();
    map.set(1, Term::parse("g0(x2)"));
    map.set(2, Term::parse("c5"));
    let input = Term::parse("x0(x1(x2), x3)");
    assert_eq!(map.instantiate(&input), Term::parse("x0(g0(x2, c5), x3)"));
    assert!(map.ground_term(&input).is_none());
    assert!(map.ground_term(&Term::parse("x1(c1)")).is_none());
    assert!(map
        .specialize_clause(&Clause::parse("x0(x1(x2), x3)"))
        .is_none());
}

#[test]
fn selected_bindings_preserve_holes_and_repeated_variables() {
    let mut map = KernelVariableMap::new();
    let term = super::compact_term::ThinTerm::parse("c0(x0)");
    assert!(map.match_var(2, &term));
    assert!(map.match_var(2, &term));
    assert!(!map.match_var(2, &super::compact_term::ThinTerm::parse("c1")));
    assert_eq!(map.get(0), None);
    assert_eq!(map.get_mapping(2), Some(&term));
}

impl VariableMap {
    /// A binding is typed by the source slot, but its variables live in the destination.
    pub fn validate_in(
        &self,
        source: &super::local_context::LocalContext,
        output: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        source.validate_in(kernel.type_store())?;
        output.validate_in(kernel.type_store())?;
        for (id, value) in self.iter() {
            if source.get_var_type(id) != Some(value.get_term_type_with_context(output, kernel)?) {
                return Err("invalid substitution type");
            }
        }
        Ok(())
    }

    pub fn match_in(
        &mut self,
        general: &Term,
        source: &super::local_context::LocalContext,
        special: &Term,
        output: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<bool, &'static str> {
        self.validate_in(source, output, kernel)?;
        let expected = general.get_term_type_with_context(source, kernel)?;
        let actual = special.get_term_type_with_context(output, kernel)?;
        // Validate both inputs even on a miss, but avoid copying bindings
        // for a specialization that cannot have the required result type.
        if expected != actual {
            return Ok(false);
        }
        let mut next = self.clone();
        if !next.match_terms(general, special) {
            return Ok(false);
        }
        next.validate_in(source, output, kernel)?;
        *self = next;
        Ok(true)
    }
}
#[test]
fn bindings_resolve_destinations_in_their_own_scope() {
    use super::local_context::LocalContext;
    use crate::term::{BOOL, EMPTY};
    let source = LocalContext::new(vec![BOOL]);
    let out = LocalContext::new(vec![EMPTY, BOOL]);
    let k = super::kernel_context::KernelContext::new();
    let mut m = VariableMap::new();
    assert_eq!(
        m.match_in(
            &Term::atom(BOOL, Atom::Variable(0)),
            &source,
            &Term::atom(BOOL, Atom::Variable(1)),
            &out,
            &k
        ),
        Ok(true)
    );
    assert!(m.validate_in(&source, &source, &k).is_err());
    assert!(m.validate_in(&out, &out, &k).is_err());
}

impl VariableMap {
    pub fn build_output_context(&self) -> Result<super::local_context::LocalContext, &'static str> {
        super::local_context::LocalContext::from_variables(
            self.iter().flat_map(|(_, t)| t.iter_vars()),
        )
    }
}
#[test]
fn sparse_output_ids_require_an_explicit_scope() {
    let mut map = VariableMap::new();
    map.set(0, Term::atom(crate::term::BOOL, Atom::Variable(1)));
    assert!(map.build_output_context().is_err());
    map.set(1, Term::atom(crate::term::EMPTY, Atom::Variable(0)));
    assert_eq!(
        map.build_output_context().unwrap().types(),
        vec![crate::term::EMPTY, crate::term::BOOL]
    );
}

#[test]
fn even_an_unbound_slot_needs_a_registered_type() {
    use super::{kernel_context::KernelContext, local_context::LocalContext};
    let kernel = KernelContext::new();
    let map = VariableMap::new();
    let unknown = LocalContext::new(vec![crate::term::ClosedType::MAX]);
    let empty = LocalContext::empty();
    assert!(map.validate_in(&unknown, &empty, &kernel).is_err());
    assert!(map.validate_in(&empty, &unknown, &kernel).is_err());
}

#[test]
fn sparse_replacements_keep_their_explicit_scope_until_projection() {
    use super::{kernel_context::KernelContext, local_context::LocalContext};
    use crate::term::{BOOL, EMPTY};
    let kernel = KernelContext::new();
    let source = LocalContext::new(vec![BOOL, EMPTY]);
    let output = LocalContext::new(vec![BOOL, EMPTY, EMPTY, BOOL]);
    let mut map = VariableMap::new();
    map.set(0, Term::atom(BOOL, Atom::Variable(3)));
    map.set(1, Term::atom(EMPTY, Atom::Variable(1)));
    assert!(map.build_output_context().is_err());
    map.validate_in(&source, &output, &kernel).unwrap();
    assert_eq!(output.project(&[3, 1]).unwrap(), source);
    assert!(map.validate_in(&source, &source, &kernel).is_err());
}

#[test]
fn disjoint_result_types_cannot_extend_a_typed_substitution() {
    use super::local_context::LocalContext;
    use crate::term::{BOOL, EMPTY};
    let k = super::kernel_context::KernelContext::new();
    let (src, dst) = (
        LocalContext::new(vec![BOOL]),
        LocalContext::new(vec![EMPTY]),
    );
    let mut map = VariableMap::new();
    let x = Term::atom(BOOL, Atom::Variable(0));
    let y = Term::atom(EMPTY, Atom::Variable(0));
    assert_eq!(map.match_in(&x, &src, &y, &dst, &k), Ok(false));
    assert!(map.is_empty());
    assert!(map.match_in(&x, &src, &y, &src, &k).is_err());
}

#[test]
fn composing_outputs_does_not_substitute_inside_a_new_prefix() {
    let mut map = VariableMap::new();
    map.set(4, Term::parse("x0(x1, x0)"));
    let first = Term::parse("c2(x1)");
    let second = Term::parse("c3");
    map.compose_outputs(|i| match i {
        0 => Some(&first),
        1 => Some(&second),
        _ => None,
    });
    assert_eq!(map.get_mapping(4), Some(&Term::parse("c2(x1, c3, c2(x1))")));
    assert!(map.get_mapping(0).is_none());
}

#[test]
fn a_sparse_destination_can_be_grounded_without_inventing_intermediate_slots() {
    let mut map = VariableMap::new();
    map.set(0, Term::parse("c0(x7, x3)"));
    map.set(2, Term::parse("x7"));
    let before = map.clone();
    assert!(map.build_output_context().is_err());
    assert!(map
        .fill_unresolved(&[(3, Term::parse("c1"))].into())
        .is_err());
    assert_eq!(map, before);
    map.fill_unresolved(&[(3, Term::parse("c1")), (7, Term::parse("c2"))].into())
        .unwrap();
    assert_eq!(map.get_mapping(0), Some(&Term::parse("c0(c2, c1)")));
    assert_eq!(map.get_mapping(2), Some(&Term::parse("c2")));
    assert!(map.get_mapping(1).is_none());
}

#[test]
fn an_identity_substitution_recovers_the_original_binder_types() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let [a, b] = k.test_datatypes(["A", "B"]);
    k.test_symbol("rel", A::functional(vec![a.clone(), b.clone()], A::Bool));
    let source = k.test_clause("c0(x0, x1)", &[a, b]).unwrap();
    let mut map = VariableMap::new();
    map.keep_unmapped(&source).unwrap();
    let expected = source.get_local_context().unwrap();
    assert_eq!(map.build_output_context().unwrap(), expected);
    map.validate_in(&expected, &expected, &k).unwrap();
}

#[test]
fn overlapping_input_and_output_slots_have_independent_types() {
    use crate::term::{BOOL, EMPTY};
    let mut map = VariableMap::new();
    map.set(0, Term::atom(BOOL, Atom::Variable(1)));
    map.set(1, Term::atom(EMPTY, Atom::Variable(0)));
    let mut slots = std::collections::BTreeMap::new();
    map.unresolved_types(&mut slots).unwrap();
    assert_eq!(slots[&0], EMPTY);
    assert_eq!(slots[&1], BOOL);
    let mut other = VariableMap::new();
    other.set(1, Term::atom(BOOL, Atom::Variable(0)));
    assert!(other.unresolved_types(&mut slots).is_err());
    assert_eq!(slots[&0], EMPTY);
    map.fill_unresolved(&[(0, Term::parse("c1")), (1, Term::parse("true"))].into())
        .unwrap();
    assert_eq!(map.get_mapping(0), Some(&Term::parse("true")));
    assert_eq!(map.get_mapping(1), Some(&Term::parse("c1")));
}

#[test]
fn two_sides_of_a_nested_match_share_one_specialization() {
    let pattern = Literal::parse("c0(c1(x0), x1) = c2(x0, x1)");
    let target = Literal::parse("c0(c1(c3), c4) = c2(c3, c4)");
    let map = VariableMap::match_equation(&pattern, &target).unwrap();
    let mut reversed = target.clone();
    reversed.flip();
    assert_eq!(
        VariableMap::match_equation(&pattern, &reversed)
            .unwrap()
            .get_mapping(0),
        map.get_mapping(0)
    );
    reversed.positive = !reversed.positive;
    assert!(VariableMap::match_equation(&pattern, &reversed).is_none());
    assert_eq!(map.get_mapping(0), Some(&Term::parse("c3")));
    assert_eq!(map.get_mapping(1), Some(&Term::parse("c4")));
    let bad = Literal::parse("c0(c1(c3), c4) = c2(c4, c3)");
    for flip in [true, false] {
        assert!(VariableMap::for_literal(&pattern, &bad, flip).is_none());
    }
}
