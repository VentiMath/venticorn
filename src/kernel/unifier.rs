// Modified for Venticorn.
use crate::atom::{Atom, AtomId};
use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::{Term, TypeId};
use crate::variable_map::VariableMap;

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct Scope(usize);

impl Scope {
    #[allow(non_upper_case_globals)]
    pub const Left: Self = Self::LEFT;
    #[allow(non_upper_case_globals)]
    pub const Right: Self = Self::RIGHT;
    #[allow(non_upper_case_globals)]
    pub const Output: Self = Self::OUTPUT;

    pub const OUTPUT: Scope = Scope(0);
    pub const LEFT: Scope = Scope(1);
    pub const RIGHT: Scope = Scope(2);

    pub fn get(&self) -> usize {
        self.0
    }
}

// A Unifier combines terms whose variables exist in different scopes.
// There are normally two input scopes, the "left" and the "right".
// For each scope we create a mapping from variable id to the term in the output scope.
// We leave the mapping as "None" when we haven't had to map it to anything yet.
//
// The output scope is the scope of the final term.
// Algorithmically, the output scope is treated slightly differently from the input scopes,
// but any input scopes are treated the same way.
// We do need a mapping for the output because we may have two complex terms in the output
// scope that we need to unify, and during this unification we may discover that previously
// unrelated variables now need to relate to each other.
#[derive(Clone)]
pub struct Unifier {
    maps: Vec<VariableMap>,
}

// Information for how to replace a subterm
struct Replacement<'a> {
    path: &'a [usize],
    scope: Scope,
    term: &'a Term,
}

impl Unifier {
    pub fn new() -> Unifier {
        Self::with_scopes(3)
    }

    /// The first scope always holds output variables.
    pub fn with_scopes(count: usize) -> Self {
        assert!(count > 0, "unification requires an output scope");
        Self {
            maps: vec![VariableMap::new(); count],
        }
    }
    pub fn scope(&self, index: usize) -> Option<Scope> {
        (index < self.maps.len()).then_some(Scope(index))
    }

    /// Seed one input scope with terms already expressed in output variables.
    pub fn with_map(map: VariableMap) -> (Self, Scope) {
        let count = map.max_output_variable().map_or(0, |i| usize::from(i) + 1);
        let output = VariableMap::from(vec![None; count]);
        (
            Self {
                maps: vec![output, map],
            },
            Scope::LEFT,
        )
    }

    pub fn with_output_map(output: impl Into<VariableMap>) -> Self {
        let mut output = output.into();
        if let Some(last) = output.max_output_variable() {
            while output.len() <= usize::from(last) {
                output.push_none();
            }
        }
        Self { maps: vec![output] }
    }
    pub fn into_maps(self) -> impl Iterator<Item = (Scope, VariableMap)> {
        self.maps
            .into_iter()
            .enumerate()
            .map(|(i, map)| (Scope(i), map))
    }

    pub fn add_scope(&mut self) -> Scope {
        let id = Scope(self.maps.len());
        self.maps.push(VariableMap::new());
        id
    }

    fn mut_map(&mut self, scope: Scope) -> &mut VariableMap {
        &mut self.maps[scope.get()]
    }

    fn map(&self, scope: Scope) -> &VariableMap {
        &self.maps[scope.get()]
    }

    fn has_mapping(&self, scope: Scope, i: AtomId) -> bool {
        self.map(scope).has_mapping(i)
    }

    fn set_mapping(&mut self, scope: Scope, i: AtomId, term: Term) {
        self.mut_map(scope).set(i, term);
    }

    fn get_mapping(&self, scope: Scope, i: AtomId) -> Option<&Term> {
        self.map(scope).get_mapping(i)
    }

    pub fn print_scope(&self, scope: Scope) -> i32 {
        let map = self.map(scope);
        let mut count = 0;
        for (i, t) in map.iter() {
            if count == 0 {
                println!("{:?} scope:", scope);
            }
            println!("x{} -> {}", i, t);
            count += 1;
        }
        count
    }

    pub fn print(&self) {
        let count: i32 = (0..self.maps.len())
            .map(|i| self.print_scope(Scope(i)))
            .sum();
        if count == 0 {
            println!("empty unifier");
        }
    }

    // Applies the unification to a term, possibly replacing a subterm with the
    // unification of the data provided in replacement.
    // This is weird because the replacement can have a different scope from the main term.
    fn apply_replace(
        &mut self,
        scope: Scope,
        term: &Term,
        replacement: Option<Replacement>,
    ) -> Term {
        if let Some(ref replacement) = replacement {
            if replacement.path.is_empty() {
                return self.apply(replacement.scope, replacement.term);
            }
        }

        // First apply to the head, flattening its args into this term if it's
        // a variable that expands into a term with its own arguments.
        let (head_type, head, mut args) = match &term.head() {
            Atom::Variable(i) => {
                if !self.has_mapping(scope, *i) && scope != Scope::OUTPUT {
                    // We need to create a new variable to send this one to.
                    let var_id = AtomId::try_from(self.maps[Scope::OUTPUT.get()].len())
                        .expect("unifier variable capacity");
                    self.maps[Scope::OUTPUT.get()].push_none();
                    let new_var = Term::new(
                        term.get_head_type(),
                        term.get_head_type(),
                        Atom::Variable(var_id),
                        vec![],
                    );
                    self.set_mapping(scope, *i, new_var);
                }

                match self.get_mapping(scope, *i) {
                    Some(mapped_head) => {
                        let mut args = Vec::with_capacity(mapped_head.num_args() + term.num_args());
                        args.extend_from_slice(mapped_head.args());
                        (mapped_head.get_head_type(), mapped_head.head(), args)
                    }
                    None => {
                        assert!(scope == Scope::OUTPUT);
                        (
                            term.get_head_type(),
                            term.head(),
                            Vec::with_capacity(term.num_args()),
                        )
                    }
                }
            }
            head => (
                term.get_head_type(),
                *head,
                Vec::with_capacity(term.num_args()),
            ),
        };

        // Recurse on the arguments
        for (i, arg) in term.args().iter().enumerate() {
            // Figure out what replacement to pass recursively
            let new_replacement = if let Some(ref replacement) = replacement {
                if replacement.path[0] == i {
                    // We do want to pass this down
                    Some(Replacement {
                        path: &replacement.path[1..],
                        scope: replacement.scope,
                        term: replacement.term,
                    })
                } else {
                    None
                }
            } else {
                None
            };
            args.push(self.apply_replace(scope, arg, new_replacement));
        }
        Term::new(term.get_term_type(), head_type, head, args)
    }

    pub fn apply(&mut self, scope: Scope, term: &Term) -> Term {
        self.apply_replace(scope, term, None)
    }

    pub fn apply_to_literal(&mut self, scope: Scope, literal: &Literal) -> Literal {
        self.apply_with_direction(scope, literal).0
    }

    /// Preserve reversal relative to the input even if substitution changes term order.
    pub fn apply_with_direction(&mut self, scope: Scope, literal: &Literal) -> (Literal, bool) {
        Literal::new_with_flip(
            literal.positive,
            self.apply(scope, &literal.left),
            self.apply(scope, &literal.right),
        )
    }

    // Replace variable i in the output scope with the given term (which is also in the output scope).
    // If they're both variables, keep the one with the lower id.
    // Returns whether this succeeded.
    // It fails if this would require making a variable self-nesting.
    fn remap(&mut self, id: AtomId, term: &Term) -> bool {
        if let Some(other_id) = term.atomic_variable() {
            if other_id > id {
                // Let's keep this id and remap the other one instead
                let new_term = Term::atom(term.get_term_type(), Atom::Variable(id));
                return self.unify_variable(Scope::OUTPUT, other_id, Scope::OUTPUT, &new_term);
            }
        }
        let term = self.apply(Scope::OUTPUT, term);
        if term.has_variable(id) {
            // We can't remap this variable to a term that contains it.
            // This represents an un-unifiable condition like x0 = c0(x0).
            return false;
        }

        for mapping in &mut self.maps {
            mapping.substitute_in_place(id, &term);
        }
        self.set_mapping(Scope::OUTPUT, id, term);
        true
    }

    // Returns whether they can be unified.
    fn unify_variable(
        &mut self,
        var_scope: Scope,
        var_id: AtomId,
        term_scope: Scope,
        term: &Term,
    ) -> bool {
        if term_scope != Scope::OUTPUT {
            // Convert our term to the output scope and then unify.
            let term = self.apply(term_scope, term);
            return self.unify_variable(var_scope, var_id, Scope::OUTPUT, &term);
        }

        if self.has_mapping(var_scope, var_id) {
            // We already have a mapping for this variable.
            // Unify the existing mapping with the term.
            let existing = self.get_mapping(var_scope, var_id).unwrap().clone();
            return self.unify_internal(Scope::OUTPUT, &existing, Scope::OUTPUT, term);
        }

        if var_scope == Scope::OUTPUT {
            if term.atomic_variable() == Some(var_id) {
                // We're unifying a variable with itself.
                return true;
            }

            if term.has_variable(var_id) {
                // We can't unify a variable with a term that contains it.
                return false;
            }

            // This is fine.
            return self.remap(var_id, term);
        }

        // We don't have a mapping for this variable, so we can just map it now.
        self.set_mapping(var_scope, var_id, term.clone());
        true
    }

    // Returns whether they can be unified.
    fn unify_atoms(
        &mut self,
        atom_type: TypeId,
        scope1: Scope,
        atom1: &Atom,
        scope2: Scope,
        atom2: &Atom,
    ) -> bool {
        if let Atom::Variable(i) = atom1 {
            return self.unify_variable(scope1, *i, scope2, &Term::atom(atom_type, *atom2));
        }
        if let Atom::Variable(i) = atom2 {
            return self.unify_variable(scope2, *i, scope1, &Term::atom(atom_type, *atom1));
        }
        if atom1 == atom2 {
            return true;
        }
        false
    }

    // Match F(x, y) against f(a, x, y) by binding F to f(a).
    // Preserve the prefix's original scope and unify every trailing argument.
    fn unify_partial(
        &mut self,
        short_scope: Scope,
        short: &Term,
        long_scope: Scope,
        long: &Term,
    ) -> bool {
        let Atom::Variable(id) = short.head() else {
            return false;
        };
        let n = short.args().len();
        if n == 0 || n >= long.args().len() {
            return false;
        }
        let (prefix, suffix) = long.args().split_at(long.args().len() - n);
        if short
            .args()
            .iter()
            .zip(suffix)
            .any(|(a, b)| a.get_term_type() != b.get_term_type())
        {
            return false;
        }
        let function = Term::new(
            short.get_head_type(),
            long.get_head_type(),
            long.head(),
            prefix.to_vec(),
        );
        self.unify_variable(short_scope, id, long_scope, &function)
            && short
                .args()
                .iter()
                .zip(suffix)
                .all(|(a, b)| self.unify_internal(short_scope, a, long_scope, b))
    }

    /// Only input scopes may introduce variables into a unification.
    /// Reject an invalid request before allocating or binding any variable.
    pub fn unify(&mut self, scope1: Scope, term1: &Term, scope2: Scope, term2: &Term) -> bool {
        scope1 != Scope::OUTPUT
            && scope2 != Scope::OUTPUT
            && self.unify_internal(scope1, term1, scope2, term2)
    }

    fn unify_internal(&mut self, scope1: Scope, term1: &Term, scope2: Scope, term2: &Term) -> bool {
        if term1.get_term_type() != term2.get_term_type() {
            return false;
        }

        // Handle the case where we're unifying something with a variable
        if let Some(i) = term1.atomic_variable() {
            return self.unify_variable(scope1, i, scope2, term2);
        }
        if let Some(i) = term2.atomic_variable() {
            return self.unify_variable(scope2, i, scope1, term1);
        }

        match term1.args().len().cmp(&term2.args().len()) {
            std::cmp::Ordering::Less => return self.unify_partial(scope1, term1, scope2, term2),
            std::cmp::Ordering::Greater => return self.unify_partial(scope2, term2, scope1, term1),
            std::cmp::Ordering::Equal if term1.get_head_type() != term2.get_head_type() => {
                return false
            }
            _ => {}
        }

        if !self.unify_atoms(
            term1.get_head_type(),
            scope1,
            &term1.head(),
            scope2,
            &term2.head(),
        ) {
            return false;
        }

        for (a1, a2) in term1.args().iter().zip(term2.args().iter()) {
            if !self.unify_internal(scope1, a1, scope2, a2) {
                return false;
            }
        }

        true
    }

    /// Match terms in the recorded direction. The inference checks polarity.
    pub fn unify_literals(
        &mut self,
        scope1: Scope,
        literal1: &Literal,
        scope2: Scope,
        literal2: &Literal,
        flipped: bool,
    ) -> bool {
        if flipped {
            // If we're flipped, swap the literals.
            self.unify(scope1, &literal1.right, scope2, &literal2.left)
                && self.unify(scope1, &literal1.left, scope2, &literal2.right)
        } else {
            // If we're not flipped, keep the literals as they are.
            self.unify(scope1, &literal1.left, scope2, &literal2.left)
                && self.unify(scope1, &literal1.right, scope2, &literal2.right)
        }
    }

    pub fn assert_unify(&mut self, scope1: Scope, term1: &Term, scope2: Scope, term2: &Term) {
        assert!(
            self.unify(scope1, term1, scope2, term2),
            "Failed to unify {} and {}",
            term1,
            term2
        );

        let out1 = self.apply(scope1, term1);
        let out2 = self.apply(scope2, term2);
        assert_eq!(
            out1, out2,
            "Unification of {} and {} produced different results: {} and {}",
            term1, term2, out1, out2
        );
    }

    // Handle superposition into either positive or negative literals. The "SP" and "SN" rules.
    //
    // The superposition rule is, given:
    // s = t   (pm_clause, the paramodulator's clause)
    // u ?= v  (res_clause, the resolver's clause)
    //
    // If 'res_forward' is false, the u ?= v literal is swapped to be v ?= u.
    //
    // If s matches a subterm of u, superposition lets you replace the s with t to infer that:
    //
    // u[s -> t] ?= v
    // (after the unifier has been applied to the whole thing)
    //
    // Sometimes we refer to s = t as the "paramodulator" and u ?= v as the "resolver".
    // path describes which subterm of u we're replacing.
    // s/t and u/v must be in the "right" scope.
    //
    // If ?= is =, it's "superposition into positive literals".
    // If ?= is !=, it's "superposition into negative literals".
    //
    // Refer to page 3 of "E: A Brainiac Theorem Prover" for more detail.
    pub fn superpose_literals(
        &mut self,
        t: &Term,
        path: &[usize],
        res_literal: &Literal,
        res_forwards: bool,
    ) -> Literal {
        let (u, v) = if res_forwards {
            (&res_literal.left, &res_literal.right)
        } else {
            (&res_literal.right, &res_literal.left)
        };
        let unified_u = self.apply_replace(
            Scope::RIGHT,
            u,
            Some(Replacement {
                path: &path,
                scope: Scope::LEFT,
                term: t,
            }),
        );
        let unified_v = self.apply(Scope::RIGHT, &v);
        Literal::new(res_literal.positive, unified_u, unified_v)
    }

    // Handle superposition between two entire clauses.
    //
    // The superposition rule between clauses is, given:
    // s = t | S   (pm_clause, the paramodulator's clause)
    // u ?= v | R  (res_clause, the resolver's clause)
    //
    // It's like superposition between literals except we add '| S | R' to the result literal.
    //
    // pm_clause.literals[pm_literal_index] is the paramodulator.
    // res_clause.literals[res_literal_index] is the resolver.
    // These literals both get dropped in favor of the combined one, in the inferred clause.
    //
    // Refer to page 3 of "E: A Brainiac Theorem Prover" for more detail.
    pub fn superpose_clauses(
        &mut self,
        t: &Term,
        pm_clause: &Clause,
        pm_literal_index: usize,
        path: &[usize],
        res_clause: &Clause,
        res_literal_index: usize,
        res_forwards: bool,
    ) -> Vec<Literal> {
        let resolution_literal = &res_clause.literals[res_literal_index];
        let new_literal = self.superpose_literals(t, path, resolution_literal, res_forwards);

        // The new clause contains three types of literals.
        // Type 1: the new literal created by superposition
        let mut literals = vec![new_literal];

        // Type 2: the literals from unifying "R"
        for (i, literal) in res_clause.literals.iter().enumerate() {
            if i == res_literal_index {
                continue;
            }
            let unified_literal = self.apply_to_literal(Scope::RIGHT, literal);
            literals.push(unified_literal);
        }

        // Type 3: the literals from unifying "S"
        for (i, literal) in pm_clause.literals.iter().enumerate() {
            if i == pm_literal_index {
                continue;
            }
            let unified_literal = self.apply_to_literal(Scope::LEFT, literal);
            literals.push(unified_literal);
        }

        literals
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn reserve_sparse_nested_outputs_and_applied_heads() {
        let mut map = VariableMap::new();
        assert_eq!(map.max_output_variable(), None);
        map.set(1, Term::parse("g0(c1,x7(x3))"));
        map.set(5, Term::parse("c0"));
        assert_eq!(map.max_output_variable(), Some(7));
        let mut output = Unifier::with_output_map(map.clone());
        let (mut seeded, _) = Unifier::with_map(map);
        for u in [&mut output, &mut seeded] {
            let scope = u.add_scope();
            assert_eq!(
                u.apply(scope, &Term::parse("x0")).atomic_variable(),
                Some(8)
            );
        }
        assert_eq!(Term::parse("c0").max_variable(), None);
        assert_eq!(Term::parse("x2(g0(x9))").max_variable(), Some(9));
        assert_eq!(
            Term::atom(crate::term::TypeId::new(0), Atom::Variable(AtomId::MAX)).max_variable(),
            Some(AtomId::MAX)
        );
    }
    #[test]
    fn initialize_with_output_variables_in_a_premise() {
        let mut map = VariableMap::new();
        let term = Term::parse("s0(x0, x1, s4)");
        map.set(0, term.clone());
        let (mut u, a) = Unifier::with_map(map);
        let b = u.add_scope();
        let c = u.add_scope();
        assert!(u.unify(b, &Term::parse("g6(x0,x1)"), c, &Term::parse("g6(c1,x0)")));
        assert!(u.unify(b, &Term::parse("g0(x2,x1)"), a, &Term::parse("g0(s4,x0)")));
        assert_eq!(u.apply(c, &Term::parse("x0")), term);
        assert_eq!(u.apply(b, &Term::parse("x2")), Term::parse("s4"));
    }
    #[test]
    fn external_output_scopes_cannot_mutate_any_binding() {
        let mut u = Unifier::new();
        let x = Term::parse("x0");
        let c = Term::parse("c1");
        for (a, b) in [
            (Scope::OUTPUT, Scope::LEFT),
            (Scope::LEFT, Scope::OUTPUT),
            (Scope::OUTPUT, Scope::OUTPUT),
        ] {
            assert!(!u.unify(a, &x, b, &c));
            let l = Clause::parse("x0 = c1");
            assert!(!u.unify_literals(a, &l.literals[0], b, &l.literals[0], false));
        }
        assert!(u.into_maps().all(|(_, m)| m.is_empty()));
    }
    #[test]
    fn ground_specialization_requires_every_binding() {
        let mut u = Unifier::with_output_map(VariableMap::new());
        let scope = u.add_scope();
        let clause = Clause::parse("c1(x0) = x1");
        assert!(u.unify(scope, &Term::parse("x0"), scope, &Term::parse("c3")));
        let mut m = u.into_maps().find(|(s, _)| *s == scope).unwrap().1;
        assert!(m.specialize_clause(&clause).is_none());
        m.set(1, Term::parse("x1"));
        assert!(m.specialize_clause(&clause).is_none());
        m.set(1, Term::new_true());
        assert!(m.specialize_clause(&clause).is_none());
        m.set(1, Term::parse("c4"));
        assert_eq!(
            m.specialize_clause(&clause),
            Some(Clause::parse("c1(c3) = c4"))
        );
    }
    #[test]
    fn a_sparse_output_map_round_trips() {
        let value = Term::parse("c4");
        let mut u = Unifier::with_output_map(vec![None, Some(value.clone())]);
        assert_eq!(u.apply(Scope::OUTPUT, &Term::parse("x1")), value);
        let pairs: Vec<_> = u.into_maps().collect();
        assert_eq!(
            pairs,
            vec![(Scope::OUTPUT, VariableMap::from(vec![None, Some(value)]))]
        );
    }
    #[test]
    fn diagnostic_retains_empty_scopes_and_sparse_substitutions() {
        let mut u = Unifier::with_scopes(1);
        let scope = u.add_scope();
        assert!(u.unify(scope, &Term::parse("x3"), scope, &Term::parse("c1")));
        let text = u.to_string();
        assert!(
            text.contains("Scope(0)") && text.contains("Scope(1)") && text.contains("x3 -> c1"),
            "{text}"
        );
    }

    #[test]
    fn remapping_reaches_every_input_scope() {
        for count in [2, 6] {
            let mut u = Unifier::with_scopes(count);
            let last = u.scope(count - 1).unwrap();
            assert!(u.scope(count).is_none());
            let x = Term::parse("x0");
            let a = Term::parse("c2");
            let output = u.apply(last, &x);
            assert!(u.unify_internal(Scope::OUTPUT, &output, Scope::OUTPUT, &a));
            assert_eq!(u.apply(last, &x), a);
        }
    }
    use crate::term::BOOL;

    use super::*;

    fn bool_fn(head: Atom, args: Vec<Term>) -> Term {
        Term::new(BOOL, crate::term::TypeId::new(0), head, args)
    }

    #[test]
    fn test_unifying_variables() {
        let bool0 = Term::atom(BOOL, Atom::Variable(0));
        let bool1 = Term::atom(BOOL, Atom::Variable(1));
        let bool2 = Term::atom(BOOL, Atom::Variable(2));
        let fterm = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool0.clone(), bool1.clone()],
        );
        let mut u = Unifier::new();

        // Replace x0 with x1 and x1 with x2.
        assert!(u.unify_variable(Scope::LEFT, 0, Scope::OUTPUT, &bool1));
        assert!(u.unify_variable(Scope::LEFT, 1, Scope::OUTPUT, &bool2));
        let term = u.apply(Scope::LEFT, &fterm);
        assert_eq!(format!("{}", term), "g0(x1, x2)");
    }

    #[test]
    fn test_same_scope() {
        let bool0 = Term::atom(BOOL, Atom::Variable(0));
        let bool1 = Term::atom(BOOL, Atom::Variable(1));
        let bool2 = Term::atom(BOOL, Atom::Variable(2));
        let term1 = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool0.clone(), bool1.clone()],
        );
        let term2 = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool1.clone(), bool2.clone()],
        );
        let mut u = Unifier::new();

        u.assert_unify(Scope::LEFT, &term1, Scope::LEFT, &term2);
        let new1 = u.apply(Scope::LEFT, &term1);
        assert_eq!(format!("{}", new1), "g0(x0, x0)");
        let new2 = u.apply(Scope::LEFT, &term2);
        assert_eq!(format!("{}", new2), "g0(x0, x0)");
    }

    #[test]
    fn test_different_scope() {
        let bool0 = Term::atom(BOOL, Atom::Variable(0));
        let bool1 = Term::atom(BOOL, Atom::Variable(1));
        let bool2 = Term::atom(BOOL, Atom::Variable(2));
        let term1 = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool0.clone(), bool1.clone()],
        );
        let term2 = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool1.clone(), bool2.clone()],
        );
        let mut u = Unifier::new();

        u.assert_unify(Scope::LEFT, &term1, Scope::RIGHT, &term2);
        let new1 = u.apply(Scope::LEFT, &term1);
        assert_eq!(format!("{}", new1), "g0(x0, x1)");
        let new2 = u.apply(Scope::RIGHT, &term2);
        assert_eq!(format!("{}", new2), "g0(x0, x1)");
    }

    #[test]
    fn multi_argument_prefixes_respect_every_repeated_variable() {
        let a = Term::atom(
            crate::term::TypeId::new(2),
            Atom::Symbol(crate::atom::Symbol::ScopedConstant(0)),
        );
        let x = Term::atom(crate::term::TypeId::new(2), Atom::Variable(1));
        let pattern = Term::new(
            crate::term::TypeId::new(4),
            crate::term::TypeId::new(11),
            Atom::Variable(0),
            vec![x.clone(), x],
        );
        let mut full = Term::new(
            crate::term::TypeId::new(4),
            crate::term::TypeId::new(10),
            Atom::Symbol(crate::atom::Symbol::Monomorph(2)),
            vec![a.clone(), a.clone(), a.clone()],
        );
        let prefix = Term::new(
            crate::term::TypeId::new(11),
            crate::term::TypeId::new(10),
            full.head(),
            vec![a],
        );
        for matches in [true, false] {
            let mut u = Unifier::new();
            assert_eq!(u.unify(Scope::LEFT, &pattern, Scope::RIGHT, &full), matches);
            assert_eq!(
                Unifier::new().unify(Scope::RIGHT, &full, Scope::LEFT, &pattern),
                matches
            );
            let mut binding = crate::variable_map::VariableMap::new();
            assert_eq!(binding.match_ground_instance(&pattern, &full), matches);
            if matches {
                assert_eq!(u.get_mapping(Scope::LEFT, 0), Some(&prefix));
                assert_eq!(binding.get_mapping(0), Some(&prefix));
            }
            full = full.replace_at_path(
                &[2],
                Term::atom(
                    crate::term::TypeId::new(2),
                    Atom::Symbol(crate::atom::Symbol::ScopedConstant(1)),
                ),
            );
        }
        full = full.replace_at_path(
            &[2],
            Term::atom(
                crate::term::TypeId::new(2),
                Atom::Symbol(crate::atom::Symbol::ScopedConstant(0)),
            ),
        );
        full = full.replace_at_path(
            &[1],
            Term::atom(
                crate::term::TypeId::new(3),
                Atom::Symbol(crate::atom::Symbol::ScopedConstant(0)),
            ),
        );
        assert!(!Unifier::new().unify(Scope::LEFT, &pattern, Scope::RIGHT, &full));
        assert!(!crate::variable_map::VariableMap::new().match_ground_instance(&pattern, &full));
    }

    #[test]
    fn partial_application_respects_repeated_heads_in_both_directions() {
        let f = Term::atom(crate::term::TypeId::new(11), Atom::Variable(0));
        let a = Term::atom(
            crate::term::TypeId::new(2),
            Atom::Symbol(crate::atom::Symbol::ScopedConstant(0)),
        );
        let prefix = Term::new(
            crate::term::TypeId::new(11),
            crate::term::TypeId::new(10),
            Atom::Symbol(crate::atom::Symbol::Monomorph(2)),
            vec![a.clone()],
        );
        let witness = |head, x| {
            Term::new(
                crate::term::TypeId::new(4),
                crate::term::TypeId::new(14),
                Atom::Symbol(crate::atom::Symbol::Synthetic(5)),
                vec![
                    head,
                    Term::atom(crate::term::TypeId::new(2), Atom::Variable(x)),
                ],
            )
        };
        let left = Term::new(
            crate::term::TypeId::new(4),
            crate::term::TypeId::new(11),
            f.head(),
            vec![witness(f.clone(), 1)],
        );
        let right = Term::new(
            crate::term::TypeId::new(4),
            crate::term::TypeId::new(10),
            prefix.head(),
            vec![a.clone(), witness(prefix.clone(), 0)],
        );
        for reversed in [false, true] {
            let mut u = Unifier::new();
            if reversed {
                u.assert_unify(Scope::RIGHT, &right, Scope::LEFT, &left);
            } else {
                u.assert_unify(Scope::LEFT, &left, Scope::RIGHT, &right);
            }
            assert_eq!(u.get_mapping(Scope::LEFT, 0), Some(&prefix));
        }
        let mut wrong = right.clone();
        let bad = wrong.get_term_at_path(&[1, 0, 0]).unwrap();
        wrong = wrong.replace_at_path(
            &[1, 0, 0],
            Term::atom(
                bad.get_term_type(),
                Atom::Symbol(crate::atom::Symbol::ScopedConstant(1)),
            ),
        );
        assert!(!Unifier::new().unify(Scope::LEFT, &left, Scope::RIGHT, &wrong));
        let mut mistyped = right;
        let bad = mistyped.get_arg(1);
        mistyped = mistyped.replace_at_path(
            &[1],
            Term::new(
                crate::term::TypeId::new(3),
                bad.get_head_type(),
                bad.head(),
                bad.args().to_vec(),
            ),
        );
        assert!(!Unifier::new().unify(Scope::LEFT, &left, Scope::RIGHT, &mistyped));
        let recursive = Term::new(
            crate::term::TypeId::new(4),
            crate::term::TypeId::new(12),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(3)),
            vec![f, left.args()[0].clone()],
        );
        assert!(!Unifier::new().unify(Scope::LEFT, &left, Scope::LEFT, &recursive));
    }

    #[test]
    fn test_unifying_functional_variable() {
        let bool0 = Term::atom(BOOL, Atom::Variable(0));
        let const_f_term = bool_fn(
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
            vec![bool0.clone()],
        );
        let var_f_term = bool_fn(Atom::Variable(1), vec![bool0.clone()]);

        let mut u = Unifier::new();
        u.assert_unify(Scope::LEFT, &const_f_term, Scope::RIGHT, &var_f_term);
    }

    #[test]
    fn test_nested_functional_unify() {
        let left_term = Term::parse("x0(x0(c0))");
        let right_term = Term::parse("c1(x0(x1))");
        let mut u = Unifier::new();
        u.assert_unify(Scope::LEFT, &left_term, Scope::RIGHT, &right_term);
        u.print();
        assert!(u.get_mapping(Scope::LEFT, 0).unwrap().to_string() == "c1");
        assert!(u.get_mapping(Scope::RIGHT, 0).unwrap().to_string() == "c1");
        assert!(u.get_mapping(Scope::RIGHT, 1).unwrap().to_string() == "c0");
    }

    #[test]
    fn test_nested_functional_superpose() {
        let s = Term::parse("x0(x0(x1))");
        let u_subterm = Term::parse("c1(x0(x1))");
        let t = Term::parse("c2(x0, x1, c1(c1(c0)))");
        let pm_clause = Clause::parse("c2(x0, x1, c1(c1(c0))) = x0(x0(x1))");
        let target_path = &[0];
        let resolution_clause =
            Clause::parse("c1(c1(x0(x1))) != c1(x2(x3)) or c1(x0(x1)) = x2(x3)");
        let mut u = Unifier::new();
        u.assert_unify(Scope::LEFT, &s, Scope::RIGHT, &u_subterm);
        u.print();
        let literals =
            u.superpose_clauses(&t, &pm_clause, 0, target_path, &resolution_clause, 0, true);
        let new_clause = Clause::new(literals);
        assert!(
            new_clause.to_string()
                == "c1(c2(c1, x0, c1(c1(c0)))) != c1(x1(x2)) or c1(c1(x0)) = x1(x2)"
        );
    }

    #[test]
    fn test_mutual_containment_invalid_1() {
        let first = Term::parse("c0(x0, c0(x1, c1(x2)))");
        let second = Term::parse("c0(c0(x2, x1), x0)");
        let mut u = Unifier::new();
        assert!(!u.unify(Scope::LEFT, &first, Scope::LEFT, &second));
    }

    #[test]
    fn test_mutual_containment_invalid_2() {
        let first = Term::parse("c0(c0(x0, c1(x1)), x2)");
        let second = Term::parse("c0(x2, c0(x1, x0))");
        let mut u = Unifier::new();
        assert!(!u.unify(Scope::LEFT, &first, Scope::LEFT, &second));
    }

    #[test]
    fn test_recursive_reference_in_output() {
        let first = Term::parse("g2(x0, x0)");
        let second = Term::parse("g2(g2(g1(c0, x0), x0), g2(x1, x1))");
        let mut u = Unifier::new();
        assert!(!u.unify(Scope::LEFT, &first, Scope::RIGHT, &second));
    }
}

impl std::fmt::Display for Unifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "Unifier:")?;
        for (scope, map) in self.maps.iter().enumerate() {
            write!(f, "  {:?}: {}", Scope(scope), map)?;
            if scope < self.maps.len() - 1 {
                writeln!(f)?;
            }
        }
        Ok(())
    }
}

use super::kernel_context::KernelContext;
use super::local_context::LocalContext;

/// Checked boundary for terms whose declarations are external to the term.
/// Each input gets its own namespace. The unifier allocates output slots.
pub struct ScopedUnifier<'k> {
    kernel: &'k KernelContext,
    scopes: Vec<LocalContext>,
    engine: Unifier,
}
impl<'k> ScopedUnifier<'k> {
    pub fn new(kernel: &'k KernelContext) -> Self {
        Self {
            kernel,
            scopes: vec![LocalContext::empty()],
            engine: Unifier::with_scopes(1),
        }
    }
    pub fn add_input(&mut self, local: LocalContext) -> Scope {
        self.scopes.push(local);
        self.engine.add_scope()
    }
    pub fn output_context(&self) -> &LocalContext {
        &self.scopes[0]
    }
    pub fn kernel_context(&self) -> &KernelContext {
        self.kernel
    }
    pub fn into_maps(self) -> impl Iterator<Item = (Scope, VariableMap)> {
        self.engine.into_maps()
    }
    pub fn input(&self, scope: Scope) -> Result<&LocalContext, &'static str> {
        if scope == Scope::OUTPUT {
            return Err("expected an input scope");
        }
        self.scopes.get(scope.get()).ok_or("missing input scope")
    }
    pub fn check_input(&self, scope: Scope, t: &Term) -> Result<(), &'static str> {
        t.get_term_type_with_context(self.input(scope)?, self.kernel)?;
        Ok(())
    }
}
#[test]
fn input_namespaces_are_independent() {
    let k = KernelContext::new();
    let mut u = ScopedUnifier::new(&k);
    let a = u.add_input(LocalContext::new(vec![crate::term::BOOL]));
    let b = u.add_input(LocalContext::empty());
    let x = Term::atom(crate::term::BOOL, Atom::Variable(0));
    assert!(u.check_input(a, &x).is_ok());
    assert!(u.check_input(b, &x).is_err());
    assert!(u.check_input(Scope::OUTPUT, &x).is_err());
}

impl ScopedUnifier<'_> {
    fn commit(&mut self, engine: Unifier) -> Result<(), &'static str> {
        let assigned = engine.maps[0]
            .iter()
            .map(|(i, t)| (i as AtomId, t.get_term_type()));
        let vars = engine
            .maps
            .iter()
            .flat_map(|m| m.iter().flat_map(|(_, t)| t.iter_vars()));
        let declared = self
            .output_context()
            .var_types
            .iter()
            .copied()
            .enumerate()
            .map(|(i, t)| (i as AtomId, t));
        let local = LocalContext::from_variables(declared.chain(assigned).chain(vars))?;
        if local.var_types.len() != engine.maps[0].len() {
            return Err("incomplete output context");
        }
        for (map, source) in engine.maps[1..].iter().zip(&self.scopes[1..]) {
            map.validate_in(source, &local, self.kernel)?;
        }
        self.scopes[0] = local;
        self.engine = engine;
        Ok(())
    }
    fn reserve_variables(&self, terms: &[&Term]) -> Result<(), &'static str> {
        let bound = terms.iter().map(|t| t.iter_vars().count()).sum::<usize>();
        if bound + self.engine.maps[0].len() > usize::from(AtomId::MAX) + 1 {
            return Err("too many output variables");
        }
        Ok(())
    }
    pub fn unify(&mut self, a: Scope, x: &Term, b: Scope, y: &Term) -> Result<bool, &'static str> {
        self.check_input(a, x)?;
        self.check_input(b, y)?;
        self.reserve_variables(&[x, y])?;
        let mut trial = self.engine.clone();
        if !trial.unify(a, x, b, y) {
            return Ok(false);
        }
        self.commit(trial)?;
        Ok(true)
    }
    pub fn apply(&mut self, scope: Scope, t: &Term) -> Result<Term, &'static str> {
        self.check_input(scope, t)?;
        self.reserve_variables(&[t])?;
        let mut trial = self.engine.clone();
        let result = trial.apply(scope, t);
        self.commit(trial)?;
        result.get_term_type_with_context(self.output_context(), self.kernel)?;
        Ok(result)
    }
}
#[test]
fn output_declarations_survive_remapping() {
    use crate::term::BOOL;
    let k = KernelContext::new();
    let mut u = ScopedUnifier::new(&k);
    let a = u.add_input(LocalContext::new(vec![BOOL]));
    let b = u.add_input(LocalContext::new(vec![BOOL, BOOL]));
    let x = Term::atom(BOOL, Atom::Variable(0));
    let y = Term::atom(BOOL, Atom::Variable(1));
    assert!(u.apply(a, &y).is_err());
    assert!(u.unify(a, &x, b, &y).unwrap());
    assert_eq!(u.apply(b, &y).unwrap(), x);
    assert_eq!(u.output_context().var_types, vec![BOOL]);
    assert!(u.unify(a, &x, b, &Term::new_true()).unwrap());
    assert_eq!(u.apply(b, &y).unwrap(), Term::new_true());
    assert_eq!(u.output_context().var_types, vec![BOOL]);
}

impl ScopedUnifier<'_> {
    pub fn unify_compact(
        &mut self,
        a: Scope,
        x: &super::compact_term::ThinTerm,
        b: Scope,
        y: &super::compact_term::ThinTerm,
    ) -> Result<bool, &'static str> {
        let x = x.materialize(self.input(a)?, self.kernel)?;
        let y = y.materialize(self.input(b)?, self.kernel)?;
        self.unify(a, &x, b, &y)
    }
    pub fn apply_compact(
        &mut self,
        scope: Scope,
        term: &super::compact_term::ThinTerm,
    ) -> Result<super::compact_term::ThinTerm, &'static str> {
        let t = term.materialize(self.input(scope)?, self.kernel)?;
        super::compact_term::ThinTerm::encode(&self.apply(scope, &t)?)
    }

    /// Match corresponding signed equations in order, committing only a complete match.
    pub fn unify_clauses(
        &mut self,
        a: Scope,
        left: &Clause,
        b: Scope,
        right: &Clause,
    ) -> Result<bool, &'static str> {
        if left.len() != right.len() {
            return Ok(false);
        }
        left.validate_in(self.input(a)?, self.kernel)?;
        right.validate_in(self.input(b)?, self.kernel)?;
        let mut trial = self.engine.clone();
        let mut remaining = usize::from(AtomId::MAX) + 1 - trial.maps[0].len();
        for (x, y) in left.literals.iter().zip(&right.literals) {
            let count = [&x.left, &x.right, &y.left, &y.right]
                .into_iter()
                .map(|t| t.iter_vars().count())
                .sum();
            remaining = remaining
                .checked_sub(count)
                .ok_or("too many output variables")?;
            if x.positive != y.positive || !trial.unify_literals(a, x, b, y, false) {
                return Ok(false);
            }
        }
        self.commit(trial)?;
        Ok(true)
    }
}
#[test]
fn compact_unification_does_not_publish_a_failed_binding() {
    use super::compact_term::ThinTerm;
    use crate::term::BOOL;
    let k = KernelContext::new();
    let mut u = ScopedUnifier::new(&k);
    let a = u.add_input(LocalContext::new(vec![BOOL]));
    let b = u.add_input(LocalContext::empty());
    let x = ThinTerm::new_variable(0);
    assert!(u.unify_compact(a, &x, b, &x).is_err());
    assert!(u.output_context().var_types.is_empty());
    assert!(u.unify_compact(a, &x, b, &ThinTerm::new_true()).unwrap());
    assert!(u.apply_compact(a, &x).unwrap().is_true());
}

impl<'k> ScopedUnifier<'k> {
    /// Seeded output terms may refer to slots absent from the input clause.
    /// Reserve the complete output scope, including trailing unused declarations.
    pub fn with_map(
        kernel: &'k KernelContext,
        source: LocalContext,
        output: LocalContext,
        map: VariableMap,
    ) -> Result<(Self, Scope), &'static str> {
        if output.var_types.len() > usize::from(AtomId::MAX) + 1 {
            return Err("too many output variables");
        }
        for ty in source.var_types.iter().chain(&output.var_types) {
            kernel.try_get_type(*ty).ok_or("unknown type")?;
        }
        map.validate_in(&source, &output, kernel)?;
        let (mut engine, scope) = Unifier::with_map(map);
        while engine.maps[0].len() < output.var_types.len() {
            engine.maps[0].push_none();
        }
        Ok((
            Self {
                kernel,
                scopes: vec![output, source],
                engine,
            },
            scope,
        ))
    }
}
#[test]
fn a_seeded_map_reserves_unused_output_slots() {
    use crate::term::BOOL;
    let k = KernelContext::new();
    let mut map = VariableMap::new();
    let x = |id| Term::atom(BOOL, Atom::Variable(id));
    map.set(0, x(1));
    let source = LocalContext::new(vec![BOOL; 2]);
    assert!(ScopedUnifier::with_map(
        &k,
        source.clone(),
        LocalContext::new(vec![BOOL]),
        map.clone()
    )
    .is_err());
    let (mut u, s) =
        ScopedUnifier::with_map(&k, source, LocalContext::new(vec![BOOL; 3]), map).unwrap();
    assert_eq!(u.apply(s, &x(0)).unwrap(), x(1));
    assert_eq!(u.apply(s, &x(1)).unwrap(), x(3));
    assert_eq!(u.output_context().var_types, vec![BOOL; 4]);
}

#[test]
fn higher_order_unification_preserves_residual_function_types() {
    use crate::{acorn_type::AcornType, kernel::compact_term::ThinTerm, term::BOOL};
    let f = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let g = AcornType::new_functional(vec![AcornType::Bool; 2], AcornType::Bool);
    let (k, terms) = KernelContext::test_constants(&[g, f], true);
    let mut u = ScopedUnifier::new(&k);
    let a = u.add_input(LocalContext::new(vec![terms[1].get_term_type(), BOOL]));
    let b = u.add_input(LocalContext::empty());
    let application = ThinTerm::parse("x0(x1)");
    let concrete = ThinTerm::parse("c0(true, true)");
    assert_eq!(u.unify_compact(a, &application, b, &concrete), Ok(true));
    assert_eq!(u.apply_compact(a, &application).unwrap(), concrete);
    assert_eq!(
        u.apply_compact(a, &ThinTerm::new_variable(0)).unwrap(),
        ThinTerm::parse("c0(true)")
    );
    let conflict = ThinTerm::parse("c1(true)");
    assert_eq!(u.unify_compact(a, &application, b, &conflict), Ok(false));
    assert_eq!(u.apply_compact(a, &application).unwrap(), concrete);
}
