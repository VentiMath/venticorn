// Modified for Venticorn.
use std::collections::HashMap;
use std::fmt;

use crate::acorn_type::AcornType;
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::fact::Fact;
use crate::names::GlobalName;
use crate::potential_value::PotentialValue;
use crate::proof_step::Truthiness;
use crate::proposition::{MonomorphicProposition, Proposition};
use crate::type_unifier::{TypeUnifier, UnificationError};
use std::sync::Arc;

/// A sorted substitution of type variables belonging to one fact.
#[derive(PartialEq, Eq, Clone)]
struct PropParams {
    params: Vec<(String, AcornType)>,
}

impl PropParams {
    fn new(params: impl IntoIterator<Item = (String, AcornType)>) -> Self {
        let mut params: Vec<_> = params.into_iter().collect();
        params.sort();
        Self { params }
    }
}

/// Actual types for a constant, kept in declaration order rather than fact-name order.
#[derive(PartialEq, Eq, Clone)]
struct ConstantParams {
    params: Vec<AcornType>,
}

impl fmt::Display for ConstantParams {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for (i, t) in self.params.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", t)?;
        }
        Ok(())
    }
}

impl ConstantParams {
    fn new(params: Vec<AcornType>) -> Self {
        Self { params }
    }

    /// Match a single demand. In particular, preserve the exact missing
    /// instance even when the constrained parameter is nested in a family.
    fn match_demand<'t>(
        &'t self,
        demand: &'t Self,
        scope: &crate::proof_scope::ProofScope,
        formals: &[crate::acorn_type::TypeParam],
    ) -> Result<PropParams, UnificationError<'t>> {
        if self.params.len() != demand.params.len() {
            return Err(UnificationError::Mismatch);
        }
        let mut unifier = TypeUnifier::new(scope);
        for (pattern, actual) in self.params.iter().zip(&demand.params) {
            unifier.match_instance(pattern, actual)?;
        }
        // A single constant may mention only a subset of the formals, or
        // encode several of them inside a single nested argument.
        if formals
            .iter()
            .any(|formal| unifier.get(&formal.name).is_none())
        {
            return Err(UnificationError::Mismatch);
        }
        Ok(PropParams::new(unifier.into_mapping()))
    }

    /// Every replacement type must be fixed before it can drive proof search.
    fn assert_full(&self) {
        for t in &self.params {
            assert!(!t.is_generic(), "bad monomorphization: {}", self);
        }
    }
}

/// A generic proposition, its proof role and the complete substitutions already emitted.
#[derive(Clone)]
struct GenericPropInfo {
    proposition: Arc<Proposition>,
    /// Partial substitutions from several constants are not combined.
    instantiations: Arc<Vec<(PropParams, u8)>>,
}

/// A canonical generic constant's demands and occurrences share one index entry.
#[derive(Clone, Default)]
struct GenericConstantInfo {
    instantiations: Arc<Vec<(ConstantParams, u8)>>,
    occurrences: Arc<Vec<(usize, ConstantParams)>>,
}

/// The normalizer’s scope-bound index of open premises and checked applications.
/// Tracks the generic constants used by each fact and the concrete instances needed by proofs.
#[derive(Clone)]
pub struct PremiseIndex {
    // Keep declarations in their originating proof scope. Lowering a
    // query against a fresh premise set must not import these entries.
    pub(crate) witness_ids:
        HashMap<crate::atom::AtomId, Arc<crate::elaborator::witness::WitnessGroup>>,
    pub(crate) witness_shapes: HashMap<
        crate::elaborator::witness::WitnessKey,
        Arc<crate::elaborator::witness::WitnessGroup>,
    >,
    /// Immutable lexical authority; relation facts cannot grant or revive memberships.
    pub(crate) scope: crate::proof_scope::ProofScope,
    /// Generic propositions retain their own independent type-variable namespaces.
    prop_info: Vec<GenericPropInfo>,

    /// Facts that are fully monomorphized.
    /// Drained after every normalization request.
    output: Vec<MonomorphicProposition>,

    /// Facts, goals and definitions request concrete instances in declaration order.
    constant_info: HashMap<GlobalName, GenericConstantInfo>,
    /// Concrete definitions can hide generic calls. Follow them only when the
    /// defined constant occurs in a requested expression.
    dependencies: Arc<HashMap<GlobalName, Vec<ConstantInstance>>>,
    // A method can be a checked alias for a concrete definition. Keep
    // receiver types in the key so demands never cross class instances.
    wrapped: Arc<HashMap<GlobalName, Vec<ConstantInstance>>>,
    aliases: Arc<HashMap<ConstantInstance, GlobalName>>,
    expanded_at: HashMap<GlobalName, u8>,
    // Preserve dependent quantifiers until a closed index is available.
    indexed_laws: Vec<Arc<Proposition>>,
    // Local absence assumptions can disappear during clause conversion on
    // empty domains. Retain them only inside this lexical premise set.
    absent: Vec<Arc<Proposition>>,
    indexed_definitions: HashMap<GlobalName, Arc<Proposition>>,
    // Closed calls and the complete quantified statements produced by partial
    // specialization. An open call alone is not a key across binder scopes.
    requested_calls: std::collections::HashSet<AcornValue>,
}

// Generation zero is requested by a goal or local fact. Only following
// a new specialization consumes another generation.
const MAX_GENERATION: u8 = 10;

impl PremiseIndex {
    pub fn new() -> PremiseIndex {
        Self::with_scope(crate::proof_scope::ProofScope::default())
    }

    pub fn with_scope(scope: crate::proof_scope::ProofScope) -> Self {
        PremiseIndex {
            witness_ids: HashMap::new(),
            witness_shapes: HashMap::new(),
            scope,
            prop_info: vec![],
            output: vec![],
            constant_info: HashMap::new(),
            dependencies: Arc::default(),
            wrapped: Arc::default(),
            aliases: Arc::default(),
            expanded_at: HashMap::new(),
            indexed_laws: Vec::new(),
            absent: Vec::new(),
            indexed_definitions: HashMap::new(),
            requested_calls: Default::default(),
        }
    }

    pub(crate) fn proof_scope(&self) -> &crate::proof_scope::ProofScope {
        &self.scope
    }

    /// Adds a fact that could be either generic or monomorphic.
    pub fn add_fact(&mut self, fact: Fact) {
        self.insert_fact(fact, true);
    }

    /// Index the fact itself even when its concrete mentions should
    /// not trigger specializations of unrelated generic laws.
    pub(crate) fn insert_fact(&mut self, fact: Fact, demand: bool) {
        match fact {
            Fact::Proposition(proposition) => {
                if !demand
                    && matches!(
                        proposition.source.source_type,
                        crate::source::SourceType::TypeDefinition(..)
                    )
                {
                    self.index_member_equation(&proposition.value);
                }
                if !demand {
                    self.index_wrapped_definition(&proposition.value);
                }
                self.add_proposition(proposition, demand);
            }
            Fact::Definition(definition) => {
                if !demand {
                    self.index_definition(&definition);
                }
                self.add_proposition(Arc::new(definition.into_proposition()), demand)
            }
            // Only the immutable scope establishes bounds. An imported or
            // replayed relation cannot enlarge it or produce a proposition.
            Fact::Extends(..) => {}
            Fact::Instance(data, class, _) => {
                // Reflections must already belong to the captured lexical scope.
                // They cannot revive denied or not-yet-visible memberships.
                if !self.scope.has_class_membership(&data, &class) {
                    return;
                }
                // The immutable scope already contains all allowed relations;
                // no output or mutable membership table is needed.
            }
        }
    }

    // A concrete definition can hide a generic call, directly or through
    // an earlier definition. Dependencies request instances, never facts.
    fn index_definition(&mut self, definition: &crate::fact::DefinitionFact) {
        let PotentialValue::Resolved(AcornValue::Constant(c)) = definition.potential() else {
            return;
        };
        if !c.params.is_empty() {
            return;
        }
        let mut uses = vec![];
        definition.definition().find_constants(
            &|x| {
                !x.is_generic()
                    && (!x.params.is_empty() || self.dependencies.contains_key(x.global_name()))
            },
            &mut uses,
        );
        if !uses.is_empty() {
            Arc::make_mut(&mut self.dependencies)
                .entry(c.key())
                .or_default()
                .extend(uses);
        }
    }

    // For a member defined as foo<Bar>(x) = qux, a goal about qux can
    // need a generic law about foo. Index this direction only on concrete
    // names. The usual substitution checks still enforce the proof scope.
    fn index_member_equation(&mut self, mut value: &AcornValue) {
        while let AcornValue::ForAll(_, body) = value {
            value = body
        }
        let AcornValue::Binary(crate::acorn_value::BinaryOp::Equals, lhs, rhs) = value else {
            return;
        };
        let mut head = lhs.as_ref();
        while let AcornValue::Application(app) = head {
            head = &app.function
        }
        let AcornValue::Constant(member) = head else {
            return;
        };
        if member.params.is_empty() || member.is_generic() {
            return;
        }
        rhs.for_each_constant(&mut |c| {
            if c.params.is_empty() && !c.is_generic() {
                let demands = Arc::make_mut(&mut self.dependencies)
                    .entry(c.key())
                    .or_default();
                if !demands.contains(member) {
                    demands.push(member.clone())
                }
            }
        });
    }

    // A goal can mention only the closed endpoints of a chain of generic
    // axioms. Request one inhabited specialization of the middle predicate
    // when an endpoint is used. This index grants no new facts.
    fn index_axiom_endpoint(&mut self, proposition: &Proposition) {
        let [param] = proposition.params.as_slice() else {
            return;
        };
        if !proposition.source.is_axiom() {
            return;
        }
        let mut endpoints = vec![];
        proposition.value.find_constants(
            &|c| c.params.is_empty() && c.instance_type == AcornType::Bool,
            &mut endpoints,
        );
        if endpoints.is_empty() {
            return;
        }
        let actual =
            match &param.typeclass {
                None => AcornType::Bool,
                Some(bound) => {
                    // Pick a visible instance in stable scope order. A missing
                    // or denied membership must leave the law uninstantiated.
                    let Some(member) = self.scope.memberships.iter().find(|m| {
                        &m.class == bound && self.scope.has_class_membership(&m.data, bound)
                    }) else {
                        return;
                    };
                    AcornType::Data(member.data.clone(), vec![])
                }
            };
        let Ok(instance) =
            proposition.try_instantiate(&[(param.name.clone(), actual)], &self.scope)
        else {
            return;
        };
        instance.value.for_each_constant(&mut |c| {
            if c.params.is_empty() || c.is_generic() {
                return;
            }
            for endpoint in &endpoints {
                let uses = Arc::make_mut(&mut self.dependencies)
                    .entry(endpoint.key())
                    .or_default();
                if !uses.contains(c) {
                    uses.push(c.clone());
                }
            }
        });
    }

    fn add_proposition(&mut self, proposition: Arc<Proposition>, demand: bool) {
        if proposition.validate_params().is_err() {
            return;
        }
        if demand {
            self.add_monomorphs(&proposition.value);
        }
        // Modus ponens before lowering. In particular, a proof by cases
        // over an empty codomain must not require inventing an element.
        if proposition.truthiness() == Truthiness::Hypothetical && !proposition.has_generic() {
            use crate::source::SourceType;
            match (&proposition.source.source_type, &proposition.value) {
                (SourceType::Premise, AcornValue::Not(inner))
                    if matches!(inner.as_ref(), AcornValue::Exists(..))
                        && proposition.value.validate().is_ok() =>
                {
                    self.absent.push(Arc::clone(&proposition));
                }
                (
                    SourceType::Anonymous,
                    AcornValue::Binary(crate::acorn_value::BinaryOp::Implies, h, result),
                ) if self.absent.iter().any(|fact| fact.value == **h)
                    && proposition.value.validate().is_ok() =>
                {
                    let conclusion = proposition.with_value((**result).clone());
                    if let Ok(fact) = conclusion.into_monomorphic() {
                        self.output.push(fact);
                    }
                }
                _ => {}
            }
        }

        if let crate::source::SourceType::ConstantDefinition(head, _) =
            &proposition.source.source_type
        {
            if let AcornValue::Constant(head) = head.as_ref() {
                if head.instance_type.has_indices()
                    && matches!(&proposition.value,AcornValue::ForAll(ts,_) if ts.iter().any(AcornType::has_open_index))
                {
                    // A first-order clause cannot quantify an argument over a type
                    // that varies with an earlier argument. Keep its defining law
                    // and instantiate it only at fully checked, closed applications.
                    self.indexed_definitions.insert(head.key(), proposition);
                    return;
                }
            }
        }
        if !proposition.has_generic()
            && matches!(
                proposition.source.source_type,
                crate::source::SourceType::Axiom(_) | crate::source::SourceType::Theorem(_)
            )
            && matches!(&proposition.value, AcornValue::ForAll(types,_) if types.iter().any(AcornType::has_open_index))
        {
            self.indexed_laws.push(proposition);
            return;
        }
        let i = self.prop_info.len();
        let mut instances = vec![];
        proposition
            .value
            .find_constants(&|c| !c.params.is_empty() && c.is_generic(), &mut instances);
        if instances.is_empty() && proposition.has_generic() {
            // A law can have no generic head (for example, equality on an
            // arbitrary type). Preserve it for explicit checked applications.
            self.prop_info.push(GenericPropInfo {
                proposition,
                instantiations: Default::default(),
            });
            return;
        }
        if instances.is_empty() {
            // A generic fact without a constant demand cannot yet be specialized safely.
            let Ok(proposition) = Arc::unwrap_or_clone(proposition).into_monomorphic() else {
                return;
            };

            // There's nothing to monomorphize here. Just output it.
            self.output.push(proposition);
            return;
        }

        self.index_axiom_endpoint(&proposition);
        self.prop_info.push(GenericPropInfo {
            proposition,
            instantiations: Default::default(),
        });

        // Store a reference to our generic instances in the index
        for c in &instances {
            let constant_key = c.key();
            let params = ConstantParams::new(c.type_arguments().cloned().collect());
            let info = self.constant_info.entry(constant_key).or_default();
            Arc::make_mut(&mut info.occurrences).push((i, params));
        }

        // Check how this new generic fact should be monomorphized
        for c in instances {
            if let Some(info) = self.constant_info.get(c.global_name()) {
                let instance_params = ConstantParams::new(c.type_arguments().cloned().collect());
                for (monomorph_params, generation) in
                    Arc::clone(&info.instantiations).iter().cloned()
                {
                    self.try_to_monomorphize_prop(
                        i,
                        &instance_params,
                        &monomorph_params,
                        generation,
                    );
                }
            }
        }
    }

    // An exact closed application of an earlier defining equation can
    // settle a goal before distributing its quantified body into clauses.
    pub(crate) fn is_definition_instance(&self, value: &AcornValue) -> bool {
        use crate::acorn_value::BinaryOp;
        let AcornValue::Binary(BinaryOp::Equals, lhs, rhs) = value else {
            return false;
        };
        // Only compound Boolean bodies risk a clause blow-up. Simple
        // applications still request their ordinary generic premises.
        if !matches!(
            rhs.as_ref(),
            AcornValue::ForAll(..)
                | AcornValue::Exists(..)
                | AcornValue::Binary(BinaryOp::And | BinaryOp::Or | BinaryOp::Implies, ..)
        ) {
            return false;
        }
        let AcornValue::Application(call) = lhs.as_ref() else {
            return false;
        };
        let AcornValue::Constant(head) = call.function.as_ref() else {
            return false;
        };
        if head.instance_type.has_indices()
            || head.is_generic()
            || head.params.is_empty()
            || value.validate().is_err()
        {
            return false;
        }
        let Some(uses) = self.constant_info.get(&head.name) else {
            return false;
        };
        uses.occurrences.iter().any(|(i, _)| {
            let law = &self.prop_info[*i].proposition;
            matches!(
                &law.source.source_type,
                crate::source::SourceType::ConstantDefinition(..)
            ) && self
                .specialize_call(law, head, &call.args)
                .is_some_and(|p| p.value() == value)
        })
    }

    /// Open premises retain their binders, source and proof role. Applying
    /// one requires all actual arguments and the scope that owns this index.
    pub fn generic_premises(&self) -> impl Iterator<Item = &Proposition> {
        self.prop_info.iter().map(|p| p.proposition.as_ref())
    }
    pub fn specialize_premise(
        &self,
        index: usize,
        actuals: &[AcornType],
    ) -> Result<MonomorphicProposition, String> {
        let law = self
            .prop_info
            .get(index)
            .ok_or("unknown premise")?
            .proposition
            .as_ref();
        if law.params.len() != actuals.len() || actuals.iter().any(AcornType::is_generic) {
            return Err("expected one fixed type for every declared parameter".into());
        }
        let args = law
            .params
            .iter()
            .zip(actuals)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect::<Vec<_>>();
        law.try_instantiate(&args, &self.scope)?
            .into_monomorphic()
            .map_err(|_| "incomplete specialization".into())
    }

    /// Declared slots are visible to polymorphic matching before any
    /// concrete application requests the premise.
    pub fn premise_context(
        &self,
        index: usize,
        store: &mut crate::type_store::TypeStore,
    ) -> Result<crate::kernel::local_context::SignatureContext, &'static str> {
        use crate::kernel::type_expression::{TypeAtom, TypeExpression as T};
        let law = &self
            .prop_info
            .get(index)
            .ok_or("unknown premise")?
            .proposition;
        let mut context = crate::kernel::local_context::SignatureContext::default();
        for p in &law.params {
            let kind = match &p.typeclass {
                Some(c) => T::atom(TypeAtom::Class(store.add_typeclass(c))),
                None => T::universe(),
            };
            context.push(kind)?;
        }
        context.validate_clause(store)?;
        Ok(context)
    }

    /// Extract checked monomorphic propositions without weakening their metadata guarantee.
    pub fn take_monomorphic(&mut self) -> Vec<MonomorphicProposition> {
        std::mem::take(&mut self.output)
    }

    /// Compatibility output recovers the general representation without cloning.
    pub fn take_propositions(&mut self) -> Vec<Proposition> {
        self.take_monomorphic()
            .into_iter()
            .map(MonomorphicProposition::into_proposition)
            .collect()
    }

    /// Compatibility output derives each role from the moved proposition.
    pub fn take_output(&mut self) -> Vec<(Proposition, Truthiness)> {
        self.take_propositions()
            .into_iter()
            .map(|proposition| {
                let truthiness = proposition.truthiness();
                (proposition, truthiness)
            })
            .collect()
    }

    /// Compatibility collection; each proposition and role move without cloning.
    pub fn take_facts(&mut self) -> Vec<Fact> {
        self.take_propositions()
            .into_iter()
            .map(Fact::from)
            .collect()
    }

    /// Monomorphizes a generic constant.
    /// For every fact that uses this constant, we want to monomorphize the fact to use this
    /// form of the generic constant.
    fn monomorphize_matching_props(
        &mut self,
        constant_key: &GlobalName,
        monomorph_params: &ConstantParams,
        generation: u8,
    ) {
        monomorph_params.assert_full();
        let info = self.constant_info.entry(constant_key.clone()).or_default();
        if let Some(i) = info
            .instantiations
            .iter()
            .position(|(params, _)| params == monomorph_params)
        {
            if info.instantiations[i].1 <= generation {
                return;
            }
            Arc::make_mut(&mut info.instantiations)[i].1 = generation;
        } else {
            Arc::make_mut(&mut info.instantiations).push((monomorph_params.clone(), generation));
        }

        // Recursion changes demand state, never the stored occurrences.
        let occurrences = Arc::clone(&info.occurrences);
        for (prop_id, instance_params) in occurrences.iter() {
            self.try_to_monomorphize_prop(*prop_id, instance_params, monomorph_params, generation);
        }
    }

    /// Try to monomorphize the given fact so that the given params match.
    /// The instance params are the way this instance was parameterized in the fact.
    /// The monomorph params are how we would like to parametrize this instance.
    /// It may or may not be possible to match them up.
    /// For example, this may be a fact about `foo<bool, T>`, and our goal
    /// is saying something about `foo<Nat, Nat>`.
    fn try_to_monomorphize_prop(
        &mut self,
        prop_id: usize,
        instance_params: &ConstantParams,
        monomorph_params: &ConstantParams,
        generation: u8,
    ) {
        let formals = &self.prop_info[prop_id].proposition.params;
        // A missing instance is final for this scope. Adding a reflected
        // relation later cannot make the substitution admissible.
        let Ok(prop_params) = instance_params.match_demand(monomorph_params, &self.scope, formals)
        else {
            return;
        };

        let previous = self.prop_info[prop_id]
            .instantiations
            .iter()
            .position(|(params, _)| *params == prop_params);
        // Expand a checked instance at most once indirectly. A leaf that hit
        // the generation limit has not yet expanded. An explicit request can
        // also reopen an earlier indirect match with the full budget.
        if previous.is_some_and(|i| {
            let prior = self.prop_info[prop_id].instantiations[i].1;
            prior <= generation || (generation != 0 && prior < MAX_GENERATION)
        }) {
            return;
        }

        // Check every formal, value and definition bound before substitution and emission.
        let Ok(monomorphic_prop) = self.prop_info[prop_id]
            .proposition
            .try_instantiate(&prop_params.params, &self.scope)
        else {
            return;
        };
        let Ok(monomorphic_prop) = monomorphic_prop.into_monomorphic() else {
            // Matching one constant may leave other type variables in the fact unresolved.
            // Do not emit or remember an incomplete substitution.
            return;
        };
        // A direct request can reveal new dependencies. Never emit the same
        // checked proposition twice, even after output has been consumed.
        let seen = Arc::make_mut(&mut self.prop_info[prop_id].instantiations);
        if let Some(i) = previous {
            seen[i].1 = generation;
        } else {
            seen.push((prop_params, generation));
        }
        if generation < MAX_GENERATION {
            self.expand(monomorphic_prop.value(), generation + 1);
        }
        if previous.is_none() {
            tracing::trace!(prop_id, generation, value=%monomorphic_prop.value(), "emitting instance");
            self.output.push(monomorphic_prop);
        }
    }

    pub(crate) fn record_alias(
        &mut self,
        generic: &ConstantInstance,
        implementation: &ConstantInstance,
    ) {
        if !generic.params.is_empty() && implementation.params.is_empty() {
            Arc::make_mut(&mut self.aliases).insert(generic.clone(), implementation.key());
        }
    }

    // An equation of the form wrap[T](f(x)) = make(g(x)) can be the
    // only occurrence of wrap[T]. A request for f needs its laws too.
    fn index_wrapped_definition(&mut self, mut value: &AcornValue) {
        while let AcornValue::ForAll(_, body) = value {
            value = body;
        }
        let AcornValue::Binary(crate::acorn_value::BinaryOp::Equals, a, b) = value else {
            return;
        };
        for (side, other) in [(a, b), (b, a)] {
            let (AcornValue::Application(app), AcornValue::Application(rhs)) =
                (side.as_ref(), other.as_ref())
            else {
                continue;
            };
            let (
                AcornValue::Constant(c),
                [AcornValue::Application(inner)],
                [AcornValue::Application(peer)],
            ) = (
                app.function.as_ref(),
                app.args.as_slice(),
                rhs.args.as_slice(),
            )
            else {
                continue;
            };
            let AcornValue::Constant(head) = inner.function.as_ref() else {
                continue;
            };
            if !c.params.is_empty()
                && !c.is_generic()
                && head.params.is_empty()
                && !head.is_generic()
                && !inner.args.is_empty()
                && inner.args == peer.args
                && inner
                    .args
                    .iter()
                    .all(|x| matches!(x, AcornValue::Variable(..)))
            {
                let deps = Arc::make_mut(&mut self.wrapped)
                    .entry(head.key())
                    .or_default();
                if !deps.contains(c) {
                    deps.push(c.clone());
                }
            }
        }
    }

    // A match can acquire a concrete scrutinee only after the
    // definition is specialized. Require the same constructor instance
    // and the exact telescope from the checked pattern.
    fn reduce_closed_case(rhs: &AcornValue) -> Option<AcornValue> {
        let AcornValue::Match(scrutinee, cases) = rhs else {
            return None;
        };
        let AcornValue::Application(input) = scrutinee.as_ref() else {
            return None;
        };
        input.function.constant_name()?;
        for (types, pattern, result) in cases {
            let AcornValue::Application(p) = pattern else {
                continue;
            };
            if p.function != input.function
                || types.len() != input.args.len()
                || p.args.len() != types.len()
            {
                continue;
            }
            for (i, arg) in p.args.iter().enumerate() {
                let AcornValue::Variable(slot, ty) = arg else {
                    return None;
                };
                if usize::from(*slot) != i || ty != &types[i] || !input.args[i].is_type(ty) {
                    return None;
                }
            }
            let reduced = result.clone().bind_values(0, 0, &input.args);
            reduced.validate().ok()?;
            return (reduced.get_type() == result.get_type()).then_some(reduced);
        }
        None
    }

    fn specialize_call(
        &self,
        law: &Proposition,
        c: &ConstantInstance,
        args: &[AcornValue],
    ) -> Option<MonomorphicProposition> {
        if law.params.len() != c.params.len() {
            return None;
        }
        let substitutions = law
            .params
            .iter()
            .zip(&c.params)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect::<Vec<_>>();
        let applied = law.try_instantiate(&substitutions, &self.scope).ok()?;
        let crate::source::SourceType::ConstantDefinition(head, _) = &applied.source.source_type
        else {
            return None;
        };
        let AcornValue::Constant(head) = head.as_ref() else {
            return None;
        };
        if head != c {
            return None;
        }
        let AcornValue::ForAll(types, body) = &applied.value else {
            return None;
        };
        // A partially applied indexed function can occur as a structure
        // field. Only its supplied prefix may be instantiated here.
        if args.len() > types.len() {
            return None;
        }
        // A call under a quantifier can still have a closed prefix.
        // Instantiate only that prefix. Quantify every remaining input
        // of the definition, without capturing any caller variables.
        let count = args
            .iter()
            .take_while(|a| !a.is_generic() && a.validate().is_ok())
            .count();
        if count == 0 {
            return None;
        }
        let args = &args[..count];
        for (i, (ty, arg)) in types.iter().zip(args).enumerate() {
            let expected = if ty.has_indices() {
                ty.map_indices(&|v| v.bind_values(0, 0, &args[..i]))
            } else {
                ty.clone()
            };
            if !arg.is_type(&expected) {
                return None;
            }
        }
        let bind = |v: AcornValue| v.bind_values(0, 0, args);
        let rest: Vec<_> = types[count..]
            .iter()
            .map(|t| t.map_indices(&bind))
            .collect();
        if rest.iter().any(AcornType::has_open_index) {
            return None;
        }
        let mut body = bind((**body).clone());
        if rest.is_empty() {
            if let AcornValue::Binary(crate::acorn_value::BinaryOp::Equals, _, rhs) = &mut body {
                if let Some(reduced) = Self::reduce_closed_case(rhs) {
                    **rhs = reduced;
                }
            }
        }
        let value = AcornValue::forall(rest, body);
        value.validate().ok()?;
        let mut p = applied.with_value(value);
        p.arg_count = types.len() - count;
        p.into_monomorphic().ok()
    }

    // A universal law may quantify an index also present in the type of
    // a later constant. Specialize both together, before lowering to
    // first-order terms. Require a closed, typed index. When the law
    // still quantifies over the indexed family, emit the whole universal
    // statement with its hypotheses, never just the conclusion.
    fn demand_indexed_law(&mut self, term: &AcornValue) {
        let AcornValue::Constant(head) = term.unapply() else {
            return;
        };
        if head.is_generic() || !head.instance_type.has_indices() {
            return;
        }
        let Some(info) = self.constant_info.get(&head.name) else {
            return;
        };
        let mut spine = vec![];
        let mut f = term;
        while let AcornValue::Application(call) = f {
            spine.push(&call.args);
            f = call.function.as_ref();
        }
        let args: Vec<_> = spine.into_iter().rev().flatten().cloned().collect();
        let Some(AcornValue::Constant(index)) = args.first() else {
            return;
        };
        if !matches!(&index.name.local_name,crate::names::LocalName::Unqualified(s) if s=="$index")
            || term.validate().is_err()
        {
            return;
        }
        let flat = AcornValue::apply(f.clone(), args.clone());
        let actual = ConstantParams::new(head.params.clone());
        for (id, pattern) in info.occurrences.iter() {
            let law = &self.prop_info[*id].proposition;
            let Ok(params) = pattern.match_demand(&actual, &self.scope, &law.params) else {
                continue;
            };
            let Ok(applied) = law.try_instantiate(&params.params, &self.scope) else {
                continue;
            };
            let AcornValue::ForAll(types, body) = &applied.value else {
                continue;
            };
            if types.len() != 1 || !args[0].is_type(&types[0]) {
                continue;
            }
            let value = (**body).clone().bind_values(0, 0, &args[..1]);
            if value.get_type() != AcornType::Bool || value.validate().is_err() {
                continue;
            }
            let nested = if let AcornValue::ForAll(remaining, _) = &value {
                if !matches!(body.as_ref(), AcornValue::ForAll(ts, _) if ts.iter().any(AcornType::has_open_index))
                    || remaining.iter().any(AcornType::has_open_index)
                    || !matches!(
                        law.source.source_type,
                        crate::source::SourceType::Axiom(_) | crate::source::SourceType::Theorem(_)
                    )
                {
                    continue;
                }
                if self.requested_calls.contains(&value) {
                    continue;
                }
                true
            } else if value == *term || value == flat {
                false
            } else {
                continue;
            };
            let mut proof = applied.with_value(value);
            proof.arg_count = proof.arg_count.saturating_sub(1);
            if let Ok(fact) = proof.into_monomorphic() {
                if nested {
                    self.requested_calls.insert(fact.value().clone());
                }
                self.output.push(fact);
                if !nested {
                    return;
                }
            }
        }
    }

    // For forall(n, x: F[n]), expose forall(x: F[k]) only when k is
    // closed and has the declared type. Keep every remaining binder,
    // including existential witnesses, and validate the whole result.
    fn specialize_law_indices(&mut self, value: &AcornValue) {
        let mut indices = Vec::new();
        value.visit_until(&mut |term| {
            if let AcornValue::Constant(c) = term {
                for ty in &c.params {
                    if let AcornType::Index(v) = ty {
                        if !v.is_generic() && v.validate().is_ok() && !indices.contains(v) {
                            indices.push(v.clone());
                        }
                    }
                }
            }
            false
        });
        for k in indices {
            for p in &self.indexed_laws {
                let AcornValue::ForAll(types, body) = &p.value else {
                    continue;
                };
                let Some((first, rest)) = types.split_first() else {
                    continue;
                };
                if !k.is_type(first) {
                    continue;
                }
                let bind = |v: AcornValue| v.bind_values(0, 0, std::slice::from_ref(&*k));
                let args: Vec<_> = rest.iter().map(|t| t.map_indices(&bind)).collect();
                if args.iter().any(AcornType::has_open_index) {
                    continue;
                }
                let result = AcornValue::forall(args, bind((**body).clone()));
                if result.validate().is_err() {
                    continue;
                }
                let mut fact = p.with_value(result);
                fact.arg_count = fact.arg_count.saturating_sub(1);
                if let Ok(checked) = fact.into_monomorphic() {
                    self.output.push(checked)
                }
            }
        }
    }

    pub fn add_monomorphs(&mut self, value: &AcornValue) {
        if !self.indexed_laws.is_empty() {
            self.specialize_law_indices(value);
        }

        self.demand_indexed_calls(value, 0);
        self.expand(value, 0);
    }

    fn demand_indexed_calls(&mut self, value: &AcornValue, depth: u8) {
        if !self.indexed_definitions.is_empty() {
            value.visit_until(&mut |term| {
                if let AcornValue::Application(call) = term {
                    if matches!(call.args.first(),Some(AcornValue::Constant(c)) if matches!(&c.name.local_name,crate::names::LocalName::Unqualified(s) if s=="$index"))||matches!(call.function.as_ref(),AcornValue::Application(_)){
                        self.demand_indexed_law(term);
                    }
                    if let AcornValue::Constant(c) = call.function.as_ref() {
                        if let Some(p) = self.indexed_definitions.get(&c.name) {
                            if !c.is_generic()
                                && !self.requested_calls.contains(term)
                            {
                                if let Some(fact) = self.specialize_call(p, c, &call.args) {
                                    let key = if matches!(fact.value(), AcornValue::ForAll(..)) {
                                        fact.value()
                                    } else {
                                        term
                                    };
                                    if self.requested_calls.insert(key.clone()) {
                                        // An instantiated definition can introduce a
                                        // second indexed call absent from the query.
                                        // Bound unfolding even for recursive definitions.
                                        if depth<2 {
                                            self.demand_indexed_calls(fact.value(),depth+1);
                                        }
                                        self.output.push(fact);
                                    }
                                }
                            }
                        }
                    }
                }
                false
            });
        }
    }

    fn expand(&mut self, value: &AcornValue, generation: u8) {
        value.for_each_constant(&mut |c| self.demand_constant(c, generation));
    }

    fn demand_constant(&mut self, c: &ConstantInstance, generation: u8) {
        // An index referring to a quantified variable in the requesting
        // expression cannot escape into a separately quantified fact.
        if c.params.iter().any(AcornType::has_open_index) {
            return;
        }

        if c.params.is_empty() {
            if self.dependencies.contains_key(c.global_name()) {
                if self
                    .expanded_at
                    .get(c.global_name())
                    .is_some_and(|best| *best <= generation)
                {
                    return;
                }
                self.expanded_at.insert(c.key(), generation);
                let dependencies = Arc::clone(&self.dependencies);
                for dep in &dependencies[c.global_name()] {
                    self.demand_constant(dep, generation);
                }
            }
        } else if !c.is_generic() {
            let wrapped = Arc::clone(&self.wrapped);
            if let Some(wrappers) = self.aliases.get(c).and_then(|target| wrapped.get(target)) {
                for wrapper in wrappers {
                    self.monomorphize_matching_props(
                        wrapper.global_name(),
                        &ConstantParams::new(wrapper.params.clone()),
                        generation,
                    );
                }
            }
            self.monomorphize_matching_props(
                c.global_name(),
                &ConstantParams::new(c.type_arguments().cloned().collect()),
                generation,
            );
        }
    }
}

#[cfg(test)]
mod membership_fact_tests {
    use super::*;
    use crate::acorn_type::{Datatype, TypeParam, Typeclass};
    use crate::project::Project;
    use crate::proof_scope::ProofScope;
    use crate::proposition::{Source, SourceType};
    use crate::saturation::{Outcome, Prover};

    #[test]
    fn nested_demands_report_the_missing_instance_and_discard_partial_bindings() {
        let bound = Typeclass {
            module_id: crate::module::ModuleId(2),
            name: "Marked".into(),
        };
        let data = Datatype::new(crate::module::ModuleId(3), "Item".into());
        let wrap = |x| {
            AcornType::Data(
                Datatype::new(crate::module::ModuleId(4), "Box".into()),
                vec![x],
            )
        };
        let formals = [
            TypeParam::unconstrained("T"),
            TypeParam {
                name: "U".into(),
                typeclass: Some(bound.clone()),
            },
        ];
        let pattern = ConstantParams::new(vec![
            AcornType::Variable(formals[0].clone()),
            wrap(AcornType::Variable(formals[1].clone())),
        ]);
        let demand = ConstantParams::new(vec![
            AcornType::Bool,
            wrap(AcornType::Data(data.clone(), vec![])),
        ]);
        let mut allowed = ProofScope::default();
        allowed.record_instance(data.module_id, &data.name, &bound);
        let mut denied = allowed.clone();
        denied.deny_instance(data.module_id, &data.name, &bound);
        assert_eq!(
            pattern.match_demand(&demand, &denied, &formals).err(),
            Some(UnificationError::MissingInstance(&data, &bound))
        );
        let result = pattern.match_demand(&demand, &allowed, &formals).unwrap();
        assert_eq!(
            result.params,
            vec![
                ("T".into(), AcornType::Bool),
                ("U".into(), AcornType::Data(data, vec![]))
            ]
        );
    }

    #[test]
    fn reflected_membership_cannot_grant_or_revive_bounded_proof_authority() {
        let class = Typeclass {
            module_id: crate::module::ModuleId(2),
            name: "Marked".into(),
        };
        let foreign = Typeclass {
            module_id: crate::module::ModuleId(9),
            name: "Marked".into(),
        };
        let data = Datatype::new(crate::module::ModuleId(3), "Item".into());
        let actual = AcornType::Data(data.clone(), vec![]);
        let formal = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        let predicate = |actual| {
            AcornValue::constant(
                crate::module::ModuleId(2),
                "flag".into(),
                vec![actual],
                AcornType::Bool,
            )
        };
        let law = Fact::new(
            Proposition::new(predicate(formal), Source::mock()),
            Truthiness::Factual,
        );
        let goal = Proposition::new(predicate(actual), Source::mock());
        let reflection = Fact::Instance(
            data.clone(),
            class.clone(),
            Source {
                module: data.module_id,
                source_type: SourceType::Instance(data.name.clone(), class.name.clone()),
                ..Source::mock()
            },
        );
        assert!(reflection.as_proposition().is_none());
        assert!(reflection.truthiness().is_none());
        assert!(reflection.clone().into_proposition().is_none());
        let mut allowed = ProofScope::default();
        allowed.record_instance(data.module_id, &data.name, &class);
        let mut denied = allowed.clone();
        denied.deny_instance(data.module_id, &data.name, &class);
        let mut wrong_owner = ProofScope::default();
        wrong_owner.record_instance(data.module_id, &data.name, &foreign);
        let project = Project::new_mock();
        for (scope, expected) in [
            (ProofScope::default(), Outcome::Exhausted),
            (denied, Outcome::Exhausted),
            (wrong_owner, Outcome::Exhausted),
            (allowed, Outcome::Success),
        ] {
            for reflect_first in [true, false] {
                let original_scope = scope.clone();
                let mut mono = PremiseIndex::with_scope(scope.clone());
                mono.add_fact(reflection.clone());
                assert_eq!(mono.scope, original_scope);
                assert!(mono.take_output().is_empty());
                let mut prover = Prover::with_scope(&project, false, scope.clone());
                if reflect_first {
                    prover.add_fact(reflection.clone());
                }
                prover.add_fact(law.clone());
                if !reflect_first {
                    prover.add_fact(reflection.clone());
                }
                let mut context = crate::goal::Goal::new(
                    &crate::environment::Environment::new(crate::module::ModuleId(2)),
                    goal.clone(),
                    0,
                    0,
                )
                .unwrap();
                context.proof_scope = scope.clone();
                prover.set_goal(&context);
                let mut shallow = prover.clone();
                assert_eq!(prover.quick_search(), expected);
                assert_eq!(shallow.quick_verification_search(), expected);
                if expected == Outcome::Success {
                    assert!(prover.get_proof().is_some());
                }
            }
        }
    }
}

#[cfg(test)]
mod extension_tests {
    use super::PremiseIndex;
    use crate::{acorn_type::Typeclass, fact::Fact, source::Source};
    #[test]
    fn a_reflected_extension_cannot_grant_a_bound() {
        let tc = |name: &str| Typeclass {
            module_id: crate::module::ModuleId(1),
            name: name.into(),
        };
        let (child, base) = (tc("Child"), tc("Base"));
        let relation = Fact::Extends(child.clone(), [base.clone()].into(), Source::mock());
        assert!(relation.as_proposition().is_none());
        let mut mono = PremiseIndex::new();
        mono.add_fact(relation.clone());
        mono.add_fact(relation);
        assert!(!mono.proof_scope().extends(&child, &base));
        assert!(mono.take_output().is_empty());
    }
}

impl PremiseIndex {
    /// Collect concrete root requests in traversal order. Follow definition
    /// edges without asking the generic index to instantiate anything.
    pub(crate) fn roots(&self, value: &AcornValue) -> Vec<ConstantInstance> {
        fn visit(
            m: &PremiseIndex,
            c: &ConstantInstance,
            seen: &mut std::collections::HashSet<GlobalName>,
            out: &mut Vec<ConstantInstance>,
        ) {
            if !c.params.is_empty() {
                if !c.is_generic() && !out.contains(c) {
                    out.push(c.clone());
                }
            } else if let Some(deps) = m.dependencies.get(c.global_name()) {
                if seen.insert(c.key()) {
                    for dep in deps {
                        visit(m, dep, seen, out);
                    }
                }
            }
        }
        let mut seen = std::collections::HashSet::new();
        let mut out = vec![];
        value.for_each_constant(&mut |c| visit(self, c, &mut seen, &mut out));
        out
    }
}

#[cfg(test)]
#[test]
fn an_open_premise_without_a_generic_head_requires_an_explicit_application() {
    use crate::{acorn_type::TypeParam, source::Source};
    let mut index = PremiseIndex::new();
    let law = Proposition::generic(
        AcornValue::Bool(true),
        vec![TypeParam::unconstrained("T")],
        Source::mock(),
    );
    index.add_fact(Fact::new(law, Truthiness::Hypothetical));
    assert!(index.take_monomorphic().is_empty());
    assert_eq!(index.generic_premises().count(), 1);
    assert!(index.specialize_premise(0, &[]).is_err());
    assert!(index.specialize_premise(1, &[AcornType::Bool]).is_err());
    let fixed = index.specialize_premise(0, &[AcornType::Bool]).unwrap();
    assert_eq!(fixed.truthiness(), Truthiness::Hypothetical);
    assert!(!fixed.proposition().has_generic());
}

#[cfg(test)]
#[test]
fn generic_premises_preserve_class_constraints_in_the_declared_order() {
    use crate::{
        acorn_type::{TypeParam, Typeclass},
        kernel::type_expression::TypeAtom,
        module::ModuleId,
        source::Source,
    };
    let class = Typeclass {
        module_id: ModuleId(9),
        name: "Ordered".into(),
    };
    let t = TypeParam {
        name: "T".into(),
        typeclass: Some(class.clone()),
    };
    let value = AcornValue::constant(
        ModuleId(9),
        "flag".into(),
        vec![AcornType::Variable(t.clone())],
        AcornType::Bool,
    );
    let law = Proposition::generic(
        value,
        vec![TypeParam::unconstrained("U"), t],
        Source::mock(),
    );
    let mut index = PremiseIndex::new();
    index.add_fact(Fact::new(law, Truthiness::Factual));
    let mut store = crate::type_store::TypeStore::new();
    let ctx = index.premise_context(0, &mut store).unwrap();
    assert!(ctx.get(0).unwrap().is_universe());
    let cid = store.get_typeclass_id(&class).unwrap();
    assert_eq!(ctx.get(1).unwrap().atom(), Some(TypeAtom::Class(cid)));
    assert!(index
        .specialize_premise(0, &[AcornType::Bool, AcornType::Bool])
        .is_err());
}

#[test]
fn only_the_matching_method_requests_wrapper_laws() {
    use crate::module::ModuleId;
    let b = AcornType::Bool;
    let call = |name: &str, params: Vec<AcornType>| {
        AcornValue::constant(
            ModuleId(3),
            name.into(),
            params,
            AcornType::functional(vec![b.clone()], b.clone()),
        )
    };
    let f = call("f", vec![]);
    let wrap = call("wrap", vec![b.clone()]);
    let method = call("map", vec![b.clone()]);
    let other = call(
        "map",
        vec![AcornType::functional(vec![b.clone()], b.clone())],
    );
    let app = |f, g| {
        AcornValue::apply(
            f,
            vec![AcornValue::apply(
                g,
                vec![AcornValue::Variable(0, b.clone())],
            )],
        )
    };
    let equation = AcornValue::equals(
        app(wrap.clone(), f.clone()),
        app(call("make", vec![]), call("g", vec![])),
    );
    let mut p = PremiseIndex::new();
    p.index_wrapped_definition(&equation);
    let c = |v: AcornValue| match v {
        AcornValue::Constant(c) => c,
        _ => unreachable!(),
    };
    p.record_alias(&c(method.clone()), &c(f));
    let key = c(wrap).key();
    p.add_monomorphs(&other);
    assert!(!p.constant_info.contains_key(&key));
    p.add_monomorphs(&method);
    assert_eq!(p.constant_info[&key].instantiations.len(), 1);
}
