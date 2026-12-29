// Modified for Venticorn.
use super::*;
use crate::clause::LiteralTrace;
use crate::code_generator::ProofRenderer;
use crate::unifier::Unifier;
use crate::variable_map::VariableMap;

/// Ground inference-local output slots without modifying the search
/// normalizer. Strict reconstruction never invents additional symbols.
struct ProofChoices<'a>(
    Option<std::borrow::Cow<'a, KernelContext>>,
    Option<&'a BindingMap>,
);

impl ProofChoices<'_> {
    fn example(
        normalizer: &mut std::borrow::Cow<'_, KernelContext>,
        bindings: Option<&BindingMap>,
        ty: crate::term::ClosedType,
    ) -> Result<crate::term::Term, CodeGenError> {
        let signature = normalizer
            .denormalize_type(ty)
            .map_err(CodeGenError::UnhandledValue)?;
        let term = match bindings.and_then(|bindings| bindings.find_inhabitant(signature)) {
            Some(value) => normalizer.to_mut().proof_example(value),
            None => normalizer
                .symbol_table()
                .registered_example(ty)
                .ok_or_else(|| format!("missing concrete example of {signature}")),
        }
        .map_err(CodeGenError::UnhandledValue)?;
        if term.has_any_variable() || term.get_term_type() != ty {
            return Err(CodeGenError::internal("invalid choice for proof variable"));
        }

        Ok(term)
    }
    fn ground(&mut self, maps: &mut [VariableMap]) -> Result<(), CodeGenError> {
        let Some(normalizer) = self.0.as_mut() else {
            return Ok(());
        };
        let mut slots = std::collections::BTreeMap::new();
        for map in maps.iter() {
            map.unresolved_types(&mut slots)
                .map_err(CodeGenError::internal)?;
        }
        if slots.is_empty() {
            return Ok(());
        }
        // A single eliminated slot needs only one witness, shared across
        // every premise. Avoid building the two lookup tables for this case.
        if slots.len() == 1 {
            let (&id, &ty) = slots.first_key_value().unwrap();
            let term = Self::example(normalizer, self.1, ty)?;
            for map in maps {
                map.compose_outputs(|slot| (slot == id).then_some(&term));
            }
            return Ok(());
        }
        let mut choices = std::collections::BTreeMap::new();
        // These are unconstrained output variables of one inference.
        // Any checked inhabitant of the required type suffices for all
        // such slots. Existential witnesses never enter this table.
        let mut by_type = std::collections::BTreeMap::<_, crate::term::Term>::new();
        for (&id, &ty) in &slots {
            let term = match by_type.entry(ty) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.get().clone(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let term = Self::example(normalizer, self.1, ty)?;
                    entry.insert(term.clone());
                    term
                }
            };
            choices.insert(id, term);
        }
        for map in maps {
            // The output scope was checked across all premises before creating
            // any choices. A replacement is ground and cannot introduce slots.
            map.compose_outputs(|id| choices.get(&id));
        }
        Ok(())
    }
}

/// The base scope belongs to the rule being replayed. Each eliminated
/// literal has its own scope, even when several refer to the same step.
struct TraceInputs {
    base: VariableMap,
    eliminations: Vec<(ProofStepId, VariableMap)>,
}

impl Proof<'_> {
    fn generic_clause(&self, id: ConcreteStepId) -> Result<&Clause, CodeGenError> {
        let step = self
            .proof_step(id.proof_step())
            .ok_or_else(|| CodeGenError::internal("missing input clause"))?;
        match id {
            ConcreteStepId::Output(_) => Ok(&step.clause),
            ConcreteStepId::Assumption(_) => match &step.rule {
                Rule::Assumption(info) => info
                    .original
                    .as_ref()
                    .map(|pair| &pair.0)
                    .ok_or_else(|| CodeGenError::internal("missing original assumption")),
                _ => Err(CodeGenError::internal("expected an assumption")),
            },
        }
    }

    fn input_clause(&self, id: ProofStepId) -> Result<&Clause, CodeGenError> {
        if id == ProofStepId::Final {
            return Err(CodeGenError::internal("contradiction cannot be a premise"));
        }
        self.generic_clause(ConcreteStepId::Output(id))
    }

    /// Only cite a universal that the checker indexes before the application.
    /// A unary inference on a resolved or rewritten clause still depends on
    /// that search-only deduction. Emit the checked ground step in that case.
    fn indexed_universal(&self, step: &ProofStep) -> bool {
        let mut step = step;
        while step.simplification_rules.is_empty() {
            match &step.rule {
                Rule::Assumption(info) => return info.original.is_none(),
                Rule::EqualityResolution(info)
                | Rule::EqualityFactoring(info)
                | Rule::BooleanReduction(info) => {
                    let Some(parent) = self.proof_step(ProofStepId::Active(info.id)) else {
                        return false;
                    };
                    step = parent;
                }
                _ => return false,
            }
        }
        false
    }

    /// Recover one ground substitution per use of an inference premise.
    /// Repeated uses of a universal premise are independently quantified.
    pub fn reconstruct_step(
        &self,
        step: &ProofStep,
        output: VariableMap,
    ) -> Result<Vec<(ProofStepId, VariableMap)>, CodeGenError> {
        self.reconstruct_step_ref(step, &output, &mut ProofChoices(None, None))
    }

    fn reconstruct_step_ref(
        &self,
        step: &ProofStep,
        output: &VariableMap,
        choices: &mut ProofChoices,
    ) -> Result<Vec<(ProofStepId, VariableMap)>, CodeGenError> {
        if output.output_has_any_variable() {
            return Err(CodeGenError::internal(
                "inference output contains an unresolved variable",
            ));
        }
        let trace = step.trace.as_ref().ok_or_else(|| {
            CodeGenError::internal(format!("missing inference trace for {}", step.clause))
        })?;
        let source_id = step
            .rule
            .trace_source()
            .ok_or_else(|| CodeGenError::internal("unexpected inference trace"))?;
        let source_id = ProofStepId::Active(source_id);
        if let Rule::Extensionality(_) = &step.rule {
            // A single ground instance would not justify extensionality.
            // Require a universal premise present in the original context.
            let premise = self
                .proof_step(source_id)
                .and_then(ProofStep::initial_assumption)
                .filter(|p| self.input_clause(source_id).ok() == Some(*p))
                .ok_or_else(|| CodeGenError::internal("missing universal equality premise"))?;
            let equality = premise
                .extensionality_with(|ty, arg| {
                    ty.apply(self.normalizer.kernel_context().type_store(), arg)
                })
                .ok_or_else(|| CodeGenError::internal("invalid extensionality premise"))?;
            let inputs =
                self.reconstruct_literals(step, output, &[equality], trace, None, choices)?;
            return Ok(inputs.eliminations);
        }
        if let Rule::BooleanReduction(info) = &step.rule {
            let Some(crate::proof_step::DirectDetail::Boolean {
                literal,
                left_positive,
            }) = info.detail
            else {
                return Err(CodeGenError::internal("missing Boolean reduction position"));
            };
            // Regenerate the two literals from the premise. Never accept a
            // split supplied by a trace without checking its signs and types.
            let row = self
                .input_clause(source_id)?
                .boolean_reduction(literal, left_positive)
                .ok_or_else(|| CodeGenError::internal("invalid Boolean reduction"))?;
            let TraceInputs {
                base,
                mut eliminations,
            } = self.reconstruct_literals(step, output, &row, trace, None, choices)?;
            eliminations.push((source_id, base));
            return Ok(eliminations);
        }
        if let Rule::Injectivity(info) = &step.rule {
            let Some(crate::proof_step::DirectDetail::Function { literal, argument }) = info.detail
            else {
                return Err(CodeGenError::internal(
                    "missing injectivity inference position",
                ));
            };
            let id = source_id;
            let source = self.input_clause(id)?;
            let target = source
                .literals
                .get(literal)
                .ok_or_else(|| CodeGenError::internal("missing function literal"))?;
            let (left, right) = (&target.left, &target.right);
            if crate::clause::Clause::differing_argument(target) != Some(argument) {
                return Err(CodeGenError::internal("invalid injectivity inference"));
            }
            let mut intermediate = source.literals.clone();
            intermediate[literal] = crate::literal::Literal {
                positive: false,
                left: left.args()[argument].clone(),
                right: right.args()[argument].clone(),
            };
            let TraceInputs {
                base: map,
                eliminations: mut inputs,
            } = self.reconstruct_literals(step, output, &intermediate, trace, None, choices)?;
            // The common arguments disappear from the reduced literal. They
            // still need a typed instance in the original premise. All slots
            // from the intermediate trace have already been grounded.
            let mut map = map;
            if choices.0.is_some() {
                map.keep_unmapped(source).map_err(CodeGenError::internal)?;
                choices.ground(std::slice::from_mut(&mut map))?;
            }
            if !source
                .literals
                .iter()
                .all(|l| map.grounds(&l.left) && map.grounds(&l.right))
            {
                return Err(CodeGenError::UnhandledValue(
                    "unbound shared function argument".into(),
                ));
            }
            inputs.push((id, map));
            return Ok(inputs);
        }
        if let Rule::EqualityResolution(info) = &step.rule {
            let Some(crate::proof_step::DirectDetail::Resolution { pivot }) = info.detail else {
                return Err(CodeGenError::internal("missing equality resolution pivot"));
            };
            if trace.get(pivot) != Some(&LiteralTrace::Impossible) {
                return Err(CodeGenError::internal(
                    "inconsistent equality resolution pivot",
                ));
            }
            let id = source_id;
            let TraceInputs {
                base: map,
                eliminations: mut inputs,
            } =
                self.reconstruct_trace(step, output, self.input_clause(id)?, trace, None, choices)?;
            inputs.push((id, map));
            return Ok(inputs);
        }
        if let Rule::EqualityFactoring(info) = &step.rule {
            use crate::literal::Literal;
            use crate::proof_step::DirectDetail;
            let Some(DirectDetail::Factoring {
                second,
                first_forwards,
                second_forwards,
            }) = info.detail
            else {
                return Err(CodeGenError::internal("missing factoring selection"));
            };
            let id = source_id;
            let base = self.input_clause(id)?;
            if second == 0 || second >= base.len() {
                return Err(CodeGenError::internal("invalid factoring source"));
            }
            let st = &base.literals[0];
            let uv = &base.literals[second];
            if !st.positive || !uv.positive {
                return Err(CodeGenError::internal("factoring requires equalities"));
            }
            let (s, t) = st.oriented_terms(first_forwards);
            let (u, v) = uv.oriented_terms(second_forwards);
            // Replay the rule in the original variable scope. The eliminated
            // s != u expresses the condition on the selected sides.
            let mut base_literals = vec![
                Literal {
                    positive: false,
                    left: s.clone(),
                    right: u.clone(),
                },
                Literal {
                    positive: false,
                    left: t.clone(),
                    right: v.clone(),
                },
                uv.clone(),
            ];
            base_literals.extend(
                base.literals
                    .iter()
                    .enumerate()
                    .skip(1)
                    .filter(|(i, _)| *i != second)
                    .map(|(_, l)| l.clone()),
            );
            let mut positions = vec![LiteralTrace::Impossible];
            positions.extend_from_slice(trace);
            let TraceInputs {
                base: map,
                eliminations: mut inputs,
            } =
                self.reconstruct_literals(step, output, &base_literals, &positions, None, choices)?;
            inputs.push((id, map));
            return Ok(inputs);
        }
        if let Rule::Specialization(info) = &step.rule {
            let pattern = source_id;
            if let (Some(saved), [LiteralTrace::Output { index: 0, flipped }], [actual]) = (
                &info.bindings,
                trace.as_slice(),
                step.clause.literals.as_slice(),
            ) {
                if output.is_empty()
                    && step.simplification_rules.is_empty()
                    && !actual.has_any_variable()
                {
                    let source = self.input_clause(pattern)?;
                    let [unit] = source.literals.as_slice() else {
                        return Err(CodeGenError::internal("expected one rewrite pattern"));
                    };
                    let mut checked = saved
                        .ground_literal(unit)
                        .ok_or_else(|| CodeGenError::internal("unbound specialization"))?;
                    if *flipped {
                        checked.flip();
                    }
                    if checked != *actual {
                        return Err(CodeGenError::internal(
                            "rewrite specialization changed the equality",
                        ));
                    }
                    return Ok(vec![(pattern, saved.as_ref().clone())]);
                }
            }
            let TraceInputs {
                base: map,
                eliminations: mut inputs,
            } = self.reconstruct_trace(
                step,
                output,
                self.input_clause(pattern)?,
                trace,
                None,
                choices,
            )?;
            inputs.push((pattern, map));
            return Ok(inputs);
        }
        if let Rule::Rewrite(info) = &step.rule {
            let target_id = source_id;
            let [target] = self.input_clause(target_id)?.literals.as_slice() else {
                return Err(CodeGenError::internal("rewrite target must be a unit"));
            };
            let source = target
                .get_term_at_path(
                    info.target_left,
                    &info.path,
                    self.normalizer.kernel_context().type_store(),
                )
                .ok_or_else(|| CodeGenError::internal("bad rewrite position"))?;
            let source = source.as_ref();
            if target.has_any_variable()
                || source.get_term_type() != info.replacement.get_term_type()
            {
                return Err(CodeGenError::internal(
                    "invalid rewrite target or replacement type",
                ));
            }
            let pattern_id = ProofStepId::Active(info.pattern_id);
            let pattern_clause = self.input_clause(pattern_id)?;
            let [pattern] = pattern_clause.literals.as_slice() else {
                return Err(CodeGenError::internal("rewrite pattern must be a unit"));
            };
            let (from, to) = pattern.oriented_terms(info.forwards);
            // The replacement may carry fresh slots. Check them in the pattern's
            // binding before renumbering, even if the literal will disappear.
            if info.replacement.has_any_variable() {
                let mut bindings = VariableMap::new();
                if !bindings.match_ground_instance(from, source)
                    || !bindings.match_replacement(to, &info.replacement)
                {
                    return Err(CodeGenError::internal("invalid rewrite variable scope"));
                }
                let mut outputs = std::collections::BTreeMap::new();
                bindings
                    .unresolved_types(&mut outputs)
                    .map_err(CodeGenError::internal)?;
            }
            // Replay from the unnormalized variable numbers, even for t != t.
            let (literal, _) =
                target.replace_at_path(info.target_left, &info.path, (*info.replacement).clone());

            let TraceInputs {
                base: substitution,
                eliminations: mut inputs,
            } = self.reconstruct_literals(step, output, &[literal], trace, None, choices)?;
            let destination = substitution
                .ground_term(&info.replacement)
                .ok_or_else(|| CodeGenError::internal("unbound rewrite replacement"))?;
            // Both sides must agree on every shared pattern variable.
            let mut map = VariableMap::new();
            if !pattern.positive
                || !map.match_ground_instance(from, source)
                || !map.match_ground_instance(to, &destination)
            {
                return Err(CodeGenError::internal(
                    "rewrite does not instantiate its pattern",
                ));
            }
            inputs.push((pattern_id, map));
            inputs.push((target_id, VariableMap::new()));
            return Ok(inputs);
        }
        let Rule::Resolution(rule) = &step.rule else {
            return Err(CodeGenError::internal(
                "unexpected trace on a non-resolution step",
            ));
        };
        let base_id = source_id;
        let base = self.input_clause(base_id)?;
        let TraceInputs {
            base: map,
            eliminations: mut inputs,
        } = self.reconstruct_trace(step, output, base, trace, Some(rule.short_id), choices)?;
        inputs.insert(0, (base_id, map));
        Ok(inputs)
    }

    // Follow the original clause even when several reductions preceded activation.
    fn reconstruct_trace(
        &self,
        step: &ProofStep,
        output: &VariableMap,
        base: &Clause,
        positions: &[LiteralTrace],
        pivot_id: Option<usize>,
        choices: &mut ProofChoices,
    ) -> Result<TraceInputs, CodeGenError> {
        self.reconstruct_literals(step, output, &base.literals, positions, pivot_id, choices)
    }

    fn reconstruct_literals(
        &self,
        step: &ProofStep,
        output: &VariableMap,
        base: &[crate::literal::Literal],
        positions: &[LiteralTrace],
        pivot_id: Option<usize>,
        choices: &mut ProofChoices,
    ) -> Result<TraceInputs, CodeGenError> {
        if base.len() != positions.len() {
            return Err(CodeGenError::internal("incomplete literal trace"));
        }
        // Trace positions and orientations refer to the original output.
        // Substitute before unification without sorting or normalizing it.
        let mut inputs = vec![];
        let mut u = Unifier::with_scopes(1);
        let scope = u.add_scope();
        let mut used = vec![false; step.clause.len()];
        let mut pivot = pivot_id.is_none();
        // Constrain the premise with the pivots before applying a grounded
        // output map. Preserve the relative order of all elimination scopes.
        let entries = base.iter().zip(positions).enumerate();
        let eliminated = |(_, (_, t)): &(usize, (&crate::literal::Literal, &LiteralTrace))| {
            matches!(t, LiteralTrace::Eliminated { .. })
        };
        let ordered = entries
            .clone()
            .filter(eliminated)
            .chain(entries.filter(|i| !eliminated(i)));
        for (position, (original, entry)) in ordered {
            let matched = match *entry {
                LiteralTrace::Eliminated { step: id, flipped } => {
                    if Some(id) != pivot_id && !step.simplification_rules.contains(&id) {
                        return Err(CodeGenError::internal("unrelated elimination premise"));
                    }
                    let is_pivot = Some(id) == pivot_id;
                    let premise = ProofStepId::Active(id);
                    let other_clause = self.input_clause(premise)?;
                    // A universal unit may close several positions under
                    // different substitutions. Only the binary pivot is unique.
                    if is_pivot && pivot && other_clause.len() != 1 {
                        return Err(CodeGenError::internal("repeated binary resolution pivot"));
                    }
                    pivot |= is_pivot;
                    let lit = match other_clause.literals.as_slice() {
                        [unit] => unit,
                        [a, b]
                            if is_pivot
                                && !flipped
                                && base.len() == 2
                                && !base.iter().any(|l| l.has_any_variable())
                                && other_clause.has_any_variable() =>
                        {
                            let shared = &base[1 - position];
                            let matches =
                                crate::saturation::active_set::ActiveSet::matches_boolean_pair;
                            if matches(a, b, original, shared) {
                                a
                            } else if matches(b, a, original, shared) {
                                b
                            } else {
                                return Err(CodeGenError::internal(
                                    "binary premises disagree on the shared instance",
                                ));
                            }
                        }
                        [a, b]
                            if is_pivot
                                && base.len() == 2
                                && !base.iter().any(|l| l.has_any_variable())
                                && !other_clause.has_any_variable() =>
                        {
                            // A ∨ B and ¬A ∨ B. The common B must survive in
                            // both original premises, even if later simplified.
                            let shared = &base[1 - position];
                            if a == shared {
                                b
                            } else if b == shared {
                                a
                            } else {
                                return Err(CodeGenError::internal(
                                    "binary resolution has no shared literal",
                                ));
                            }
                        }
                        _ => {
                            return Err(CodeGenError::UnhandledValue(
                                "unsupported non-unit elimination".into(),
                            ))
                        }
                    };
                    inputs.push(premise);
                    let other = u.add_scope();
                    lit.positive != original.positive
                        && u.unify_literals(scope, original, other, lit, flipped)
                }
                LiteralTrace::Output { index, flipped } => {
                    let lit = step
                        .clause
                        .literals
                        .get(index)
                        .ok_or_else(|| CodeGenError::internal("invalid trace output index"))?;
                    let lit = output
                        .ground_literal(lit)
                        .ok_or_else(|| CodeGenError::internal("unbound or mistyped conclusion"))?;
                    // The output is fully grounded. It introduces no
                    // variables and needs no extra input scope.
                    used[index] = true;
                    lit.positive == original.positive
                        && u.unify_literals(scope, original, scope, &lit, flipped)
                }
                LiteralTrace::Impossible => {
                    !original.positive && u.unify(scope, &original.left, scope, &original.right)
                }
            };
            if !matched {
                return Err(CodeGenError::internal(
                    "literal does not match its recorded orientation or sign",
                ));
            }
        }
        if !pivot || used.contains(&false) {
            return Err(CodeGenError::internal("trace omits a pivot or output"));
        }
        let mut result = Vec::with_capacity(inputs.len());
        let mut maps: Vec<_> = u.into_maps().skip(1).map(|(_, map)| map).collect();
        choices.ground(&mut maps)?;
        let mut maps = maps.into_iter();
        let base_map = maps
            .next()
            .ok_or_else(|| CodeGenError::internal("missing base scope"))?;
        if base
            .iter()
            .any(|lit| !base_map.grounds(&lit.left) || !base_map.grounds(&lit.right))
        {
            return Err(CodeGenError::UnhandledValue(
                "base clause remains generic".into(),
            ));
        }
        if inputs.len() != maps.len() {
            return Err(CodeGenError::internal("missing or extra elimination scope"));
        }
        for (id, map) in inputs.into_iter().zip(maps) {
            if !self
                .input_clause(id)?
                .literals
                .iter()
                .all(|l| map.grounds(&l.left) && map.grounds(&l.right))
            {
                return Err(CodeGenError::UnhandledValue(
                    "resolution input is not ground".into(),
                ));
            }
            result.push((id, map));
        }
        Ok(TraceInputs {
            base: base_map,
            eliminations: result,
        })
    }
}

/// A simplified assumption has two distinct ground occurrences. Its
/// original statement is evidence for the reduced output of the step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConcreteStepId {
    /// Original input to a simplified assumption, before any reduction.
    Assumption(ProofStepId),
    /// Conclusion of the recorded inference, including a final contradiction.
    Output(ProofStepId),
}

impl ConcreteStepId {
    /// Only a simplified assumption has a source distinct from its output.
    fn assumption(id: ProofStepId, step: &ProofStep) -> Option<Self> {
        let Rule::Assumption(info) = &step.rule else {
            return None;
        };
        step.initial_assumption()?;
        Some(if info.original.is_some() {
            Self::Assumption(id)
        } else {
            Self::Output(id)
        })
    }

    pub fn proof_step(self) -> ProofStepId {
        match self {
            Self::Assumption(id) | Self::Output(id) => id,
        }
    }
}

/// Only outputs can be used as premises. Original assumption inputs are
/// recovered from their owning simplification and are never requested here.
#[derive(Default)]
struct RequiredInstances(HashMap<ProofStepId, Vec<VariableMap>>);
impl RequiredInstances {
    fn take(&mut self, id: ProofStepId) -> Option<Vec<VariableMap>> {
        self.0.remove(&id)
    }

    /// Register the substitutions for one complete inference. Check all
    /// dependencies before changing the work list.
    fn require_inputs(
        &mut self,
        step: &ProofStep,
        inputs: &[(ProofStepId, VariableMap)],
    ) -> Result<(), CodeGenError> {
        let dependencies = step.dependencies();
        if inputs
            .iter()
            .any(|(source, _)| !dependencies.contains(source))
        {
            return Err(CodeGenError::internal("trace cites an unrelated premise"));
        }
        if dependencies.iter().any(|dep| {
            // This source was checked as a universal clause by
            // reconstruct_step_ref, never as a single instance.
            let universal = matches!(&step.rule, Rule::Extensionality(info)
                if step.trace.is_some() && *dep == ProofStepId::Active(info.id));
            !universal && !inputs.iter().any(|(p, _)| p == dep)
        }) {
            return Err(CodeGenError::internal("trace omits a dependency"));
        }
        for (p, binding) in inputs {
            self.require(*p, binding);
        }
        Ok(())
    }

    fn require(&mut self, id: ProofStepId, map: &VariableMap) {
        use std::collections::hash_map::Entry;
        match self.0.entry(id) {
            Entry::Vacant(slot) => {
                slot.insert(vec![map.clone()]);
            }
            Entry::Occupied(mut slot) => {
                if !slot.get().contains(map) {
                    slot.get_mut().push(map.clone());
                }
            }
        }
    }
}

/// Backward reconstruction knows the required substitutions before it
/// knows the positions of the corresponding premises in the final proof.
struct PendingStep {
    output: ProofStepId,
    substitution: VariableMap,
    clause: Clause,
    inputs: Vec<(ProofStepId, VariableMap)>,
    assumption: Option<Clause>,
}

/// One ground use of a proof step. Premises index earlier entries in the same result.
#[derive(Debug, PartialEq, Eq)]
pub struct GroundStep {
    pub id: ConcreteStepId,
    pub clause: Clause,
    pub premises: Vec<usize>,
}

impl GroundStep {
    // Grounding can turn a deduction into a disjunction of self-disequalities.
    // Its premises already close the branch. Keep original premise instances
    // intact, including any false alternatives needed for matching.
    fn closes_branch(&self) -> bool {
        self.clause.is_impossible()
            || (!self.premises.is_empty()
                && self
                    .clause
                    .literals
                    .iter()
                    .all(|literal| literal.is_impossible()))
    }
}

impl Proof<'_> {
    /// Follow only the substitutions required by the final contradiction.
    /// Keep this separate from the presentation graph, which can be condensed.
    pub fn reconstruct_instances(&self) -> Result<Vec<GroundStep>, CodeGenError> {
        self.reconstruct_with(&mut ProofChoices(None, None))
    }

    /// Work backwards from each requested conclusion substitution to
    /// the premise substitutions, then emit the instances in proof order.
    fn reconstruct_with(
        &self,
        choices: &mut ProofChoices,
    ) -> Result<Vec<GroundStep>, CodeGenError> {
        self.reconstruct_recording(choices, |_, _, _| {})
    }

    fn reconstruct_recording(
        &self,
        choices: &mut ProofChoices,
        mut record: impl FnMut(ConcreteStepId, &Clause, &VariableMap),
    ) -> Result<Vec<GroundStep>, CodeGenError> {
        if !matches!(self.all_steps.last(), Some((ProofStepId::Final, s)) if s.finishes_proof()) {
            return Err(CodeGenError::NoProof);
        }
        let mut needed = RequiredInstances::default();
        let mut pending = Vec::new();
        for &(id, step) in self.all_steps.iter().rev() {
            // The final step has no consumer. It starts the backward pass
            // directly, without a synthetic entry in the premise index.
            let root = if id == ProofStepId::Final {
                if !pending.is_empty() {
                    return Err(CodeGenError::internal("multiple final proof steps"));
                }
                Some(VariableMap::new())
            } else {
                None
            };
            let requested = if root.is_some() {
                Vec::new()
            } else if let Some(uses) = needed.take(id) {
                uses
            } else {
                continue;
            };
            let maps = root.into_iter().chain(requested);
            let original = match &step.rule {
                Rule::Assumption(info) => info.original.as_deref(),
                _ => None,
            };
            let first = pending.len();
            for map in maps {
                // Reject incomplete output evidence before reconstructing its dependencies.
                let clause = map.specialize_for_replay(&step.clause).ok_or_else(|| {
                    CodeGenError::UnhandledValue(format!(
                        "incomplete or mistyped ground substitution for {id:?} ({}: {})",
                        step.rule.name(),
                        step.clause
                    ))
                })?;
                let mut assumption = None;
                let inputs = if let Some((base, positions)) = original {
                    let TraceInputs {
                        base: base_map,
                        eliminations: inputs,
                    } = self.reconstruct_trace(step, &map, base, positions, None, choices)?;
                    if base.has_any_variable() {
                        assumption = Some(
                            base_map
                                .specialize_for_replay(base)
                                .ok_or_else(|| CodeGenError::internal("unbound assumption"))?,
                        );
                        record(
                            ConcreteStepId::Assumption(id),
                            assumption.as_ref().unwrap(),
                            &base_map,
                        );
                    }
                    inputs
                } else if let Rule::PassiveContradiction(count) = &step.rule {
                    if *count != 2 {
                        return Err(CodeGenError::internal(
                            "expected two opposing passive units",
                        ));
                    }
                    let left = self.input_clause(ProofStepId::Passive(0))?;
                    let right = self.input_clause(ProofStepId::Passive(1))?;
                    let ([a], [b]) = (left.literals.as_slice(), right.literals.as_slice()) else {
                        return Err(CodeGenError::internal("expected passive units"));
                    };
                    if a.negate() != *b {
                        return Err(CodeGenError::internal(
                            "passive units are not complementary",
                        ));
                    }
                    // The units are exact complements. Ground the shared variables
                    // once, then verify both literal instances using the same assignment.
                    let mut map = VariableMap::new();
                    if a.has_any_variable() {
                        if choices.0.is_none() {
                            return Err(CodeGenError::internal(
                                "passive units do not give a ground contradiction",
                            ));
                        }
                        map.keep_unmapped(left).map_err(CodeGenError::internal)?;
                        choices.ground(std::slice::from_mut(&mut map))?;
                        let grounded_left = map
                            .ground_literal(a)
                            .ok_or_else(|| CodeGenError::internal("unbound passive unit"))?;
                        let grounded_right = map
                            .ground_literal(b)
                            .ok_or_else(|| CodeGenError::internal("unbound passive unit"))?;
                        if grounded_left.negate() != grounded_right {
                            return Err(CodeGenError::internal(
                                "ground instances are not complementary",
                            ));
                        }
                    }
                    vec![
                        (ProofStepId::Passive(0), map.clone()),
                        (ProofStepId::Passive(1), map),
                    ]
                } else if let Rule::MultipleRewrite(_) = &step.rule {
                    let premises = step.rule.premises();
                    // A chain may lift equalities through function applications.
                    // Replay just its cited ground units, without search advice.
                    let mut graph = crate::kernel::term_graph::TermGraph::new();
                    // A rewrite can introduce a parameter absent from the
                    // original term. Give the same typed slot one value across
                    // the chain and validate the resulting equations again.
                    let mut maps = Vec::with_capacity(premises.len());
                    for id in &premises {
                        let mut map = VariableMap::new();
                        map.keep_unmapped(self.input_clause(*id)?)
                            .map_err(CodeGenError::internal)?;
                        maps.push(map);
                    }
                    choices.ground(&mut maps)?;
                    for (i, (id, map)) in premises.iter().zip(&maps).enumerate() {
                        let clause = map
                            .specialize_for_replay(self.input_clause(*id)?)
                            .ok_or_else(|| CodeGenError::internal("unbound rewrite parameter"))?;
                        let [unit] = clause.literals.as_slice() else {
                            return Err(CodeGenError::internal("rewrite chain requires units"));
                        };
                        if unit.positive != (i != 0) || clause.has_any_variable() {
                            return Err(CodeGenError::internal(
                                "expected one disequality followed by ground equalities",
                            ));
                        }
                        graph.insert_clause(&clause, crate::kernel::term_graph::StepId(i));
                    }
                    if !graph.has_contradiction_trace() {
                        return Err(CodeGenError::internal(
                            "rewrite chain does not close its disequality",
                        ));
                    }
                    premises.into_iter().zip(maps).collect()
                } else if step.trace.is_some() || matches!(step.rule, Rule::Extensionality(_)) {
                    self.reconstruct_step_ref(step, &map, choices)?
                } else {
                    if step.clause.has_any_variable() && !step.rule.is_assumption() {
                        return Err(CodeGenError::UnhandledValue(format!(
                            "generic deduction without a trace for {id:?} ({}: {})",
                            step.rule.name(),
                            step.clause
                        )));
                    }
                    // Already-ground deductions need no substitution. An unmet
                    // demand on a universal premise will fail at specialization.
                    step.dependencies()
                        .into_iter()
                        .map(|p| (p, VariableMap::new()))
                        .collect()
                };
                // Keep the application of a derived universal when its
                // inference is also indexed independently by the checker.
                // A resolution or rewrite alone does not grant that evidence.
                if step.clause.has_any_variable() && self.indexed_universal(step) {
                    record(ConcreteStepId::Output(id), &clause, &map);
                }
                needed.require_inputs(step, &inputs)?;
                pending.push(PendingStep {
                    output: id,
                    substitution: map,
                    clause,
                    inputs,
                    assumption,
                });
            }
            // Ordering is local to uses of one step. Reversing pending below
            // then puts smaller instances before nested uses of the same rule.
            pending[first..].sort_by(|a, b| a.clause.literals.cmp(&b.clause.literals));
        }
        if !needed.0.is_empty() {
            return Err(CodeGenError::internal(
                "missing or out-of-order proof premise",
            ));
        }

        PendingStep::in_proof_order(pending)
    }
}

impl PendingStep {
    /// Resolve premise references only after all substitutions have been recovered.
    fn in_proof_order(pending: Vec<Self>) -> Result<Vec<GroundStep>, CodeGenError> {
        let mut indices = HashMap::with_capacity(pending.len());
        let mut instances = Vec::with_capacity(pending.len());
        for PendingStep {
            output,
            substitution,
            clause,
            inputs,
            assumption,
        } in pending.into_iter().rev()
        {
            // Both the input and its simplified result become ground evidence.
            // Validate them before allocating indices or exposing any steps.
            if cfg!(any(test, feature = "validate"))
                && (clause.has_any_variable()
                    || assumption.as_ref().is_some_and(Clause::has_any_variable))
            {
                return Err(CodeGenError::internal(
                    "unbound variable in a reconstructed proof",
                ));
            }
            let mut premises = Vec::with_capacity(inputs.len() + usize::from(assumption.is_some()));
            for (source, map) in inputs {
                let input = (source, map);
                let index = *indices
                    .get(&input)
                    .ok_or_else(|| CodeGenError::internal("missing input instance"))?;
                // A repeated simplifier needs just one incoming edge. Preserve
                // first-use order even when its occurrences are not adjacent.
                if !premises.contains(&index) {
                    premises.push(index);
                }
            }
            if let Some(original) = assumption {
                premises.push(instances.len());
                instances.push(GroundStep {
                    id: ConcreteStepId::Assumption(output),
                    clause: original,
                    premises: vec![],
                });
            }
            if indices
                .insert((output, substitution), instances.len())
                .is_some()
            {
                return Err(CodeGenError::internal("duplicate ground proof instance"));
            }
            instances.push(GroundStep {
                id: ConcreteStepId::Output(output),
                clause,
                premises,
            });
        }
        Ok(instances)
    }
}

// Process the ground graph in dependency order. After forward propagation,
// a false conclusion with one unresolved input forces that input to be false.
// New negative facts can only travel backwards, so two passes suffice.
fn classify(steps: &[GroundStep], is_goal: &[bool]) -> (Vec<(usize, bool)>, Vec<usize>) {
    let mut known = vec![None; steps.len()];
    let mut direct = Vec::new();
    for (i, step) in steps.iter().enumerate() {
        if step.closes_branch() {
            known[i] = Some(false);
        } else if !is_goal[i] && step.premises.iter().all(|&p| known[p] == Some(true)) {
            known[i] = Some(true);
            direct.push((i, true));
        }
    }
    for (i, step) in steps.iter().enumerate().rev() {
        if is_goal[i] || known[i] != Some(false) {
            continue;
        }
        let mut missing = step
            .premises
            .iter()
            .copied()
            .filter(|&p| known[p] != Some(true));
        if let Some(p) = missing.next() {
            // The negation of an existential goal is universal. Refuting
            // its instance at a specific witness gives a useful positive
            // statement, distinct from restating the existential itself.
            let witness_instance =
                is_goal[p] && steps[p].clause.has_synthetic() && steps[p].clause.len() == 1;
            if missing.next().is_none() && known[p].is_none() && (!is_goal[p] || witness_instance) {
                known[p] = Some(false);
                direct.push((p, false));
            }
        }
    }
    let indirect = (0..steps.len())
        .filter(|&i| known[i].is_none() && !is_goal[i])
        .collect();
    (direct, indirect)
}

impl Proof<'_> {
    fn goal_aliases(&self) -> HashSet<ProofStepId> {
        // Omit the bare name of a nullary goal. For a predicate used in
        // induction, replay each needed instance of its defining equation
        // before any deduction that depends on that instance.
        let goal_sources: Vec<_> = self
            .all_steps
            .iter()
            .filter_map(|(_, step)| match &step.rule {
                Rule::Assumption(info) if step.rule.is_negated_goal() => {
                    Some((info.source.module, info.source.range))
                }
                _ => None,
            })
            .collect();
        self.all_steps
            .iter()
            .filter_map(|(id, step)| match &step.rule {
                Rule::Assumption(info)
                    if matches!(&info.source.source_type, SourceType::ConstantDefinition(value, _) if !value.get_type().is_functional())
                        && goal_sources.contains(&(info.source.module, info.source.range))
                        // The same source also supplies the auxiliary equations
                        // for anonymous functions. Replay their specializations.
                        && info.defined_atom.is_none_or(|atom| {
                            step.initial_assumption().unwrap_or(&step.clause)
                                .iter_atoms().any(|a| a == &atom)
                        }) =>
                {
                    Some(*id)
                }
                _ => None,
            })
            .collect()
    }

    /// Reconstruct using this derivation's symbols and the selected goal's
    /// lexical names. Only return lines accepted by independent replay.
    pub(crate) fn checked_refutation(
        &self,
        project: &crate::project::Project,
        node: &crate::block::NodeCursor<'_>,
        goal: crate::goal::Goal,
        cache: Option<&mut crate::checker::ReplayCache<'_>>,
    ) -> Result<crate::certificate::Certificate, crate::checker::CheckError> {
        use crate::checker::{CheckError, Checker};
        let lines = self
            .make_refutation(&node.bindings_for_codegen())
            .map_err(|e| CheckError::Unsupported(format!("could not generate proof: {e}")))?;
        Checker::finish_certificate(project, node, goal, lines, cache)
    }

    /// Render a single sequence under the negated goal, preserving inference order.
    /// The checker supplies the initial ground assumptions and detects the conflict.
    pub fn make_refutation(&self, bindings: &BindingMap) -> Result<Vec<String>, CodeGenError> {
        let mut choices = ProofChoices(
            Some(std::borrow::Cow::Borrowed(self.normalizer)),
            Some(bindings),
        );
        let mut applications = HashMap::new();
        let steps = self.reconstruct_recording(&mut choices, |id, clause, map| {
            applications
                .entry(id)
                .or_insert_with(HashMap::new)
                .insert(clause.clone(), map.clone());
        })?;
        let rendering = choices
            .0
            .as_deref()
            .ok_or_else(|| CodeGenError::internal("missing rendering scope"))?;
        let aliases = self.goal_aliases();
        // Congruence checks the rewritten disequality, but the checker only
        // derives the differing arguments when that literal is inserted.
        // Keep rewrites feeding injectivity explicit in the refutation.
        let injectivity_inputs: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(_, step)| match &step.rule {
                Rule::Injectivity(info) => Some(ProofStepId::Active(info.id)),
                _ => None,
            })
            .collect();
        let mut renderer = ProofRenderer::new(bindings, rendering);
        let mut lines = Vec::new();
        // Ground Boolean splits are replayed by the checker when their source
        // is inserted. Only an explicitly rendered, unmodified source counts.
        let mut emitted = vec![false; steps.len()];
        for (index, instance) in steps.iter().enumerate() {
            let id = instance.id.proof_step();
            if aliases.contains(&id) || instance.closes_branch() {
                continue;
            }
            let step = self
                .proof_step(id)
                .ok_or_else(|| CodeGenError::internal("missing refutation step"))?;
            match step.rule {
                Rule::Rewrite(_) if !injectivity_inputs.contains(&id) => continue,
                Rule::Injectivity(_) | Rule::Extensionality(_) => continue,
                _ => {}
            }
            let implicit = ConcreteStepId::assumption(id, step) == Some(instance.id)
                && step
                    .initial_assumption()
                    .is_some_and(|source| !source.has_any_variable());
            if implicit {
                renderer.witnesses(instance, &mut lines)?;
                continue;
            }
            if let Rule::BooleanReduction(info) = &step.rule {
                if let [parent] = instance.premises.as_slice() {
                    let source = &steps[*parent];
                    if emitted[*parent]
                        && source.id == ConcreteStepId::Output(ProofStepId::Active(info.id))
                        && !step.clause.has_any_variable()
                        && step.simplification_rules.is_empty()
                        && source.clause == *self.input_clause(ProofStepId::Active(info.id))?
                        && !source.clause.has_any_variable()
                    {
                        renderer.witnesses(instance, &mut lines)?;
                        continue;
                    }
                }
            }
            if let Some(map) = applications
                .get(&instance.id)
                .and_then(|claims| claims.get(&instance.clause))
            {
                if renderer.append_instance(
                    crate::kernel::certificate_step::Application::new(
                        self.generic_clause(instance.id)?,
                        map,
                    )
                    .map_err(CodeGenError::internal)?,
                    &instance,
                    &mut lines,
                )? {
                    continue;
                }
            }
            let before = lines.len();
            renderer.append_step(instance, true, &mut lines)?;
            emitted[index] = lines.len() > before;
        }
        Ok(lines)
    }

    /// Generate candidate lines from the instantiated clauses. The verifier
    /// remains responsible for checking the generated statements.
    pub fn make_concrete(&self, bindings: &BindingMap) -> Result<ConcreteProof, CodeGenError> {
        let mut choices = ProofChoices(
            Some(std::borrow::Cow::Borrowed(self.normalizer)),
            Some(bindings),
        );
        let steps = self.reconstruct_with(&mut choices)?;
        let rendering = choices
            .0
            .as_deref()
            .ok_or_else(|| CodeGenError::internal("missing rendering scope"))?;
        let goals: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(id, step)| step.rule.is_negated_goal().then_some(*id))
            .collect();
        let aliases = self.goal_aliases();
        let targets: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(_, step)| {
                if !step.rule.is_negated_goal() {
                    return None;
                }
                let original = step.initial_assumption()?;
                let [unit] = original.literals.as_slice() else {
                    return None;
                };
                (!unit.has_any_variable()).then(|| unit.negate())
            })
            .collect();
        let is_goal: Vec<_> = steps
            .iter()
            .map(|s| goals.contains(&s.id.proof_step()) || aliases.contains(&s.id.proof_step()))
            .collect();
        let (direct, indirect) = classify(&steps, &is_goal);
        // Existing ground assumptions are already available to the checker.
        // Still include specializations of universally quantified assumptions.
        let implicit: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(_, s)| {
                let clause = s.initial_assumption()?;
                (!s.rule.is_negated_goal() && !clause.has_any_variable()).then_some(clause)
            })
            .collect();
        // A reduced rule can itself discharge the negated goal. Show its
        // instantiation and the reduction premises without restating the goal.
        let discharge = self.proof_step(ProofStepId::Final).and_then(|step| {
            if !step.rule.is_negated_goal() {
                return None;
            }
            let [only] = step.simplification_rules.as_slice() else {
                return None;
            };
            let premise = ProofStepId::Active(*only);
            match &self.proof_step(premise)?.rule {
                Rule::Assumption(info) if info.original.is_some() => Some(premise),
                _ => None,
            }
        });
        let redundant = |i: usize, positive: bool| {
            let step = &steps[i];
            // A refutation can use one negated unit per disjunct. Omit
            // the reconstructed conclusion only when all alternatives
            // match. A subset would be a stronger, useful intermediate.
            if positive
                && !step.premises.is_empty()
                && targets.len() > 1
                && step.clause.len() == targets.len()
                && step.clause.literals.iter().all(|l| targets.contains(l))
            {
                return true;
            }
            if let [unit] = step.clause.literals.as_slice() {
                // Preserve explicit instances of a universal axiom even if
                // one happens to be the requested conclusion.
                if !step.premises.is_empty()
                    && (if positive {
                        targets.contains(unit)
                    } else {
                        targets.contains(&unit.negate())
                    })
                {
                    return true;
                }
            }
            if positive {
                implicit.contains(&step.clause)
                    || (Some(step.id.proof_step()) == discharge && !step.premises.is_empty())
            } else if let [unit] = step.clause.literals.as_slice() {
                implicit.contains(&Clause::new(vec![unit.negate()]))
            } else {
                false
            }
        };
        let mut renderer = ProofRenderer::new(bindings, rendering);
        let mut render =
            |i: usize, positive: bool, lines: &mut Vec<String>| -> Result<(), CodeGenError> {
                if aliases.contains(&steps[i].id.proof_step()) || redundant(i, positive) {
                    return Ok(());
                }
                renderer.append_step(&steps[i], positive, lines)?;
                Ok(())
            };
        let mut proof = ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        for (i, positive) in direct {
            render(i, positive, &mut proof.direct)?;
        }
        // Instantiate universal counterexamples before the branch
        // deductions that depend on them. A reduced assumption contributes
        // its original instance, never an unsupported extra premise.
        let generic_goals: HashSet<ConcreteStepId> = self
            .all_steps
            .iter()
            .filter_map(|(id, step)| {
                if !step.rule.is_negated_goal() || !step.initial_assumption()?.has_any_variable() {
                    return None;
                }
                ConcreteStepId::assumption(*id, step)
            })
            .collect();
        for (i, step) in steps.iter().enumerate() {
            if generic_goals.contains(&step.id) {
                render(i, true, &mut proof.indirect)?;
            }
        }
        for i in indirect {
            render(i, true, &mut proof.indirect)?;
        }
        Ok(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code_generator::EmittedClaims;
    #[test]
    fn declarations_precede_claims_and_duplicates_do_not_cross_branches() {
        let mut emitted = EmittedClaims::default();
        let mut direct = vec!["declare".to_owned()];
        for code in ["first", "second", "first"] {
            emitted.append(&mut direct, code.into());
        }
        let mut indirect = vec!["witness".to_owned()];
        for code in ["second", "third"] {
            emitted.append(&mut indirect, code.into());
        }
        assert_eq!(direct, ["declare", "first", "second"]);
        assert_eq!(indirect, ["witness", "third"]);
    }

    #[test]
    fn a_reduced_output_without_a_source_is_never_implicit() {
        let id = ProofStepId::Active(1);
        let mut step = ProofStep::mock("g0");
        assert_eq!(
            ConcreteStepId::assumption(id, &step),
            Some(ConcreteStepId::Output(id))
        );
        step.simplification_rules.push(0);
        assert_eq!(ConcreteStepId::assumption(id, &step), None);
    }

    #[test]
    fn missing_trace_inputs_leave_the_work_list_unchanged() {
        let pair = [ProofStep::mock("g0"), ProofStep::mock("not g0")];
        let last = ProofStep::passive_contradiction(&pair);
        let mut needed = RequiredInstances::default();
        let first = (ProofStepId::Passive(0), VariableMap::new());
        assert!(needed.require_inputs(&last, &[first]).is_err());
        assert!(needed.take(ProofStepId::Passive(0)).is_none());
    }

    #[test]
    fn extra_premises_cannot_enter_a_simplified_proof() {
        let mut step = ProofStep::mock("g0");
        step.simplification_rules.push(1);
        let mut needed = RequiredInstances::default();
        let inputs = [
            (ProofStepId::Active(1), VariableMap::new()),
            (ProofStepId::Active(2), VariableMap::new()),
        ];
        assert!(needed.require_inputs(&step, &inputs).is_err());
        assert!(needed.0.is_empty());
        needed.require_inputs(&step, &inputs[..1]).unwrap();
        assert_eq!(needed.0.len(), 1);
    }

    #[test]
    fn requested_instances_deduplicate_per_output_in_first_use_order() {
        let id = ProofStepId::Active(3);
        let other = ProofStepId::Active(4);
        let mut uses = RequiredInstances::default();
        let a = VariableMap::from(vec![Some(crate::term::Term::parse("g1"))]);
        let b = VariableMap::from(vec![Some(crate::term::Term::parse("g2"))]);
        for binding in [&b, &a, &b] {
            uses.require(id, binding);
        }
        uses.require(other, &a);
        assert_eq!(uses.take(id), Some(vec![b, a.clone()]));
        assert!(uses.take(id).is_none());
        assert_eq!(uses.take(other), Some(vec![a]));
    }

    #[test]
    fn simplification_specializes_live_slots_in_the_replacement_scope() {
        use crate::term::Term;
        let source = Clause::parse("c0(x0) or not c1(x0,x1)");
        let mut map = VariableMap::new();
        map.set(0, Term::parse("c2"));
        map.set(1, Term::parse("c3(x0)"));
        assert!(map.specialize_for_replay(&source).is_none());
        let argument = Term::parse("c4");
        map.compose_outputs(|id| (id == 0).then_some(&argument));
        assert_eq!(
            map.specialize_clause(&source).unwrap(),
            Clause::parse("c0(c2) or not c1(c2,c3(c4))")
        );
    }
    #[test]
    fn a_closing_simplification_retains_the_original_and_each_distinct_support() {
        let source = |i| PendingStep {
            output: ProofStepId::Active(i),
            substitution: VariableMap::new(),
            clause: Clause::parse(if i == 0 { "g0" } else { "g1" }),
            inputs: vec![],
            assumption: None,
        };
        let original = Clause::parse("not g0 or not g1");
        let close = PendingStep {
            output: ProofStepId::Final,
            substitution: VariableMap::new(),
            clause: Clause::impossible(),
            inputs: [0, 1, 0]
                .into_iter()
                .map(|i| (ProofStepId::Active(i), VariableMap::new()))
                .collect(),
            assumption: Some(original.clone()),
        };
        let steps = PendingStep::in_proof_order(vec![close, source(1), source(0)]).unwrap();
        assert_eq!(steps.len(), 4);
        assert_eq!(steps[2].clause, original);
        assert_eq!(steps[3].premises, [0, 1, 2]);
        assert!(steps[3].closes_branch());
    }
    #[test]
    fn both_sides_of_a_simplification_must_be_ground() {
        for (output, original) in [("g0(x0)", "g1"), ("g1", "g0(x0)")] {
            let step = PendingStep {
                output: ProofStepId::Active(0),
                substitution: VariableMap::new(),
                clause: Clause::parse(output),
                inputs: vec![],
                assumption: Some(Clause::parse(original)),
            };
            assert!(PendingStep::in_proof_order(vec![step]).is_err());
        }
    }
    #[test]
    fn proof_order_rejects_duplicate_and_missing_instance_keys() {
        let id = ProofStepId::Active(0);
        let step = || PendingStep {
            output: id,
            substitution: VariableMap::new(),
            clause: Clause::parse("g0"),
            inputs: vec![],
            assumption: None,
        };
        assert!(PendingStep::in_proof_order(vec![step(), step()]).is_err());
        let mut missing = step();
        missing
            .inputs
            .push((ProofStepId::Active(1), VariableMap::new()));
        assert!(PendingStep::in_proof_order(vec![missing]).is_err());
    }

    #[test]
    fn split_conjunctions_without_splitting_alternatives() {
        let a = AcornValue::Bool(true);
        let b = AcornValue::Bool(false);
        let choice = AcornValue::or(a.clone(), b.clone());
        let value = AcornValue::and(AcornValue::and(a.clone(), b.clone()), choice.clone());
        let mut out = vec![];
        value.into_conjuncts(&mut out);
        assert_eq!(out, vec![a, b, choice]);
    }

    #[test]
    fn stop_rendering_at_the_first_failed_conjunct() {
        let mut seen = Vec::new();
        let claim = AcornValue::and(AcornValue::Bool(false), AcornValue::Bool(true));
        let result = claim.try_for_each_conjunct(|value| {
            seen.push(value);
            Err("stop")
        });
        assert_eq!(result, Err("stop"));
        assert_eq!(seen, vec![AcornValue::Bool(false)]);
    }

    #[test]
    fn rendering_errors_reach_the_caller_before_emitting_lines() {
        let mut env = crate::environment::Environment::new_test();
        env.add("let b: Bool = axiom");
        let n = KernelContext::new();
        let c = Clause {
            literals: vec![crate::literal::Literal::new(
                true,
                crate::term::Term::atom(
                    crate::term::BOOL,
                    crate::atom::Atom::Symbol(crate::atom::Symbol::Synthetic(3)),
                ),
                crate::term::Term::new_true(),
            )],
        };
        let mut lines = vec![];
        let step = GroundStep {
            id: ConcreteStepId::Output(ProofStepId::Active(1)),
            clause: c,
            premises: vec![],
        };
        let result = ProofRenderer::new(&env.bindings, &n).append_step(&step, true, &mut lines);
        assert!(lines.is_empty());
        assert!(matches!(result, Err(CodeGenError::Synthetic(_))));
    }

    #[test]
    fn separate_proof_instances_use_their_own_registered_examples() {
        use crate::{
            acorn_type::AcornType,
            atom::Atom,
            term::{Term, BOOL},
        };
        let mut heads = Vec::new();
        for local in [true, false] {
            let (n, examples) = KernelContext::test_constants(&[AcornType::Bool], local);
            let mut choices = ProofChoices(Some(std::borrow::Cow::Borrowed(&n)), None);
            let mut a = VariableMap::new();
            a.set(0, Term::atom(BOOL, Atom::Variable(0)));
            choices.ground(std::slice::from_mut(&mut a)).unwrap();
            assert_eq!(a.get_mapping(0), Some(&examples[0]));
            assert!(!a.output_has_any_variable());
            heads.push(examples[0].head());
        }
        assert_ne!(heads[0], heads[1]);
    }
    #[test]
    fn conflicting_output_slots_fail_before_a_witness_is_allocated() {
        use crate::{
            atom::Atom,
            term::{Term, BOOL, EMPTY},
        };
        let n = KernelContext::new();
        let mut choices = ProofChoices(Some(std::borrow::Cow::Borrowed(&n)), None);
        let mut maps = [VariableMap::new(), VariableMap::new()];
        maps[0].set(0, Term::atom(BOOL, Atom::Variable(4)));
        maps[1].set(0, Term::atom(EMPTY, Atom::Variable(4)));
        let before = maps.clone();
        assert!(choices.ground(&mut maps).is_err());
        assert_eq!(maps, before);
        assert!(matches!(choices.0, Some(std::borrow::Cow::Borrowed(_))));
    }
    #[test]
    fn unconstrained_slots_share_one_checked_inhabitant_per_type() {
        use crate::{
            atom::Atom,
            term::{Term, BOOL},
        };
        let (n, examples) =
            KernelContext::test_constants(&[crate::acorn_type::AcornType::Bool], false);
        let mut choices = ProofChoices(Some(std::borrow::Cow::Borrowed(&n)), None);
        let mut maps = [VariableMap::new()];
        maps[0].set(0, Term::atom(BOOL, Atom::Variable(3)));
        maps[0].set(1, Term::atom(BOOL, Atom::Variable(4)));
        choices.ground(&mut maps).unwrap();
        assert_eq!(maps[0].get_mapping(0), maps[0].get_mapping(1));
        assert_eq!(maps[0].get_mapping(0), Some(&examples[0]));
        assert!(choices.0.as_ref().unwrap().get_synthetic_type(0).is_none());
        assert!(n.get_synthetic_type(0).is_none());
    }
    #[test]
    fn inference_choices_share_an_output_slot_across_premises() {
        use crate::{
            atom::Atom,
            term::{Term, BOOL},
        };
        let (n, examples) =
            KernelContext::test_constants(&[crate::acorn_type::AcornType::Bool], false);
        let mut choices = ProofChoices(Some(std::borrow::Cow::Borrowed(&n)), None);
        let mut a = VariableMap::new();
        a.set(1, Term::atom(BOOL, Atom::Variable(2)));
        let mut b = VariableMap::new();
        b.set(4, Term::atom(BOOL, Atom::Variable(2)));
        let mut maps = [a, b];
        choices.ground(&mut maps).unwrap();
        assert_eq!(maps[0].get_mapping(1), maps[1].get_mapping(4));
        assert_eq!(
            maps[0].get_mapping(1).unwrap().get_head(),
            examples[0].get_head()
        );
        assert!(n.get_synthetic_type(0).is_none());
    }

    #[test]
    fn only_derived_all_false_instances_close_the_branch() {
        let mut step = GroundStep {
            id: ConcreteStepId::Output(ProofStepId::Active(1)),
            clause: Clause {
                literals: vec![crate::literal::Literal::parse("c0 != c0")],
            },
            premises: vec![],
        };
        assert!(!step.closes_branch());
        step.premises.push(0);
        assert!(step.closes_branch());
        step.clause
            .literals
            .push(crate::literal::Literal::parse("c1 != c1"));
        assert!(step.closes_branch());
        step.clause
            .literals
            .push(crate::literal::Literal::parse("c2"));
        assert!(!step.closes_branch());
    }

    #[test]
    fn only_invert_a_deduction_with_one_unresolved_premise() {
        let mut steps: Vec<_> = [vec![], vec![], vec![0, 1], vec![0, 2], vec![0, 3]]
            .into_iter()
            .enumerate()
            .map(|(i, premises)| GroundStep {
                id: ConcreteStepId::Output(ProofStepId::Active(i)),
                clause: Clause::parse("c0"),
                premises,
            })
            .collect();
        steps[4].id = ConcreteStepId::Output(ProofStepId::Final);
        steps[4].clause = Clause::impossible();
        let goals = [false, true, false, false, false];
        assert_eq!(
            classify(&steps, &goals),
            (vec![(0, true), (3, false), (2, false)], vec![])
        );
        steps[4].premises.push(2);
        assert_eq!(classify(&steps, &goals), (vec![(0, true)], vec![2, 3]));
    }

    #[test]
    fn recover_a_variable_shared_by_two_factored_equalities() {
        let mut set = crate::active_set::ActiveSet::new();
        let original = ProofStep::mock("c3(x0) = c1 or c3(c2) = c0");
        let (id, steps) = set.activate(original.clone());
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::EqualityFactoring(_)))
            .unwrap();
        // Replaying the inference cannot depend on a printable proof.
        proof.nodes.clear();
        assert!(proof.has_active_id(id));
        let source = ProofStepId::Active(id);
        assert_eq!(
            ConcreteStepId::assumption(source, &original),
            Some(ConcreteStepId::Output(source))
        );
        assert!(ConcreteStepId::assumption(source, step).is_none());
        assert!(proof
            .generic_clause(ConcreteStepId::Assumption(ProofStepId::Active(id)))
            .is_err());
        let inputs = proof.reconstruct_step(step, VariableMap::new()).unwrap();
        assert_eq!(inputs.len(), 1);
        assert_eq!(
            inputs[0].1.specialize_clause(&original.clause),
            Some(Clause::parse("c3(c2) = c1 or c3(c2) = c0"))
        );
        let mut wrong = step.clone();
        wrong.trace.as_mut().unwrap().swap(0, 1);
        assert!(proof.reconstruct_step(&wrong, VariableMap::new()).is_err());
    }

    #[test]
    fn substitution_keeps_source_positions_even_when_the_larger_term_changes() {
        let mut map = VariableMap::new();
        let literal = crate::literal::Literal::parse("c3(x0) = c2(x1)");
        assert!(map.ground_literal(&literal).is_none());
        map.set(0, crate::term::Term::parse("c1"));
        map.set(1, crate::term::Term::parse("c4(c5)"));
        let output = map.ground_literal(&literal).unwrap();
        assert_eq!(output.left, crate::term::Term::parse("c3(c1)"));
        assert_eq!(output.right, crate::term::Term::parse("c2(c4(c5))"));
    }

    #[test]
    fn equality_resolution_must_explain_the_pivot_and_the_output() {
        let mut set = crate::active_set::ActiveSet::new();
        let original = ProofStep::mock("c1(x0) != c1(x1) or c2(x0, x1)");
        let (id, steps) = set.activate(original.clone());
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::EqualityResolution(_)))
            .unwrap();
        assert!(proof.indexed_universal(step));
        // An identical clause obtained by resolution is not an input.
        let derived = ProofStep::resolution(2, &original, 3, &original, original.clause.clone());
        let mut other = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        other.add_step(ProofStepId::Active(2), &original);
        other.add_step(ProofStepId::Active(3), &original);
        other.add_step(ProofStepId::Active(id), &derived);
        assert!(!other.indexed_universal(step));
        let mut map = VariableMap::new();
        map.set(0, crate::term::Term::parse("c3"));
        let mut generic = map.clone();
        generic.set(5, crate::term::Term::parse("c3(x0)"));
        assert!(proof.reconstruct_step(step, generic).is_err());
        let inputs = proof.reconstruct_step(step, map.clone()).unwrap();
        assert_eq!(inputs.len(), 1);
        assert_eq!(
            inputs[0].1.specialize_clause(&original.clause),
            Some(Clause::parse("c2(c3, c3)"))
        );
        let mut wrong = step.clone();
        wrong.clause = Clause::parse("c2(c3, c4)");
        assert!(proof.reconstruct_step(&wrong, map.clone()).is_err());
        let mut wrong = step.clone();
        wrong.trace.as_mut().unwrap().swap(0, 1);
        assert!(proof.reconstruct_step(&wrong, map).is_err());
    }

    #[test]
    fn replay_extensionality_requires_the_original_equation() {
        let mut set = crate::active_set::ActiveSet::new();
        let original = ProofStep::mock("c2(x0) = c1(x0)");
        let (id, steps) = set.activate(original.clone());
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::Extensionality(_)))
            .unwrap();
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        proof.reconstruct_step(step, VariableMap::new()).unwrap();
        let mut forged = step.clone();
        forged.clause = Clause::parse("c3 = c1");
        assert!(proof.reconstruct_step(&forged, VariableMap::new()).is_err());
        let other = ProofStep::mock("c2(c0) = c1(c0)");
        let mut wrong = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        wrong.add_step(ProofStepId::Active(id), &other);
        assert!(wrong.reconstruct_step(step, VariableMap::new()).is_err());
    }

    #[test]
    fn boolean_replay_requires_the_original_pivot_and_sign() {
        use crate::atom::Atom;
        use crate::literal::Literal;
        use crate::proof_step::DirectDetail;
        use crate::term::{Term, BOOL};
        let mut original = ProofStep::mock("c0 = c1");
        original.clause = Clause::new(vec![Literal::equals(
            Term::atom(BOOL, Atom::Symbol(crate::atom::Symbol::GlobalConstant(0))),
            Term::atom(BOOL, Atom::Symbol(crate::atom::Symbol::GlobalConstant(1))),
        )]);
        let reductions = |step| {
            crate::active_set::ActiveSet::new()
                .activate(step)
                .1
                .into_iter()
                .filter(|s| matches!(s.rule, Rule::BooleanReduction(_)))
                .count()
        };
        assert_eq!(reductions(original.clone()), 0);
        let mut guarded = original.clone();
        guarded.clause.literals.push(Literal::negative(Term::atom(
            BOOL,
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(2)),
        )));
        assert_eq!(reductions(guarded), 2);
        let mut unequal = original.clone();
        unequal.clause.literals[0].positive = false;
        assert_eq!(reductions(unequal), 2);
        original.truthiness = crate::proof_step::Truthiness::Hypothetical;
        let mut set = crate::active_set::ActiveSet::new();
        let (id, steps) = set.activate(original.clone());
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        let mut seen = 0;
        for step in steps
            .iter()
            .filter(|step| matches!(step.rule, Rule::BooleanReduction(_)))
        {
            seen += 1;
            assert_eq!(step.proof_size, original.proof_size);
            let inputs = proof.reconstruct_step(step, VariableMap::new()).unwrap();
            assert_eq!(inputs.len(), 1);
            assert_eq!(inputs[0].0, ProofStepId::Active(id));
            for invalid_index in [false, true] {
                let mut bad = step.clone();
                let Rule::BooleanReduction(info) = &mut bad.rule else {
                    unreachable!()
                };
                let Some(DirectDetail::Boolean {
                    literal,
                    left_positive,
                }) = &mut info.detail
                else {
                    unreachable!()
                };
                if invalid_index {
                    *literal += 1;
                } else {
                    *left_positive = !*left_positive;
                }
                assert!(proof.reconstruct_step(&bad, VariableMap::new()).is_err());
            }
        }
        assert_eq!(seen, 2);
    }

    #[test]
    fn replay_repeated_disagreement() {
        let mut set = crate::active_set::ActiveSet::new();
        let original = ProofStep::mock("c3(x0, x0) != c3(c2, c2)");
        let (id, steps) = set.activate(original.clone());
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::Injectivity(_)))
            .unwrap();
        let mut map = VariableMap::new();
        map.set(0, crate::term::Term::parse("c5"));
        let inputs = proof.reconstruct_step(step, map).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&original.clause),
            Some(Clause::parse("c3(c5, c5) != c3(c2, c2)"))
        );
    }

    #[test]
    fn replay_injectivity_after_substitution() {
        let mut set = crate::active_set::ActiveSet::new();
        let original = ProofStep::mock("c3(c1, x0) != c3(c1, c2) or c4(x0)");
        let (id, steps) = set.activate(original.clone());
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Active(id), &original);
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::Injectivity(_)))
            .unwrap();
        let mut map = VariableMap::new();
        map.set(0, crate::term::Term::parse("c5"));
        let inputs = proof.reconstruct_step(step, map.clone()).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&original.clause),
            Some(Clause::parse("c3(c1, c5) != c3(c1, c2) or c4(c5)"))
        );
        let mut wrong = step.clone();
        if let Rule::Injectivity(info) = &mut wrong.rule {
            info.detail = Some(crate::proof_step::DirectDetail::Function {
                literal: 0,
                argument: 0,
            });
        }
        assert!(proof.reconstruct_step(&wrong, map).is_err());
    }

    #[test]
    fn ground_shared_rewrite_parameters_before_checking_the_chain() {
        // Use a scoped Boolean distinct from every global in the rewrite.
        let (n, _) = KernelContext::test_constants(&[crate::acorn_type::AcornType::Bool], true);
        for (name, valid) in [("c3(x0) = c2", true), ("c4(x0) = c2", false)] {
            let target = ProofStep::mock("c1 != c2");
            let mut left = ProofStep::mock("c3(x0) = c1");
            let mut right = ProofStep::mock(name);
            for step in [&mut left, &mut right] {
                let left = &mut step.clause.literals[0].left;
                *left = left.replace_argument_at_path(
                    &[0],
                    crate::term::Term::atom(crate::term::BOOL, crate::atom::Atom::Variable(0)),
                );
            }
            let last = ProofStep::multiple_rewrite(0, vec![1, 2], vec![], target.truthiness, 0);
            let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
            proof.add_step(ProofStepId::Active(0), &target);
            proof.add_step(ProofStepId::Active(1), &left);
            proof.add_step(ProofStepId::Active(2), &right);
            proof.add_step(ProofStepId::Final, &last);
            assert!(proof.reconstruct_instances().is_err());
            let missing = KernelContext::new();
            let mut empty = ProofChoices(Some(std::borrow::Cow::Borrowed(&missing)), None);
            assert!(proof.reconstruct_with(&mut empty).is_err());
            let mut choices = ProofChoices(Some(std::borrow::Cow::Borrowed(&n)), None);
            assert_eq!(proof.reconstruct_with(&mut choices).is_ok(), valid);
        }
    }

    #[test]
    fn require_a_chain_to_connect_the_disequality() {
        let n = KernelContext::new();
        for (other, ok) in [("c1 = c2", true), ("c1 = c3", false), ("c1 != c2", false)] {
            let target = ProofStep::mock("c4(c1) != c4(c2)");
            let equality = ProofStep::mock(other);
            let last = ProofStep::multiple_rewrite(0, vec![1], vec![], target.truthiness, 0);
            let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
            proof.add_step(ProofStepId::Active(0), &target);
            proof.add_step(ProofStepId::Active(1), &equality);
            proof.add_step(ProofStepId::Final, &last);
            assert_eq!(proof.reconstruct_instances().is_ok(), ok);
        }
    }

    #[test]
    fn strict_reconstruction_does_not_turn_generic_passive_units_into_ground_facts() {
        let n = KernelContext::new();
        let steps = [ProofStep::mock("c0(x0)"), ProofStep::mock("not c0(x0)")];
        let last = ProofStep::passive_contradiction(&steps);
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Passive(0), &steps[0]);
        proof.add_step(ProofStepId::Passive(1), &steps[1]);
        proof.add_step(ProofStepId::Final, &last);
        assert!(proof.reconstruct_instances().is_err());
    }

    #[test]
    fn final_clause_is_a_conclusion_and_cannot_be_a_premise() {
        let n = KernelContext::new();
        let pair = [ProofStep::mock("g0"), ProofStep::mock("not g0")];
        let last = ProofStep::passive_contradiction(&pair);
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        proof.add_step(ProofStepId::Passive(0), &pair[0]);
        proof.add_step(ProofStepId::Passive(1), &pair[1]);
        proof.add_step(ProofStepId::Final, &last);
        let final_id = ConcreteStepId::Output(ProofStepId::Final);
        assert!(proof.generic_clause(final_id).unwrap().is_impossible());
        assert!(proof.input_clause(ProofStepId::Final).is_err());
        let steps = proof.reconstruct_instances().unwrap();
        let output = steps.last().unwrap();
        assert_eq!(output.id, final_id);
        assert_eq!(output.premises.len(), 2);
        assert!(output.premises.iter().all(|p| *p < steps.len() - 1));
        proof.add_step(ProofStepId::Final, &last);
        assert!(proof.reconstruct_instances().is_err());
    }

    #[test]
    fn reject_a_passive_pair_that_does_not_contradict() {
        let n = KernelContext::new();
        for (other, ok) in [("not c1", true), ("c1", false), ("not c2", false)] {
            let steps = [ProofStep::mock("c1"), ProofStep::mock(other)];
            let last = ProofStep::passive_contradiction(&steps);
            let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
            proof.add_step(ProofStepId::Passive(0), &steps[0]);
            proof.add_step(ProofStepId::Passive(1), &steps[1]);
            proof.add_step(ProofStepId::Final, &last);
            assert_eq!(proof.reconstruct_instances().is_ok(), ok);
        }
    }

    #[test]
    fn nested_rewrite_retains_the_replacement_when_the_clause_vanishes() {
        use crate::term::Term;
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let pattern = ProofStep::mock("c3(x0) = c2(x0)");
        let target = ProofStep::mock("c5(c4(c3(c0))) != c5(c4(c2(c0)))");
        proof.add_step(ProofStepId::Active(0), &pattern);
        proof.add_step(ProofStepId::Active(1), &target);
        let step = ProofStep::directed_rewrite(
            0,
            &pattern,
            1,
            &target,
            true,
            &[crate::term::PathStep::Argument; 2],
            true,
            &Term::parse("c2(c0)"),
        );
        assert!(step.clause.is_impossible());
        let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&pattern.clause),
            Some(Clause::parse("c3(c0) = c2(c0)"))
        );
    }

    #[test]
    fn check_both_sides_of_a_rewrite_that_closes_the_goal() {
        use crate::term::Term;
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let pattern = ProofStep::mock("c3(x0) = c2(x0)");
        let target = ProofStep::mock("c3(c0) != c2(c0)");
        proof.add_step(ProofStepId::Active(0), &pattern);
        proof.add_step(ProofStepId::Active(1), &target);
        let make = |left, dest: &str| {
            ProofStep::directed_rewrite(
                0,
                &pattern,
                1,
                &target,
                left,
                &[],
                left,
                &Term::parse(dest),
            )
        };
        for step in [make(true, "c2(c0)"), make(false, "c3(c0)")] {
            assert!(step.clause.is_impossible());
            let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
            assert_eq!(inputs.len(), 2);
            assert_eq!(
                inputs[0].1.specialize_clause(&pattern.clause),
                Some(Clause::parse("c3(c0) = c2(c0)"))
            );
        }
        let invalid = make(true, "c2(c1)");
        assert!(proof
            .reconstruct_step(&invalid, VariableMap::new())
            .is_err());
        let mut bad_path = make(true, "c2(c0)");
        if let Rule::Rewrite(info) = &mut bad_path.rule {
            info.path = vec![crate::term::PathStep::Argument; 3].into();
        }
        assert!(proof
            .reconstruct_step(&bad_path, VariableMap::new())
            .is_err());
    }

    #[test]
    fn dependent_witness_simplification_keeps_both_concrete_arguments() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("not c0(c2,x0) or not c1(x0,x1)");
        let first = ProofStep::mock("c0(c2,c3)");
        let second = ProofStep::mock("c1(x0,c4(x0))");
        for (id, input) in [&base, &first, &second].into_iter().enumerate() {
            proof.add_step(ProofStepId::Active(id), input);
        }
        let mut step = ProofStep::resolution(0, &base, 1, &first, Clause::impossible());
        step.simplification_rules.push(2);
        step.trace = Some(
            base.clause
                .literals
                .iter()
                .map(|lit| LiteralTrace::Eliminated {
                    step: if lit == &Clause::parse("not c0(c2,x0)").literals[0] {
                        1
                    } else {
                        2
                    },
                    flipped: false,
                })
                .collect(),
        );
        let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
        let (_, map) = inputs
            .iter()
            .find(|(key, _)| *key == ProofStepId::Active(2))
            .unwrap();
        assert_eq!(
            map.specialize_clause(&second.clause),
            Some(Clause::parse("c1(c3,c4(c3))"))
        );
    }

    #[test]
    fn a_resolution_binding_must_also_satisfy_the_simplifier() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("not c0(x0) or c1(x0)");
        let pivot = ProofStep::mock("c0(c2(c3))");
        let reduce = ProofStep::mock("not c1(c2(x0))");
        let wrong = ProofStep::mock("not c1(c2(c4))");
        for (id, input) in [&base, &pivot, &reduce, &wrong].into_iter().enumerate() {
            proof.add_step(ProofStepId::Active(id), input);
        }
        let mut step = ProofStep::resolution(0, &base, 1, &pivot, Clause::impossible());
        for id in [2, 3] {
            step.simplification_rules = vec![id];
            step.trace = Some(
                base.clause
                    .literals
                    .iter()
                    .map(|lit| LiteralTrace::Eliminated {
                        step: if lit.positive { id } else { 1 },
                        flipped: false,
                    })
                    .collect(),
            );
            let inputs = proof.reconstruct_step(&step, VariableMap::new());
            if id == 3 {
                assert!(inputs.is_err());
                continue;
            }
            let inputs = inputs.unwrap();
            let (_, mapping) = inputs
                .iter()
                .find(|(key, _)| *key == ProofStepId::Active(2))
                .unwrap();
            assert_eq!(
                mapping.specialize_clause(&reduce.clause),
                Some(Clause::parse("not c1(c2(c3))"))
            );
        }
    }

    #[test]
    fn resolution_preserves_the_orientation_of_a_generic_elimination() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("not c0(x0) or not c1(x0,c2(x0))");
        let unit = ProofStep::mock("c0(c3)");
        let reduce = ProofStep::mock("c1(x0,c2(x0))");
        for (i, p) in [&base, &unit, &reduce].into_iter().enumerate() {
            proof.add_step(ProofStepId::Active(i), p);
        }
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::impossible());
        step.simplification_rules.push(2);
        for flip in [false, true] {
            step.trace = Some(
                base.clause
                    .literals
                    .iter()
                    .map(|lit| {
                        let pivot = lit.left.head() == unit.clause.literals[0].left.head();
                        LiteralTrace::Eliminated {
                            step: if pivot { 1 } else { 2 },
                            flipped: !pivot && flip,
                        }
                    })
                    .collect(),
            );
            let result = proof.reconstruct_step(&step, VariableMap::new());
            assert_eq!(result.is_ok(), !flip);
        }
    }

    #[test]
    fn keep_distinct_instantiations_of_one_universal_unit() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        assert!(matches!(
            proof.reconstruct_instances(),
            Err(CodeGenError::NoProof)
        ));
        let base = ProofStep::mock("not c0(c1) or not c0(c2)");
        let unit = ProofStep::mock("c0(x0)");
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::impossible());
        step.trace = Some(vec![
            LiteralTrace::Eliminated {
                step: 1,
                flipped: false
            };
            2
        ]);
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        proof.add_step(ProofStepId::Final, &step);
        // One scope per literal use, even before the proof is deduplicated.
        let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
        assert_eq!(inputs.len(), 3);
        for ((id, map), literal) in inputs[1..].iter().zip(&base.clause.literals) {
            assert_eq!(*id, ProofStepId::Active(1));
            assert_eq!(
                map.specialize_clause(&unit.clause),
                Some(Clause::new(vec![literal.negate()]))
            );
        }
        let steps = proof.reconstruct_instances().unwrap();
        assert_eq!(steps.len(), 4);
        let units: HashSet<_> = steps
            .iter()
            .filter(|s| s.id == ConcreteStepId::Output(ProofStepId::Active(1)))
            .map(|s| s.clause.clone())
            .collect();
        assert_eq!(
            units,
            HashSet::from([Clause::parse("c0(c1)"), Clause::parse("c0(c2)")])
        );
        assert_eq!(
            steps[3].premises.iter().copied().collect::<HashSet<_>>(),
            HashSet::from([0, 1, 2])
        );
        proof.all_steps.remove(1);
        assert!(proof.reconstruct_instances().is_err());
    }

    #[test]
    fn ground_survivors_with_the_same_substitution_as_the_pivot() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("c0(x0) or c1");
        let unit = ProofStep::mock("not c1");
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::parse("c0(x0)"));
        step.trace = Some(
            base.clause
                .literals
                .iter()
                .map(|l| {
                    if l.left.has_any_variable() {
                        LiteralTrace::Output {
                            index: 0,
                            flipped: false,
                        }
                    } else {
                        LiteralTrace::Eliminated {
                            step: 1,
                            flipped: false,
                        }
                    }
                })
                .collect(),
        );
        assert!(proof.reconstruct_step(&step, VariableMap::new()).is_err());
        let mut map = VariableMap::new();
        map.set(0, crate::term::Term::parse("c2"));
        let inputs = proof.reconstruct_step(&step, map).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&base.clause),
            Some(Clause::parse("c0(c2) or c1"))
        );
    }

    #[test]
    fn replay_requires_both_binary_premises_to_share_the_survivor() {
        let n = KernelContext::new();
        for (other, valid) in [
            ("not c0 or c1", true),
            ("not c0 or c2", false),
            ("c0 or c1", false),
            ("not c0 or not c1", false),
        ] {
            let base = ProofStep::mock("c0 or c1");
            let short = ProofStep::mock(other);
            let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
            proof.add_step(ProofStepId::Active(0), &base);
            proof.add_step(ProofStepId::Active(1), &short);
            let mut step = ProofStep::resolution(0, &base, 1, &short, Clause::parse("c1"));
            step.trace = Some(
                base.clause
                    .literals
                    .iter()
                    .map(|l| {
                        if l.to_string() == "c0" {
                            LiteralTrace::Eliminated {
                                step: 1,
                                flipped: false,
                            }
                        } else {
                            LiteralTrace::Output {
                                index: 0,
                                flipped: false,
                            }
                        }
                    })
                    .collect(),
            );
            let result = proof.reconstruct_step(&step, VariableMap::new());
            assert_eq!(result.is_ok(), valid, "{other}");
            if let Ok(inputs) = result {
                assert_eq!(inputs.len(), 2);
                for (i, (id, map)) in inputs.iter().enumerate() {
                    assert_eq!(*id, ProofStepId::Active(i));
                    assert!(map.is_empty());
                }
            }
        }
    }

    #[test]
    fn a_trace_cannot_assign_two_values_to_one_premise_variable() {
        let n = KernelContext::new();
        let base = ProofStep::mock("not c0(x0) or not c1(x0)");
        let first = ProofStep::mock("c0(c2)");
        for (second, valid) in [("c1(c2)", true), ("c1(c3)", false)] {
            let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
            let second = ProofStep::mock(second);
            for (id, step) in [&base, &first, &second].into_iter().enumerate() {
                proof.add_step(ProofStepId::Active(id), step);
            }
            let mut step = ProofStep::resolution(0, &base, 1, &first, Clause::impossible());
            step.simplification_rules.push(2);
            step.trace = Some(
                base.clause
                    .literals
                    .iter()
                    .map(|lit| LiteralTrace::Eliminated {
                        step: if lit.left.head() == first.clause.literals[0].left.head() {
                            1
                        } else {
                            2
                        },
                        flipped: false,
                    })
                    .collect(),
            );
            assert_eq!(
                proof.reconstruct_step(&step, VariableMap::new()).is_ok(),
                valid
            );
            step.trace.as_mut().unwrap().pop();
            assert!(proof.reconstruct_step(&step, VariableMap::new()).is_err());
        }
    }

    #[test]
    fn recover_bound_input_and_reject_invalid_trace() {
        let n = KernelContext::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("c0(x0)");
        let unit = ProofStep::mock("not c0(c1)");
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::impossible());
        step.trace = Some(vec![LiteralTrace::Eliminated {
            step: 1,
            flipped: false,
        }]);
        let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&base.clause),
            Some(Clause::parse("c0(c1)"))
        );
        // Source identity now lives solely in the rule. A missing
        // premise must fail even with a structurally valid trace.
        let mut missing = step.clone();
        let Rule::Resolution(rule) = &mut missing.rule else {
            unreachable!()
        };
        rule.long_id = 2;
        assert!(proof
            .reconstruct_step(&missing, VariableMap::new())
            .is_err());
        for item in [
            LiteralTrace::Impossible,
            LiteralTrace::Output {
                index: 5,
                flipped: false,
            },
            LiteralTrace::Eliminated {
                step: 1,
                flipped: true,
            },
            LiteralTrace::Eliminated {
                step: 0,
                flipped: false,
            },
        ] {
            step.trace.as_mut().unwrap()[0] = item;
            assert!(proof.reconstruct_step(&step, VariableMap::new()).is_err());
        }
    }
}
