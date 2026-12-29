use crate::acorn_type::AcornType;
use crate::acorn_value::AcornValue;
use crate::atom::AtomId;
use std::collections::HashMap;

/// Owned by the admitting declaration. A nested expression can append goals
/// but cannot introduce them into its own proof environment.
pub(crate) type LocalGoals =
    std::rc::Rc<std::cell::RefCell<Vec<(tower_lsp::lsp_types::Range, AcornValue)>>>;

#[derive(Clone, Default)]
struct ProofScope {
    goals: LocalGoals,
    guards: Vec<(AtomId, AcornValue)>,
}

/// A substitution with its original lexical depth. Moving under
/// another binder shifts the free slots without capturing the value.
#[derive(Clone)]
struct LocalValue {
    depth: AtomId,
    value: AcornValue,
}

/// A representation of the variables on the stack.
#[derive(Clone)]
pub struct Stack {
    /// Maps the name of the variable to their depth and their type.
    vars: HashMap<String, (AtomId, AcornType)>,
    proof: Option<Box<ProofScope>>,
    locals: HashMap<String, LocalValue>,
}

impl Stack {
    pub fn new() -> Self {
        Stack {
            vars: HashMap::new(),
            proof: None,
            locals: HashMap::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.vars.len()
    }

    pub(crate) fn depth(&self) -> Option<AtomId> {
        self.vars.len().try_into().ok()
    }

    pub(crate) fn bind_local(&mut self, name: String, value: AcornValue) {
        self.locals.insert(
            name,
            LocalValue {
                depth: self.len() as AtomId,
                value,
            },
        );
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.vars.contains_key(name) || self.locals.contains_key(name)
    }

    pub(crate) fn local(&self, name: &str) -> Option<AcornValue> {
        let local = self.locals.get(name)?;
        let shift = self.depth()?.checked_sub(local.depth)?;
        Some(if shift == 0 {
            local.value.clone()
        } else {
            local.value.clone().insert_stack(local.depth, shift)
        })
    }

    pub(crate) fn in_dead_branch(&self) -> bool {
        self.proof
            .as_ref()
            .is_some_and(|p| p.guards.iter().any(|(_, v)| *v == AcornValue::Bool(false)))
    }

    pub(crate) fn accepts_proofs(&self) -> bool {
        self.proof.is_some()
    }

    pub(crate) fn without_proofs(&self) -> Self {
        let mut context = self.clone();
        context.proof = None;
        context
    }

    pub(crate) fn with_goals(goals: LocalGoals) -> Self {
        let mut scope = Self::new();
        scope.collect_goals(goals);
        scope
    }

    pub(crate) fn collect_goals(&mut self, goals: LocalGoals) {
        self.proof = Some(Box::new(ProofScope {
            goals,
            ..Default::default()
        }));
    }

    pub(crate) fn under_match<T>(
        &mut self,
        scrutinee: &AcornValue,
        pattern: &AcornValue,
        arity: usize,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let start = (self.len() - arity) as AtomId;
        self.under_guard(
            || {
                AcornValue::equals(
                    scrutinee.clone().insert_stack(start, arity as _),
                    pattern.clone(),
                )
            },
            f,
        )
    }

    pub(crate) fn under_guard<T>(
        &mut self,
        condition: impl FnOnce() -> AcornValue,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if let Some(p) = &mut self.proof {
            p.guards.push((self.vars.len() as AtomId, condition()));
        }
        let result = f(self);
        if let Some(p) = &mut self.proof {
            p.guards.pop();
        }
        result
    }

    // Keep the argument variables already introduced by the match.
    // Pattern and scrutinee are compared after lifting to the current scope.
    pub(crate) fn matched_value(&self, value: &AcornValue) -> Option<AcornValue> {
        let proof = self.proof.as_ref()?;
        let level = self.depth()?;
        for (depth, premise) in proof.guards.iter().rev() {
            if let AcornValue::Binary(crate::acorn_value::BinaryOp::Equals, lhs, rhs) = premise {
                if lhs.as_ref().clone().insert_stack(*depth, level - depth) == *value {
                    return Some(rhs.as_ref().clone().insert_stack(*depth, level - depth));
                }
            }
        }
        None
    }

    fn guarded(
        &self,
        proof: &ProofScope,
        level: AtomId,
        mut conclusion: AcornValue,
    ) -> Option<AcornValue> {
        for (depth, guard) in proof.guards.iter().rev() {
            let premise = guard.clone().insert_stack(*depth, level - depth);
            if premise == conclusion || premise == AcornValue::Bool(false) {
                return None;
            }
            if premise != AcornValue::Bool(true) {
                conclusion = AcornValue::implies(premise, conclusion);
            }
        }
        Some(conclusion)
    }

    pub(crate) fn require(
        &self,
        statement: &crate::statement::Statement,
        value: AcornValue,
    ) -> crate::elaboration::Result<()> {
        use crate::elaboration::ErrorSource;
        let Some(proof) = &self.proof else {
            return Err(statement.error("local proof needs an enclosing definition"));
        };
        let level = self
            .depth()
            .ok_or_else(|| statement.error("too many bound variables"))?;
        let Some(value) = self.guarded(proof, level, value) else {
            return Ok(());
        };
        self.close_local_goal(value, statement, proof)
    }

    fn close_local_goal(
        &self,
        mut value: AcornValue,
        statement: &crate::statement::Statement,
        proof: &ProofScope,
    ) -> crate::elaboration::Result<()> {
        use crate::elaboration::ErrorSource;
        let mut args: Vec<_> = self
            .names()
            .into_iter()
            .map(|name| self.vars[name].1.clone())
            .collect();
        // Unused dependent domains would require synthesizing a value
        // just to state the proof. Omit a binder only if weakening the
        // shortened expression reconstructs the original exactly.
        for i in (0..args.len()).rev() {
            if !args[i].has_indices() {
                continue;
            }
            let rest = AcornValue::forall(args[i + 1..].to_vec(), value.clone());
            let shorter = rest
                .clone()
                .bind_values(i as _, i as _, &[AcornValue::Bool(false)]);
            if shorter.clone().insert_stack(i as _, 1) != rest {
                continue;
            }
            value = shorter;
            args.truncate(i);
        }
        let closed = AcornValue::forall(args, value);
        closed.validate().map_err(|e| statement.error(&e))?;
        proof.goals.borrow_mut().push((statement.range(), closed));
        Ok(())
    }

    pub fn names(&self) -> Vec<&str> {
        let mut answer: Vec<&str> = vec![""; self.vars.len()];
        for (name, (i, _)) in &self.vars {
            answer[*i as usize] = name;
        }
        answer
    }

    pub fn insert(&mut self, name: String, acorn_type: AcornType) -> AtomId {
        let i = self.vars.len() as AtomId;
        self.vars.insert(name, (i, acorn_type));
        i
    }

    pub(crate) fn remove(&mut self, name: &str) {
        self.vars.remove(name);
    }

    pub fn remove_all(&mut self, names: &[String]) {
        for name in names {
            self.remove(name);
        }
    }

    /// Returns the depth and type of the variable with this name.
    pub(crate) fn get(&self, name: &str) -> Option<&(AtomId, AcornType)> {
        self.vars.get(name)
    }
}
