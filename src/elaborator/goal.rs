// Modified for Venticorn: preserve anonymous goal identity when code generation is unavailable.
use std::sync::Arc;
use tower_lsp::lsp_types::Range;

use crate::acorn_value::AcornValue;
use crate::environment::Environment;
use crate::module::ModuleId;
use crate::proposition::Proposition;

/// A proposition and its lexical scope, display name and source bounds.
#[derive(Clone)]
pub struct Goal {
    // Immutable interpretation of process-local IDs, never a memoized goal digest.
    pub(crate) cache_modules: Option<std::sync::Arc<Vec<crate::module::ModuleRef>>>,
    pub proof_scope: crate::proof_scope::ProofScope,
    pub module_id: ModuleId,

    // Display name shared by search, diagnostics and certificates. It is not a unique key.
    pub name: String,

    // The goal itself.
    pub proposition: Arc<Proposition>,
    // A local, fully applied predicate naming this theorem.
    // Only the elaborator may supply this additional form for proof search.
    pub(crate) theorem_alias: Option<Arc<AcornValue>>,

    // Whether it's okay if we discover an inconsistency in the provided facts.
    // If it's not okay, we warn the user.
    pub inconsistency_okay: bool,

    // Inclusive source bounds, including the entire proof block.
    pub first_line: u32,
    pub last_line: u32,

    // Cache identity includes every enclosing proof block, whose later statements
    // may affect this goal’s hypotheses or inconsistency policy.
    pub(crate) cache_last_line: u32,
}

impl Goal {
    pub fn value(&self) -> &AcornValue {
        &self.proposition.value
    }
    pub fn range(&self) -> Range {
        self.proposition.source.range
    }
    pub fn has_generic(&self) -> bool {
        self.proposition.has_generic()
    }
    /// Claims without their own block receive proofs at the start of the claim.
    pub fn interior(
        env: &Environment,
        prop: &Proposition,
        scope: &crate::proof_scope::ProofScope,
    ) -> Result<Self, String> {
        Self::shared_interior(env, Arc::new(prop.clone()), scope)
    }

    pub(crate) fn shared_interior(
        env: &Environment,
        prop: Arc<Proposition>,
        scope: &crate::proof_scope::ProofScope,
    ) -> Result<Self, String> {
        let range = prop.source.range;
        let mut context = Self::from_shared(env, prop, range.start.line, range.end.line)?;
        context.proof_scope = scope.clone();
        Ok(context)
    }
    /// A block proof is inserted immediately before its closing line.
    pub fn block(env: &Environment, goal: Proposition) -> Result<Self, String> {
        Self::new(env, goal, env.first_line(), env.last_line())
    }
    pub(crate) fn canonical_cache_policy(&self) -> Option<[u8; 32]> {
        let modules = self.cache_modules.as_ref()?;
        crate::persistent_cache::goal_policy(std::slice::from_ref(self), &|id| {
            modules.get(id.index()).cloned()
        })
    }

    // Human-readable text is separate from the stable source identifier used by fact selection.
    pub fn description(&self) -> &str {
        &self.name
    }

    pub fn new(
        env: &Environment,
        proposition: Proposition,
        first_line: u32,
        last_line: u32,
    ) -> Result<Goal, String> {
        Self::from_shared(env, Arc::new(proposition), first_line, last_line)
    }

    fn from_shared(
        env: &Environment,
        proposition: Arc<Proposition>,
        first_line: u32,
        last_line: u32,
    ) -> Result<Self, String> {
        use crate::code_generator::Error;
        if proposition.has_generic() {
            return Err("goal still contains unresolved type parameters".into());
        }
        let name = match proposition.theorem_name() {
            Some(name) => name.to_string(),
            None => match env.bindings.value_to_code(&proposition.value) {
                Ok(code) => code,
                // A typed expression may refer to an inaccessible module or
                // a construct without source rendering. Keep its obligation.
                Err(
                    Error::UnnamedType(_) | Error::UnimportedModule(..) | Error::UnhandledValue(_),
                ) => format!("claim at line {}", proposition.source.range.start.line + 1),
                Err(error) => return Err(error.to_string()),
            },
        };
        Ok(Goal {
            cache_modules: None,
            theorem_alias: None,
            proof_scope: env.bindings.proof_scope().clone(),
            module_id: env.module_id,
            name,
            proposition,
            inconsistency_okay: env.includes_explicit_false,
            first_line,
            last_line,
            cache_last_line: last_line,
        })
    }
}

/// Compatibility name for callers accepting the complete proof context.
pub type GoalContext = Goal;
