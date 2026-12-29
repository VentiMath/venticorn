//! Each processor pairs one search with its own normalizer and symbol table.
//! Full and premise-filtered searches can assign different IDs to the same
//! source symbol. Decode a proof with the processor that found it, including
//! after a filtered search falls back to the full set of facts.
pub(crate) use crate::checker::CertificateReplay;
pub use crate::saturation::Processor;

use crate::{builder::BuildError, goal::Goal, project::Project, proof_scope::ProofScope};

impl Processor {
    /// Bind the symbol table before ingesting the first visible fact.
    pub(crate) fn in_scope(project: &Project, scope: &ProofScope) -> Self {
        Self::with_tokens(scope.clone(), [project.build_stopped.as_ref().clone()])
    }

    pub(crate) fn with_imports(
        project: &Project,
        scope: &ProofScope,
        filter: Option<&crate::project::ImportFilter>,
    ) -> Result<Self, BuildError> {
        Self::with_policy(project, scope, filter, None)
    }

    pub(crate) fn with_policy(
        project: &Project,
        scope: &ProofScope,
        filter: Option<&crate::project::ImportFilter>,
        policy: Option<crate::saturation::scorer::Policy>,
    ) -> Result<Self, BuildError> {
        let mut prover = Self::in_scope(project, scope);
        if let Some(policy) = policy {
            prover
                .evaluation_policy(policy)
                .map_err(|e| BuildError::new(Default::default(), e))?;
        }
        let dependencies = project.dependencies_in_scope(scope);
        if let Some(missing) = dependencies
            .iter()
            .find(|&&id| project.get_env_by_id(id).is_none())
        {
            return Err(BuildError::new(
                Default::default(),
                format!("unavailable proof dependency {}", missing.get()),
            ));
        }
        prover.ingest_prefix(project.iter_dependency_facts(dependencies, filter))?;
        Ok(prover)
    }

    pub(crate) fn ingest_locals(
        &mut self,
        node: &crate::node::NodeCursor,
        include_children: bool,
    ) -> Result<(), BuildError> {
        self.ingest_prefix(node.local_facts(include_children))
    }

    /// Finish setup before handing a processor to a search. A failed
    /// installation consumes the partial state along with its symbol table.
    pub(crate) fn with_goal(mut self, goal: &Goal) -> Result<Self, BuildError> {
        self.install_goal(goal)?;
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::Certificate;
    use crate::checker::CheckError;

    #[test]
    fn failed_replay_cannot_supply_the_next_candidate_with_a_proof() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem impossible { false }");
        let id = project.expect_ok("main");
        let node = project
            .get_env_by_id(id)
            .unwrap()
            .get_node_by_name("impossible");
        let mut replay = CertificateReplay::new(&project, &node);
        let cert = |lines| Certificate::new("impossible".into(), Some(lines));
        assert!(replay.check(&cert(vec!["false".into()])).is_err());
        assert!(replay.check(&cert(vec![])).is_err());
        assert!(replay
            .check(&Certificate::placeholder("impossible".into()))
            .is_err());
        assert!(matches!(
            replay.check(&Certificate::new("other".into(), Some(vec![]))),
            Err(CheckError::Unsupported(_))
        ));
    }
}

#[cfg(test)]
#[test]
fn request_cancellation_does_not_cancel_a_sibling_or_revive_an_old_build() {
    use crate::saturation::{Outcome, ProverParams};
    use tokio_util::sync::CancellationToken;
    let mut project = Project::new_mock();
    let token = CancellationToken::new();
    let mut sibling = Processor::new(&project, false);
    let mut first = sibling.clone().with_token(token.clone());
    token.cancel();
    assert_eq!(first.search(ProverParams::PARTIAL), Outcome::Interrupted);
    assert_eq!(sibling.search(ProverParams::PARTIAL), Outcome::Exhausted);
    project.stop_builds();
    project.allow_builds();
    assert_eq!(sibling.search(ProverParams::PARTIAL), Outcome::Interrupted);
    assert_eq!(
        Processor::new(&project, false).search(ProverParams::PARTIAL),
        Outcome::Exhausted
    );
}

#[cfg(test)]
#[test]
fn explicit_tokens_interrupt_independently_or_allow_an_unbound_search() {
    use crate::saturation::{Outcome, ProverParams};
    use tokio_util::sync::CancellationToken;
    let mut free = Processor::with_tokens(Default::default(), []);
    assert_eq!(free.search(ProverParams::PARTIAL), Outcome::Exhausted);
    for i in [0, 1] {
        let tokens = [CancellationToken::new(), CancellationToken::new()];
        let mut p = Processor::with_tokens(Default::default(), tokens.clone());
        tokens[i].cancel();
        assert_eq!(p.search(ProverParams::PARTIAL), Outcome::Interrupted);
        assert!(!tokens[1 - i].is_cancelled());
    }
}

#[test]
fn split_premises_match_a_fresh_search_and_replay() {
    use crate::{checker::Checker, prover::Outcome};
    let mut project = Project::new_mock();
    project.mock(
        "/mock/base.ac",
        "let seed: Bool = axiom\naxiom start { seed }",
    );
    project.mock("/mock/main.ac", "import base\nlet flag: Bool = axiom\naxiom bridge { base.seed implies flag }\ntheorem goal { flag }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let goal = node.goal().unwrap();
    let mut fresh = Processor::in_scope(&project, node.goal_scope());
    for fact in node.usable_facts(&project) {
        fresh.ingest_fact(fact).unwrap();
    }
    let mut split = Processor::with_imports(&project, node.goal_scope(), None).unwrap();
    assert!(split.num_passive() > 0);
    split.ingest_locals(&node, true).unwrap();
    assert_eq!(fresh.num_passive(), split.num_passive());
    for processor in [&mut fresh, &mut split] {
        processor.try_set_goal(&goal).unwrap();
        assert_eq!(processor.verification_search(), Outcome::Success);
        let cert = processor.make_cert(&project, &node).unwrap();
        Checker::check_cert(&project, &node, &cert).unwrap();
    }
    assert_eq!(fresh.num_activated(), split.num_activated());
    assert_eq!(fresh.get_useful_fact_names(), split.get_useful_fact_names());
}

#[test]
fn an_incomplete_import_graph_cannot_supply_a_processor() {
    let project = Project::new_mock();
    let mut scope = ProofScope::default();
    scope.import(crate::module::ModuleId(u16::MAX));
    let Err(error) = Processor::with_imports(&project, &scope, None) else {
        panic!("accepted an unavailable module")
    };
    assert!(error.message.contains("unavailable proof dependency"));
}
