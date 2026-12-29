// Modified for Venticorn.
use super::*;
use crate::interfaces::Step;
use crate::processor::CertificateReplay;
use tower_lsp::lsp_types::Range;

/// A goal under the cursor. Only a successful replay can produce steps.
/// An empty vector means the goal needed no explicit certificate lines.
pub struct SelectedGoal {
    pub name: String,
    pub range: Range,
    pub steps: Option<Vec<Step>>,
}

pub enum Selection {
    Goals(Vec<SelectedGoal>),
    Citation(crate::interfaces::CitationInfo),
}

impl Project {
    /// Expand the elaborated statement in the scope in which it was written.
    /// No certificate lookup, proof search or text substitution is involved.
    pub fn select_citation(
        &self,
        module: &ModuleRef,
        line: u32,
    ) -> Option<crate::interfaces::CitationInfo> {
        let (scope, node, text, target) = self.get_env_by_ref(module)?.citation_at(line)?;
        let value = &node.proposition()?.value;
        let expansion = crate::code_generator::CodeGenerator::new(&scope.bindings)
            .citation(self, value)
            .unwrap_or_else(|_| value.to_string());
        let theorem_location = target.and_then(|name| {
            let owner = self.get_env_by_id(name.module_id)?;
            let site = self.definition_site(name.module_id, &name.local_name, &owner.bindings)?;
            Some(crate::interfaces::Location {
                uri: site.uri,
                range: site.range,
            })
        });
        Some(crate::interfaces::CitationInfo {
            selection_text: text.to_owned(),
            theorem_name: target.map(|n| n.local_name.to_string()),
            theorem_location,
            expansion,
        })
    }

    /// Inspect a zero-based source line without starting proof search.
    pub fn select_goal(
        &self,
        module: &ModuleRef,
        line: u32,
    ) -> Result<Option<SelectedGoal>, String> {
        let mut goals = self.select_goals(module, line)?;
        if goals.len() > 1 {
            return Err("multiple proof obligations at this line".into());
        }
        Ok(goals.pop())
    }

    /// Visit all obligations attached to the selected declaration, never its body helpers.
    pub fn select_goals(&self, module: &ModuleRef, line: u32) -> Result<Vec<SelectedGoal>, String> {
        self.select_with_candidates(module, line, None)
    }

    pub(crate) fn select_with_candidates(
        &self,
        module: &ModuleRef,
        line: u32,
        recent: Option<&crate::certificate::CertificateStore>,
    ) -> Result<Vec<SelectedGoal>, String> {
        let env = self
            .get_env_by_ref(module)
            .ok_or_else(|| "could not load the selected module".to_owned())?;
        let Ok(path) = env.path_for_line(line) else {
            return Ok(Vec::new());
        };
        let cursor = NodeCursor::from_path(env, &path);
        let saved = self.selection_candidates(module);
        let candidates = recent
            .into_iter()
            .chain(saved.as_ref())
            .flat_map(|store| store.certs.iter());
        let selected = cursor
            .terminal_goals()
            .map(|node| {
                let goal = node.goal()?;
                let steps = {
                    let replay = CertificateReplay::new(self, &node);
                    candidates
                        .clone()
                        .filter(|cert| cert.goal == goal.name && cert.has_proof())
                        .find_map(|cert| replay.explain(cert).ok())
                        .map(|steps| steps.into_iter().map(|s| Step::checked(s, self)).collect())
                };
                Ok(SelectedGoal {
                    range: goal.range(),
                    name: goal.name,
                    steps,
                })
            })
            .collect::<Result<Vec<_>, String>>();
        selected
    }
}
