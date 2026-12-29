// Interfaces between the language server and various consumers.
// The "Params" structs are requests that come into the language server.
// The "Response" structs are responses that go out of the language server.
//
// This file should be kept parallel to vscode/interfaces.d.ts.

use std::collections::HashMap;

use serde::{Deserialize, Serialize};
use tower_lsp::lsp_types::{Range, Url};

use crate::saturation::{Outcome, Prover};

// Verification results belong to an exact editor document version.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DocumentProgress {
    pub version: i32,
    pub verified: Vec<(u32, u32)>,
}

// Overall progress for one build. The finished flag confirms that all events,
// including final verification ranges, have been published; counts alone do not.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ProgressResponse {
    pub build_id: Option<u32>,
    pub done: i32,
    pub total: i32,
    pub finished: bool,
    pub docs: HashMap<Url, DocumentProgress>,
}

impl ProgressResponse {
    pub fn default() -> ProgressResponse {
        ProgressResponse {
            build_id: None,
            done: 0,
            total: 0,
            finished: false,
            docs: HashMap::new(),
        }
    }
}

#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ProgressParams {}

/// Identifies one saved selection. Interactive search uses the same wire format.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SelectionParams {
    // Which document
    pub uri: Url,
    pub version: i32,

    // The selected line in the document
    pub selected_line: u32,

    // The search id, set by the extension.
    pub id: i32,
}

#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ClauseInfo {
    // A format for the user to see.
    // None if this is a contradiction.
    pub text: Option<String>,

    // Only activated clauses have an id
    pub id: Option<usize>,
}

#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Location {
    // Which document this assumption was made in.
    pub uri: Url,

    // The range in the source document corresponding to this proposition.
    // This is here for UI purposes. It is the place we should jump to or highlight to show
    // the user where this proposition is defined.
    pub range: Range,
}

// Information about one step in a proof.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ProofStepInfo {
    // The clause we are proving
    pub clause: ClauseInfo,

    // The clauses that we used to prove this one.
    // Each clause is tagged with its description.
    pub premises: Vec<(String, ClauseInfo)>,

    // Description of the rule used in this proof step
    pub rule: String,

    // Source is set when this proof step is based on a specific part of a codebase,
    // and we can find a location for it.
    pub location: Option<Location>,

    // The depth of this proof step in the proof tree, counting only expensive deductions.
    // TODO: should we get rid of this?
    pub depth: u32,
}

// The SearchStatus contains information about a search which may be finished, or may be in progress.
// outcome is None while the search is in progress.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SearchStatus {
    // Code for the proof that can be inserted.
    // This code has a standardized indentation. The base level is zero, and tabs are used for
    // nexted levels. The UI is responsible for making indentation match the surroundings.
    // If we don't have a proof, this is None.
    pub code: Option<Vec<String>>,

    // If we failed to generate the "code" field, this is the error message.
    pub code_error: Option<String>,

    // Steps in the proof, as we found them.
    // If we failed to find a proof, this is None.
    pub steps: Option<Vec<ProofStepInfo>>,

    // A stringification of the prover's Outcome, if it has finished.
    pub outcome: Option<String>,

    // Whether this proof needs simplification.
    // None if the search hasn't succeeded, so we don't have a proof.
    pub needs_simplification: Option<bool>,

    // How many clauses we have activated.
    // Any id below this, we can handle info requests to provide information for it.
    pub num_activated: usize,
}

impl SearchStatus {
    pub fn default() -> SearchStatus {
        SearchStatus {
            code: None,
            code_error: None,
            steps: None,
            outcome: None,
            needs_simplification: None,
            num_activated: 0,
        }
    }

    // Indicate that the search found a proof
    pub fn success(
        code: Option<Vec<String>>,
        code_error: Option<String>,
        steps: Vec<ProofStepInfo>,
        needs_simplification: bool,
        prover: &Prover,
    ) -> SearchStatus {
        SearchStatus {
            code,
            code_error,
            steps: Some(steps),
            outcome: Some(Outcome::Success.to_string()),
            needs_simplification: Some(needs_simplification),
            num_activated: prover.num_activated(),
        }
    }

    // Indicate that the search is still ongoing.
    pub fn pending(prover: &Prover) -> SearchStatus {
        SearchStatus {
            code: None,
            code_error: None,
            steps: None,
            outcome: None,
            needs_simplification: None,
            num_activated: prover.num_activated(),
        }
    }

    // Indicate that the search failed to find a proof, and has stopped.
    pub fn stopped(prover: &Prover, outcome: Outcome) -> SearchStatus {
        Self::stopped_ref(prover, &outcome)
    }

    pub fn stopped_ref(prover: &Prover, outcome: &Outcome) -> SearchStatus {
        SearchStatus {
            code: None,
            code_error: None,
            steps: None,
            outcome: Some(outcome.to_string()),
            needs_simplification: None,
            num_activated: prover.num_activated(),
        }
    }
}

// The SearchResponse is sent from language server -> extension -> webview with the result of a
// proof search, or information about a partial result.
//
// The SearchResponse will be polled until the SearchResult is available, so it can
// contain data that is updated over time.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SearchResponse {
    // Which document this search is for.
    pub uri: Url,
    pub version: i32,

    // A failure is distinct from an error. An error is a problem with the language server,
    // or the extension. Those are reported as jsonrpc errors.
    // A failure is when the user requested some operation that we can't do.
    // When we have a failure, this contains a failure message.
    pub failure: Option<String>,

    // When loading is true, it means that we can't start a search, because the version
    // requested is not loaded. The caller can wait and retry, or just abandon.
    pub loading: bool,

    // Information about the goal
    pub goal_name: Option<String>,
    pub goal_range: Option<Range>,

    // The line where we would insert a proof for this goal.
    // For "by" blocks, we add the keyword at the end of the line.
    // For other blocks, we insert the proof at the beginning of the line.
    pub proof_insertion_line: u32,

    // Whether we need to insert a new "by" block to hold code for this proof.
    pub insert_block: bool,

    // The status of the search process.
    // If it has not completed yet, this is None.
    pub status: SearchStatus,

    // The id for the search, provided by the extension
    pub id: i32,
}

impl SearchResponse {
    pub fn new(params: SearchParams) -> SearchResponse {
        SearchResponse {
            uri: params.uri,
            version: params.version,
            failure: None,
            loading: false,
            goal_name: None,
            goal_range: None,
            status: SearchStatus::default(),
            proof_insertion_line: 0,
            insert_block: false,
            id: params.id,
        }
    }
}

// The InfoParams are sent from webview -> extension -> language server, when the user is requesting
// more information about a search in progress.
//
// NOTE: keep this parallel to interfaces.ts in the webview.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InfoParams {
    // Each info request is associated with a single proof search.
    // We track this correlation using the id for the search request.
    pub search_id: i32,

    // Which clause we are requesting information for
    pub clause_id: usize,
}

// The InfoResult is sent from language server -> extension -> webview with the result of
// an info request.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InfoResult {
    // How we proved this clause
    pub step: ProofStepInfo,

    // The clauses that this clause can be used to prove.
    // Might be truncated.
    pub consequences: Vec<ProofStepInfo>,

    // The full number of consequences.
    // If this is larger than the length of consequences, we truncated the list.
    pub num_consequences: usize,
}

// If the request is out of sync with the server state, and we want to just ignore this request,
// returns a None result, along with a failure string describing what happened.
#[derive(Debug, Eq, PartialEq, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InfoResponse {
    // Matching to the request
    pub search_id: i32,

    pub failure: Option<String>,
    pub result: Option<InfoResult>,
}

/// Compatibility name for clients explicitly requesting a search.
pub type SearchParams = SelectionParams;

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SelectionResponse {
    pub uri: Url,
    pub version: i32,
    pub id: i32,
    pub loading: bool,
    #[serde(default)]
    pub building: bool,
    pub failure: Option<String>,
    pub goal_range: Option<Range>,
    pub goals: Vec<GoalInfo>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub citation: Option<CitationInfo>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CitationInfo {
    pub selection_text: String,
    pub theorem_name: Option<String>,
    pub theorem_location: Option<Location>,
    pub expansion: String,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GoalInfo {
    pub goal_name: String,
    pub has_cached_proof: bool,
    pub steps: Option<Vec<Step>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Step {
    pub statement: String,
    pub reason: String,
    pub location: Option<Location>,
}

impl Step {
    pub(crate) fn checked(
        step: crate::checker::CertificateStep,
        project: &crate::project::Project,
    ) -> Self {
        use crate::checker::StepReason;
        let witness = matches!(step.reason, StepReason::WitnessIntroduction(_));
        let (reason, location) = match step.reason {
            StepReason::EqualityResolution(_) => ("equality resolution".into(), None),
            StepReason::Extensionality(_) => ("extensionality".into(), None),
            StepReason::EqualityFactoring(_) => ("equality factoring".into(), None),
            StepReason::Injectivity(_) => ("injectivity".into(), None),
            StepReason::BooleanReduction(_) => ("boolean reduction".into(), None),
            StepReason::PreviousClaim => ("previous claim".into(), None),
            StepReason::Simplification => ("simplification".into(), None),
            StepReason::Witness => ("witness introduction".into(), None),
            StepReason::Assumption(source) | StepReason::WitnessIntroduction(source) => {
                let location = project
                    .path_from_module_id(source.module_id())
                    .and_then(|path| project.document_url(&path))
                    .map(|uri| Location {
                        uri,
                        range: source.range,
                    });
                let label = if witness {
                    format!("witness from {}", source.description())
                } else {
                    source.description()
                };
                (label, location)
            }
        };
        Self {
            // Format only the display copy. Keep the submitted line when
            // the general statement parser cannot represent proof syntax.
            statement: crate::statement::Statement::parse_str_with_options(&step.statement, true)
                .map(|s| s.to_string())
                .unwrap_or(step.statement),
            reason,
            location,
        }
    }
}

/// Label repeated choices only in the rendered steps. Stay outside
/// binders and declarations so identical text has the same scope.
pub fn display_proof_steps(mut steps: Vec<Step>) -> Vec<Step> {
    use crate::token::{Token, TokenType::*};
    if !steps.iter().any(|s| s.statement.contains("choose")) {
        return steps;
    }
    let mut found = Vec::new();
    let mut counts = HashMap::new();
    for (index, step) in steps.iter().enumerate() {
        let line = &step.statement;
        if line.contains('\n') {
            continue;
        }
        let tokens = Token::scan(line);
        if tokens.iter().any(|t| t.token_type == Let) {
            return steps;
        }
        let mut i = 0;
        while i + 3 < tokens.len() {
            let token = &tokens[i];
            if token.token_type == LeftBrace {
                break;
            }
            if token.text() != "choose"
                || tokens[i + 1].token_type != LeftParen
                || tokens[i + 2].token_type != Identifier
                || tokens[i + 3].token_type != Colon
            {
                i += 1;
                continue;
            }
            let Some(open) = (i + 4..tokens.len()).find(|&k| tokens[k].token_type == LeftBrace)
            else {
                break;
            };
            let mut depth = 1;
            let mut end = open;
            while depth > 0 && end + 1 < tokens.len() {
                end += 1;
                match tokens[end].token_type {
                    LeftBrace => depth += 1,
                    RightBrace => depth -= 1,
                    _ => {}
                }
            }
            if depth != 0 {
                break;
            }
            let range = token.start as usize..(tokens[end].start + tokens[end].len) as usize;
            let expr = &line[range.clone()];
            *counts.entry(expr.to_owned()).or_insert(0usize) += 1;
            found.push((index, range, expr.to_owned()));
            i = end + 1;
        }
    }
    let mut labels = HashMap::new();
    let mut legend = Vec::new();
    for (_, _, expr) in &found {
        if counts[expr] < 2 || labels.contains_key(expr) {
            continue;
        }
        let label = format!("⟨choice {}⟩", labels.len() + 1);
        legend.push(Step {
            statement: format!("{label} = {expr}"),
            reason: "display abbreviation".into(),
            location: None,
        });
        labels.insert(expr.clone(), label);
    }
    for (idx, range, expr) in found.into_iter().rev() {
        if let Some(name) = labels.get(&expr) {
            steps[idx].statement.replace_range(range, name);
        }
    }
    legend.extend(steps);
    legend
}
#[test]
fn repeated_choices_get_one_display_label_outside_binders() {
    let step = |s: &str| Step {
        statement: s.into(),
        reason: "checked".into(),
        location: None,
    };
    let shown = display_proof_steps(vec![
        step("choose(x: Bool) { x } = choose(x: Bool) { x }"),
        step("forall(y: Bool) { choose(x: Bool) { x } }"),
        step("choose(n, k)"),
    ]);
    assert_eq!(shown.len(), 4);
    assert_eq!(shown[1].statement, "⟨choice 1⟩ = ⟨choice 1⟩");
    assert!(shown[2].statement.contains("choose("));
    assert_eq!(shown[3].statement, "choose(n, k)");
}
