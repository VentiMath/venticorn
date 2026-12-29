//! Reuse premises along the exact lexical path of one immutable build.
use super::{CheckError, Checker};
use crate::block::{Node, NodeCursor};
use crate::kernel::kernel_context::KernelContext;
use crate::module::ModuleId;
use crate::project::Project;
use crate::proof_scope::ProofScope;
use crate::proof_step::Truthiness;
use crate::source::{Source, SourceType};
use tower_lsp::lsp_types::Range;

pub(crate) struct ReplayCache<'p> {
    project: &'p Project,
    prefix: Option<Prefix>,
    // Keep one alternate module prefix when adjacent goals introduce
    // different rigid inputs. Local hypotheses never enter this slot.
    alternate: Option<Prefix>,
    local: Option<Local>,
    ancestor: Option<Local>,
    specialized: Vec<Specialized>,
}

// The project borrow keeps every node alive at a stable address. Compare
// identities only inside the same module, declaration and proof scope.
// A range or a child index alone can coincide in two sibling branches.
#[derive(Clone)]
struct Local {
    nodes: Vec<(usize, Truthiness)>,
    definitions: Vec<(ModuleId, Range)>,
    symbols: KernelContext,
    checker: Checker,
}

type Specialized = (Vec<crate::acorn_value::ConstantInstance>, Prefix);

struct Prefix {
    module: ModuleId,
    end: usize,
    definitions: Vec<(ModuleId, Range)>,
    symbols: KernelContext,
    checker: Checker,
}

impl<'p> ReplayCache<'p> {
    pub(crate) fn new(project: &'p Project) -> Self {
        Self {
            project,
            prefix: None,
            alternate: None,
            local: None,
            ancestor: None,
            specialized: Vec::new(),
        }
    }

    // Only facts from the source tree may extend the saved context.
    // Goal-specific demands, negations and submitted lines stay in the copy.
    pub(super) fn prepare(
        &mut self,
        project: &Project,
        node: &NodeCursor<'_>,
        scope: &ProofScope,
        goal: &Source,
    ) -> Result<Option<(KernelContext, Checker, Vec<crate::fact::Fact>)>, CheckError> {
        let (env, end) = node.module_position();
        if !std::ptr::eq(project, self.project)
            || !project
                .get_env_by_id(env.module_id)
                .is_some_and(|e| std::ptr::eq(e, env))
        {
            return Ok(None);
        }
        // Take the entry before extending it. An error discards partial work.
        let eligible = |p: &Prefix| p.module == env.module_id && p.end <= end;
        let mut prior = self.prefix.take().filter(eligible);
        self.alternate = self.alternate.take().filter(eligible);
        let switched = prior
            .as_ref()
            .is_some_and(|p| p.symbols.proof_scope() != scope);
        if switched {
            // Match the entire authority, including lexical input types.
            // A hit only avoids rebuilding the earlier module declarations.
            let saved = self
                .alternate
                .take()
                .filter(|p| p.symbols.proof_scope() == scope);
            self.alternate = prior;
            prior = saved;
        }
        let mut specialized = std::mem::take(&mut self.specialized);
        if switched || prior.is_none() {
            specialized.clear();
        }
        let prior_local = self
            .local
            .take()
            .filter(|_| !switched && prior.as_ref().is_some_and(|p| p.end == end));
        // Both entries belong to the same project, scope and module position.
        // Taking them also discards both if preparing the new path fails.
        let mut ancestor = self.ancestor.take().filter(|_| prior_local.is_some());
        // The checker needs the exported facts in dependency order only
        // on a cache miss. Lower each as it arrives instead of retaining a
        // second full copy of all imported propositions during setup.
        let imports = prior
            .is_none()
            .then(|| project.dependencies_in_scope(scope));
        let mut prefix = prior.unwrap_or_else(|| Prefix {
            module: env.module_id,
            end: 0,
            definitions: Vec::new(),
            symbols: KernelContext::with_scope(scope.clone()),
            checker: Checker::new(),
        });
        let origin = (goal.module, goal.range);
        // A named goal may share a range with its own definition. Let the
        // ordinary path apply the induction and nullary-goal rules in full.
        if prefix.definitions.contains(&origin) {
            return Ok(None);
        }
        let earlier = env.nodes[prefix.end..end]
            .iter()
            .filter_map(|n| n.get_fact_with_truthiness(Truthiness::Factual));
        let mut steps = Vec::new();
        let exported = project.iter_dependency_facts(imports.into_iter().flatten(), None);
        for fact in exported.chain(earlier) {
            let source = fact.source();
            match &source.source_type {
                SourceType::NegatedGoal => continue,
                SourceType::ConstantDefinition(..) => {
                    let location = (source.module, source.range);
                    if location == origin {
                        return Ok(None);
                    }
                    prefix.definitions.push(location);
                }
                _ => {}
            }
            // Only extend derived branches through ordinary closed facts.
            // A new definition, generic or membership can change the demand graph.
            if !specialized.is_empty() {
                let ordinary = matches!(&fact, crate::fact::Fact::Proposition(p) if !p.has_generic())
                    && !matches!(
                        source.source_type,
                        SourceType::TypeDefinition(..) | SourceType::ConstantDefinition(..)
                    );
                if ordinary {
                    specialized.retain_mut(|(_, p)| {
                        let mut extra = Vec::new();
                        if p.symbols
                            .append_search_fact(fact.clone(), &mut extra)
                            .is_err()
                        {
                            return false;
                        }
                        p.checker
                            .seed_more(&extra, Some(p.symbols.kernel_context().type_store()));
                        true
                    });
                } else {
                    specialized.clear();
                }
            }
            prefix
                .symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|e| CheckError::Normalization(e.message))?;
        }
        prefix
            .checker
            .seed_more(&steps, Some(prefix.symbols.kernel_context().type_store()));
        prefix.end = end;
        let nodes = node.replay_tail();
        let tail = nodes.as_slice();
        let continuing = prior_local.as_ref().is_some_and(|l| {
            l.nodes.len() <= tail.len()
                && l.nodes.iter().zip(tail).all(|(&(id, role), (node, r))| {
                    id == std::ptr::from_ref(*node).addr() && role == *r
                })
        });
        let start = if continuing {
            &prefix
        } else {
            prefix
                .specialize(&mut specialized, tail, goal)
                .unwrap_or(&prefix)
        };
        let local = if tail.is_empty() {
            None
        } else {
            start.extend_local(prior_local, &mut ancestor, tail, origin)?
        };
        // A definition at the goal's own location requires the ordinary
        // induction checks. Retain the module prefix and replay all locals.
        // A single-obligation declaration has no sibling that could reuse
        // these hypotheses. Give its private state directly to the checker.
        if node.root_node().num_goals() == 1 {
            if let Some(l) = local {
                self.specialized = specialized;
                self.prefix = Some(prefix);
                return Ok(Some((l.symbols, l.checker, Vec::new())));
            }
        }
        let prepared = match &local {
            Some(l) => (l.symbols.clone(), l.checker.clone(), Vec::new()),
            None => (
                start.symbols.clone(),
                start.checker.fork_for_goal(),
                nodes
                    .into_iter()
                    .filter_map(|(node, role)| node.get_fact_with_truthiness(role))
                    .collect(),
            ),
        };
        if local.is_some() {
            self.ancestor = ancestor;
        }
        self.specialized = specialized;
        self.local = local;
        self.prefix = Some(prefix);
        Ok(Some(prepared))
    }
}

impl Prefix {
    // The first hypothetical fact can demand many instances of earlier laws.
    // Only the requests enter this cache. The requesting fact, its witnesses
    // and all subsequent local assumptions are added to a private fork.
    fn specialize<'s>(
        &self,
        cache: &'s mut Vec<Specialized>,
        tail: &[(&Node, Truthiness)],
        goal: &Source,
    ) -> Option<&'s Prefix> {
        let fact = tail
            .iter()
            .find_map(|(n, r)| n.get_fact_with_truthiness(*r))?;
        let p = fact.as_proposition()?;
        if p.has_generic()
            || p.validate_params().is_err()
            || p.truthiness() != Truthiness::Hypothetical
            || !Checker::usable_premise(&fact, goal)
        {
            return None;
        }
        let key = self.symbols.replay_roots(&p.value);
        if key.is_empty() {
            return None;
        }
        if let Some(i) = cache.iter().position(|(k, _)| *k == key) {
            return Some(&cache[i].1);
        }
        let mut symbols = self.symbols.clone();
        let requests = symbols.monomorphize_for_value(&p.value);
        // A small demand costs less to repeat than cloning the checker.
        if requests.len() < 32
            || requests.iter().any(|f| {
                f.truthiness() != Some(Truthiness::Factual) || !Checker::usable_premise(f, goal)
            })
        {
            return None;
        }
        let mut steps = vec![];
        for f in requests {
            symbols.append_monomorphic_fact(f, &mut steps).ok()?;
        }
        let mut checker = self.checker.clone();
        checker.seed_more(&steps, Some(symbols.kernel_context().type_store()));
        // Bound the number of independent demand sets per module.
        if cache.len() >= 6 {
            cache.remove(0);
        }
        cache.push((
            key,
            Prefix {
                module: self.module,
                end: self.end,
                definitions: vec![],
                symbols,
                checker,
            },
        ));
        Some(&cache.last()?.1)
    }

    fn extend_local(
        &self,
        prior: Option<Local>,
        ancestor: &mut Option<Local>,
        tail: &[(&Node, Truthiness)],
        origin: (ModuleId, Range),
    ) -> Result<Option<Local>, CheckError> {
        let ids: Vec<_> = tail
            .iter()
            .map(|(node, role)| (std::ptr::from_ref(*node).addr(), *role))
            .collect();
        // Retain one enclosing path, never any derived lines from a proof attempt.
        // An ancestor is valid only for the same prefix, roles and node identities.
        if ancestor
            .as_ref()
            .is_some_and(|a| !ids.starts_with(&a.nodes))
        {
            *ancestor = None;
        }
        let prior = prior.filter(|l| ids.starts_with(&l.nodes));
        if ancestor.is_none() {
            if let Some(local) = &prior {
                if ids.len() > local.nodes.len() {
                    *ancestor = Some(local.clone());
                }
            }
        }
        let mut local = prior.or_else(|| ancestor.clone()).unwrap_or_else(|| Local {
            nodes: Vec::new(),
            definitions: Vec::new(),
            symbols: self.symbols.clone(),
            checker: self.checker.fork_for_goal(),
        });
        if local.definitions.contains(&origin) {
            return Ok(None);
        }
        let mut steps = Vec::new();
        for (node, role) in &tail[local.nodes.len()..] {
            let Some(fact) = node.get_fact_with_truthiness(*role) else {
                continue;
            };
            let source = fact.source();
            match &source.source_type {
                SourceType::NegatedGoal => continue,
                SourceType::ConstantDefinition(..) => {
                    let location = (source.module, source.range);
                    if location == origin {
                        return Ok(None);
                    }
                    local.definitions.push(location);
                }
                _ => {}
            }
            local
                .symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|e| CheckError::Normalization(e.message))?;
        }
        local.nodes = ids;
        local
            .checker
            .seed_more(&steps, Some(local.symbols.kernel_context().type_store()));
        Ok(Some(local))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{certificate::Certificate, checker::CertificateReplay};
    fn compare(
        cache: &mut ReplayCache<'_>,
        project: &Project,
        node: &NodeCursor<'_>,
        lines: &[&str],
    ) -> bool {
        let cert = Certificate::new(
            node.goal().unwrap().name,
            Some(lines.iter().map(|s| s.to_string()).collect()),
        );
        let mut replay = CertificateReplay::new(project, node);
        let cold = replay.check(&cert);
        let warm = replay.check_cached(&cert, cache);
        assert_eq!(cold, warm);
        warm.is_ok()
    }

    #[test]
    fn share_only_generic_laws_across_opposite_assumptions() {
        let mut project = Project::new_mock();
        let mut src = String::from("define id[T](x: T) -> T { x }\nlet flag: Bool = axiom\n");
        for i in 0..40 {
            src.push_str(&format!("axiom identity{}[T](x: T) {{ id(x) = x }}\n", i));
        }
        src.push_str("if id(flag) {\n id(flag)\n}\nif not id(flag) {\n id(flag)\n}\n");
        project.mock("/mock/main.ac", &src);
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let nodes: Vec<_> = env.iter_goals().collect();
        let mut cache = ReplayCache::new(&project);
        assert_eq!(nodes.len(), 2);
        assert!(compare(&mut cache, &project, &nodes[0], &[]));
        assert_eq!(cache.specialized.len(), 1);
        let first_key = cache.specialized[0].0.clone();
        assert!(!compare(&mut cache, &project, &nodes[1], &[]));
        assert_eq!(cache.specialized.len(), 1);
        assert_eq!(cache.specialized[0].0, first_key);
        assert!(!compare(&mut cache, &project, &nodes[1], &["false"]));
        assert!(compare(&mut cache, &project, &nodes[0], &[]));
    }

    #[test]
    fn replay_borrows_only_the_current_lexical_environment() {
        use std::borrow::Cow;
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","let flag: Bool = axiom\ntheorem demo { true } by {\nflag\nlet later: Bool = true\nlater\n}");
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let nodes: Vec<_> = env.iter_goals().collect();
        assert!(nodes.len() >= 2);
        let early = nodes[0].replay_bindings();
        assert!(matches!(early, Cow::Owned(_)));
        assert!(early.has_constant_name("flag"));
        assert!(!early.has_constant_name("later"));
        let mut end = nodes[1].replay_bindings();
        assert!(matches!(end, Cow::Borrowed(_)));
        assert!(end.has_constant_name("later"));
        end.to_mut().add_data_type("Private");
        assert!(!env.bindings.name_in_use("Private"));
        let mut cache = ReplayCache::new(&p);
        assert!(!compare(&mut cache, &p, &nodes[0], &["later"]));
        assert!(compare(&mut cache, &p, &nodes[1], &[]));
    }

    #[test]
    fn reversing_order_and_changing_modules_rebuilds_the_lexical_prefix() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","let flag: Bool = axiom\ntheorem before { flag }\naxiom later { flag }\ntheorem after { flag }");
        p.mock(
            "/mock/other.ac",
            "let flag: Bool = axiom\ntheorem goal { flag }",
        );
        let id = p.expect_ok("main");
        let other = p.expect_ok("other");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let before = env.get_node_by_name("before");
        let after = env.get_node_by_name("after");
        assert!(compare(&mut cache, &p, &after, &[]));
        assert!(!compare(&mut cache, &p, &before, &[]));
        assert!(!compare(&mut cache, &p, &before, &["before"]));
        assert!(compare(&mut cache, &p, &after, &[]));
        assert!(!compare(
            &mut cache,
            &p,
            &p.get_env_by_id(other).unwrap().get_node_by_name("goal"),
            &[]
        ));
    }

    #[test]
    fn returning_from_a_generic_scope_cannot_export_its_inputs_or_later_names() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"
            let flag: Bool = axiom
            theorem first { true }
            theorem identity[T](x: T) { x = x }
            theorem outside { flag }
            let later: Bool = true
        "#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let first = env.get_node_by_name("first");
        let generic = env.get_node_by_name("identity");
        let outside = env.get_node_by_name("outside");
        assert_ne!(first.goal_scope(), generic.goal_scope());
        assert!(compare(&mut cache, &p, &first, &[]));
        assert!(compare(&mut cache, &p, &generic, &[]));
        assert!(cache.alternate.is_some());
        assert!(!compare(&mut cache, &p, &outside, &["later"]));
        assert_eq!(
            cache.prefix.as_ref().unwrap().symbols.proof_scope(),
            outside.goal_scope()
        );
        assert!(!compare(&mut cache, &p, &outside, &[]));
        assert!(compare(&mut cache, &p, &first, &[]));
        assert!(cache.alternate.is_none());
    }

    #[test]
    fn proof_lines_and_hypotheses_never_become_premises() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            "let flag: Bool = axiom\ntheorem first { flag implies flag }\ntheorem second { flag }",
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        assert!(compare(&mut cache, &p, &env.get_node_by_name("first"), &[]));
        let node = env.get_node_by_name("second");
        for lines in [&["flag"][..], &["false"], &[], &["second"]] {
            assert!(!compare(&mut cache, &p, &node, lines));
        }
    }

    #[test]
    fn nested_goals_use_only_their_own_lexical_hypotheses() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","let flag: Bool = axiom\ntheorem first { flag implies flag } by {\n if flag {\n  flag\n }\n}\ntheorem second { flag }");
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let nodes: Vec<_> = env.iter_goals().collect();
        assert!(nodes.len() >= 3);
        for node in &nodes[..nodes.len() - 1] {
            compare(&mut cache, &p, node, &[]);
        }
        assert!(cache.prefix.is_some());
        assert!(!compare(&mut cache, &p, nodes.last().unwrap(), &[]));
    }

    #[test]
    fn a_conflict_requires_evidence_from_the_enclosing_proof() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"let flag: Bool = axiom
let other: Bool = axiom
if not flag {
    not flag
    if flag {
        not flag
        other
        flag
    }
}
if not flag {
    if flag {
        not flag
    }
}"#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let goal = |line| {
            env.iter_goals()
                .find(|n| n.node().first_line() == line)
                .unwrap()
        };
        let mut cache = ReplayCache::new(&p);
        assert!(compare(&mut cache, &p, &goal(3), &[]));
        let repeated = goal(5);
        assert!(compare(&mut cache, &p, &repeated, &[]));
        for lines in [&["unbound"][..], &["false"], &["not flag", "other"]] {
            assert!(!compare(&mut cache, &p, &repeated, lines));
        }
        // An unrelated statement, a branch assumption, and a claim
        // from a sibling scope cannot bypass the inconsistency check.
        for line in [6, 7, 12] {
            assert!(!compare(&mut cache, &p, &goal(line), &[]));
        }
    }

    #[test]
    fn an_equality_rewrites_only_the_matching_enclosing_fact() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"type Elem: axiom
let x: Elem = axiom
let y: Elem = axiom
let z: Elem = axiom
let p: Elem -> Bool = axiom
let q: Elem -> Bool = axiom
if p(x) {
    if not p(y) {
        if x = y {
            p(y)
            q(y)
            p(z)
        }
        if y = x {
            p(y)
        }
    }
}
if q(x) {
    if not q(y) {
        if x = y {
            p(y)
        }
    }
}"#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let goal = |line| {
            env.iter_goals()
                .find(|n| n.node().first_line() == line)
                .unwrap()
        };
        let mut cache = ReplayCache::new(&p);
        for line in [9, 14] {
            let node = goal(line);
            assert!(compare(&mut cache, &p, &node, &[]));
            assert!(!compare(&mut cache, &p, &node, &["unbound"]));
        }
        for line in [10, 11, 21] {
            assert!(!compare(&mut cache, &p, &goal(line), &[]));
        }
    }

    #[test]
    fn cached_and_fresh_decisions_agree_across_sibling_branches() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"
            let a: Bool = axiom
            let b: Bool = axiom
            theorem want { true } by {
                if a {
                    a
                    a or b
                }
                if b {
                    a
                    b
                }
                if not a {
                    a
                }
            }
            theorem outside { a }
        "#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let mut cache = ReplayCache::new(&p);
        let nodes: Vec<_> = env.iter_goals().collect();
        assert!(nodes.len() >= 7);
        let mut saw_local = false;
        let mut accepted = false;
        let mut refused = false;
        for i in (0..nodes.len())
            .chain((0..nodes.len()).rev())
            .chain([0, 1, 3, 1, 4, 0, 2, 4, 1, 0])
        {
            for lines in [&[][..], &["false"], &["a"], &["b"]] {
                let result = compare(&mut cache, &p, &nodes[i], lines);
                if cache.local.is_some() {
                    saw_local = true;
                    accepted |= result;
                    refused |= !result;
                }
            }
        }
        assert!(saw_local && accepted && refused);
        assert!(!compare(&mut cache, &p, nodes.last().unwrap(), &[]));
        assert!(cache.local.is_none());
    }

    #[test]
    fn retaining_the_common_path_drops_sibling_assumptions() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            r#"let a: Bool = axiom
let b: Bool = axiom
let c: Bool = axiom
theorem want { true } by {
    if a {
        a
        if b {
            b
            a
        }
        if c {
            b
            c
        }
    }
}
theorem outside { a }
"#,
        );
        let id = p.expect_ok("main");
        let env = p.get_env_by_id(id).unwrap();
        let goal = |line| {
            env.iter_goals()
                .find(|n| n.node().first_line() == line)
                .unwrap()
        };
        let mut cache = ReplayCache::new(&p);
        assert!(compare(&mut cache, &p, &goal(5), &[]));
        let common = cache.local.as_ref().unwrap().nodes.clone();
        assert!(!common.is_empty());
        assert!(compare(&mut cache, &p, &goal(7), &[]));
        assert_eq!(cache.ancestor.as_ref().unwrap().nodes, common);
        assert!(compare(&mut cache, &p, &goal(8), &[]));
        let previous = cache.local.as_ref().unwrap().nodes.clone();
        let sibling = goal(11);
        assert!(!compare(&mut cache, &p, &sibling, &[]));
        let current = &cache.local.as_ref().unwrap().nodes;
        assert!(!current.starts_with(&previous));
        assert!(current.starts_with(&common));
        assert_eq!(cache.ancestor.as_ref().unwrap().nodes, common);
        assert!(!compare(&mut cache, &p, &sibling, &["b"]));
        assert!(compare(&mut cache, &p, &goal(12), &[]));
        assert!(!compare(&mut cache, &p, &goal(16), &[]));
        assert!(cache.ancestor.is_none());
    }
}
