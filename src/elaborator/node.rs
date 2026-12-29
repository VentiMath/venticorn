// Modified for Venticorn.
//! Scoped proof-tree nodes and traversal of their terminal obligations.
use crate::acorn_value::AcornValue;
use crate::block::Block;
use crate::environment::Environment;
use crate::fact::{DefinitionFact, Fact};
use crate::goal::Goal;
use crate::project::{ImportFilter, Project};
use crate::proof_step::Truthiness;
use crate::proposition::Proposition;
use crate::source::Source;
use std::{borrow::Cow, fmt, sync::Arc};

// Logically, the Environment is arranged like a tree structure.
// There are three types of nodes.
// 1. Structural nodes, that we can assume without proof
// 2. Plain claims, that we need to prove
// 3. Nodes with blocks, where we need to recurse into the block and prove those nodes.
pub struct Node {
    codegen_position: usize,
    // Captured before the declaration enters the enclosing scope.
    proof_scope: crate::proof_scope::ProofScope,
    kind: NodeKind,
}

// Private variants prevent constructing a node without its captured scope.
enum NodeKind {
    Structural(Fact),
    Claim(Arc<Proposition>),
    Block(Block, Option<Fact>),
}

impl fmt::Display for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            NodeKind::Structural(fact) => write!(f, "structural: {fact}"),
            NodeKind::Claim(prop) => write!(f, "claim: {prop}"),
            NodeKind::Block(_, Some(fact)) => write!(f, "block: {fact}"),
            NodeKind::Block(_, None) => f.write_str("block without an exported fact"),
        }
    }
}

impl Node {
    // The declaration's stored fact, preserving its source and effective role.
    pub fn get_fact(&self) -> Option<Fact> {
        match &self.kind {
            NodeKind::Structural(fact) => Some(fact.clone()),
            NodeKind::Claim(proposition) => Some(Fact::Proposition(proposition.clone())),
            NodeKind::Block(_, fact) => fact.clone(),
        }
    }

    pub(crate) fn get_fact_with_truthiness(&self, truthiness: Truthiness) -> Option<Fact> {
        self.get_fact().map(|fact| match fact {
            Fact::Proposition(proposition) => {
                if proposition.truthiness() == truthiness {
                    Fact::Proposition(proposition)
                } else {
                    Fact::new(Arc::unwrap_or_clone(proposition), truthiness)
                }
            }
            Fact::Definition(definition) => {
                Fact::Definition(definition.with_truthiness(truthiness))
            }
            relation @ (Fact::Instance(..) | Fact::Extends(..)) => relation,
        })
    }

    // Inspect the stored fact before cloning it. Only checked definitions can
    // affect atom identity when their source is absent from a premise list.
    pub(crate) fn supplies_alias(&self, scope: &crate::proof_scope::ProofScope) -> bool {
        match &self.kind {
            NodeKind::Structural(fact) | NodeKind::Block(_, Some(fact)) => {
                fact.normalization_alias(scope).is_some()
            }
            _ => false,
        }
    }

    pub fn is_structural(&self) -> bool {
        matches!(&self.kind, NodeKind::Structural(_))
    }

    pub fn get_block(&self) -> Option<&Block> {
        match &self.kind {
            NodeKind::Block(block, _) => Some(block),
            _ => None,
        }
    }

    // Compatibility accessor for a node's proof block.
    pub fn block(&self) -> Option<&Block> {
        self.get_block()
    }

    #[cfg(test)]
    pub(crate) fn block_mut(&mut self) -> Option<&mut Block> {
        match &mut self.kind {
            NodeKind::Block(block, _) => Some(block),
            _ => None,
        }
    }

    pub fn as_theorem(&self) -> Option<(&str, &AcornValue)> {
        let proposition = self.proposition()?;
        proposition
            .theorem_name()
            .map(|name| (name, &proposition.value))
    }

    pub fn importable(&self) -> bool {
        self.source().is_some_and(|source| source.importable)
    }

    // Stable premise identity, when this source has one.
    pub fn source_name(&self) -> Option<String> {
        self.source()?.name()
    }

    // Compatibility name for callers selecting a premise source.
    pub fn fact_name(&self) -> Option<String> {
        self.source_name()
    }

    pub fn proposition(&self) -> Option<&Proposition> {
        match &self.kind {
            NodeKind::Structural(fact) => fact.as_proposition(),
            NodeKind::Claim(proposition) => Some(proposition),
            NodeKind::Block(_, fact) => fact.as_ref().and_then(Fact::as_proposition),
        }
    }

    /// Zero-based opening line, including blocks that export no fact.
    pub fn first_line(&self) -> u32 {
        match &self.kind {
            NodeKind::Structural(fact) => fact.source().range.start.line,
            NodeKind::Claim(prop) => prop.source.range.start.line,
            NodeKind::Block(block, _) => block.env.first_line(),
        }
    }

    /// Inclusive closing line of a declaration or proof block.
    pub fn last_line(&self) -> u32 {
        match &self.kind {
            NodeKind::Structural(fact) => fact.source().range.end.line,
            NodeKind::Claim(prop) => prop.source.range.end.line,
            NodeKind::Block(block, _) => block.env.last_line(),
        }
    }

    pub fn source(&self) -> Option<&Source> {
        match &self.kind {
            NodeKind::Structural(fact) => Some(fact.source()),
            NodeKind::Claim(proposition) => Some(&proposition.source),
            NodeKind::Block(_, fact) => fact.as_ref().map(Fact::source),
        }
    }

    pub fn is_axiom(&self) -> bool {
        self.source().is_some_and(Source::is_axiom)
    }

    pub fn proof_scope(&self) -> &crate::proof_scope::ProofScope {
        &self.proof_scope
    }

    pub fn structural(project: &Project, env: &Environment, proposition: Proposition) -> Self {
        Self::from_parts(project, env, true, Some(Fact::from(proposition)), None)
    }

    /// A checked defining equation uses the same lexical capture as other structural facts.
    pub fn definition(project: &Project, env: &Environment, definition: DefinitionFact) -> Self {
        Self::from_parts(project, env, true, Some(Fact::Definition(definition)), None)
    }

    pub fn claim(project: &Project, env: &Environment, proposition: Proposition) -> Self {
        Self::from_parts(project, env, false, Some(Fact::from(proposition)), None)
    }

    pub fn new_block(
        project: &Project,
        env: &Environment,
        block: Block,
        proposition: Option<Proposition>,
    ) -> Self {
        Self::from_parts(
            project,
            env,
            false,
            proposition.map(Fact::from),
            Some(block),
        )
    }

    // Compatibility constructor; all paths share expansion and metadata capture.
    pub fn new(
        project: &Project,
        env: &Environment,
        structural: bool,
        proposition: Proposition,
        block: Option<Block>,
    ) -> Self {
        Self::from_parts(
            project,
            env,
            structural,
            Some(Fact::from(proposition)),
            block,
        )
    }

    pub(crate) fn extension(project: &Project, env: &Environment, fact: Fact) -> Self {
        assert!(matches!(fact, Fact::Extends(..)));
        Self::from_parts(project, env, true, Some(fact), None)
    }

    // Relation nodes share the same lexical metadata capture as propositions.
    pub fn instance(
        project: &Project,
        env: &Environment,
        block: Option<Block>,
        fact: Fact,
    ) -> Self {
        assert!(matches!(fact, Fact::Instance(..)));
        Self::from_parts(project, env, block.is_none(), Some(fact), block)
    }

    fn from_parts(
        _project: &Project,
        env: &Environment,
        structural: bool,
        fact: Option<Fact>,
        block: Option<Block>,
    ) -> Self {
        if structural {
            assert!(block.is_none());
        }
        let fact = fact.map(|fact| match fact {
            Fact::Proposition(proposition) => {
                let mut proposition = env
                    .bindings
                    .canonicalize_proposition(Arc::unwrap_or_clone(proposition));
                proposition.source.importable &= env.top_level;
                proposition.source.depth = env.depth;
                Fact::from(proposition)
            }
            Fact::Definition(definition) => definition.prepare(|proposition| {
                let mut proposition = env.bindings.canonicalize_proposition(proposition);
                proposition.source.importable &= env.top_level;
                proposition.source.depth = env.depth;
                proposition
            }),
            Fact::Extends(child, bases, mut source) => {
                source.importable &= env.top_level;
                source.depth = env.depth;
                Fact::Extends(child, bases, source)
            }
            Fact::Instance(data, class, mut source) => {
                source.importable &= env.top_level;
                source.depth = env.depth;
                Fact::Instance(data, class, source)
            }
        });
        Node {
            codegen_position: env.bindings.codegen_position(),
            proof_scope: env.bindings.proof_scope().clone(),
            kind: match (block, fact) {
                (Some(block), fact) => NodeKind::Block(block, fact),
                (None, Some(fact)) if structural => NodeKind::Structural(fact),
                (None, Some(Fact::Proposition(proposition))) => NodeKind::Claim(proposition),
                _ => unreachable!("plain claims require a proposition"),
            },
        }
    }

    // A block key selects advisory premises only. It never authorizes goal reuse.
    pub(crate) fn block_name(&self) -> Cow<'_, str> {
        if let Some(name) = self.get_block().and_then(|block| block.advisory_name()) {
            return Cow::Borrowed(name);
        }
        use crate::source::SourceType;
        let Some(source) = self.source() else {
            return Cow::Owned((self.first_line() + 1).to_string());
        };
        match &source.source_type {
            SourceType::Theorem(Some(name)) | SourceType::ConstantDefinition(_, name) => {
                Cow::Borrowed(name)
            }
            SourceType::TypeDefinition(name, member) => Cow::Owned(format!("{name}.{member}")),
            SourceType::Extends(name) => Cow::Owned(format!("{name}.extends")),
            SourceType::Instance(name, class) => Cow::Owned(format!("{name}.instance.{class}")),
            // Preserve the one-based identity of anonymous theorems, including
            // those whose proof block starts below the declaration.
            SourceType::Theorem(None) => Cow::Owned(source.user_visible_line().to_string()),
            _ => Cow::Owned((self.first_line() + 1).to_string()),
        }
    }

    // Goal traversal is postorder, so every subtree occupies a contiguous slice.
    pub(crate) fn num_goals(&self) -> usize {
        self.terminal_count()
            + self.get_block().map_or(0, |block| {
                block
                    .proof_nodes()
                    .iter()
                    .map(Node::num_goals)
                    .sum::<usize>()
            })
    }

    pub fn has_goal(&self) -> bool {
        self.terminal_count() != 0
    }

    pub fn terminal_count(&self) -> usize {
        if self.is_structural() {
            return 0;
        }
        self.get_block().map_or(1, |block| block.goals.len())
    }
}

// A NodeCursor points at a node. It is used to traverse the nodes in an environment.
#[derive(Clone)]
pub struct NodeCursor<'a> {
    // All the environments that surround this node.
    // (env, index) pairs tell you that the node env.nodes[index] to get to
    // the next environment.
    annotated_path: Vec<(&'a Environment, usize)>,
    terminal_index: usize,
}

impl fmt::Display for NodeCursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:?}", self.path())
    }
}

impl fmt::Debug for NodeCursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NodeCursor")
            .field("path", &self.path())
            .field("obligation", &self.terminal_index)
            .field("has_goal", &self.node().has_goal())
            .field("children", &self.num_children())
            .finish()
    }
}

impl<'a> NodeCursor<'a> {
    pub fn from_path(env: &'a Environment, path: &[usize]) -> Self {
        assert!(!path.is_empty());
        let mut iter = NodeCursor::new(env, path[0]);
        for &i in &path[1..] {
            iter.descend(i);
        }
        iter
    }

    // Only call this on a module level environment.
    // Returns None if there are no nodes in the environment.
    pub fn new(env: &'a Environment, index: usize) -> Self {
        assert!(env.top_level);
        assert!(env.nodes.len() > index);
        NodeCursor {
            annotated_path: vec![(env, index)],
            terminal_index: 0,
        }
    }

    // Recover a local implication by forward reasoning on statements
    // that precede the claim. No global contradiction or negated goal is
    // available here. A branch conflict can justify only its actual
    // consequences, never an arbitrary conclusion.
    fn has_local_implication(&self, goal: &AcornValue) -> bool {
        use crate::acorn_value::{AcornValue::*, BinaryOp::*};
        use std::collections::HashSet;
        let mut facts = HashSet::new();
        for (env, index) in &self.annotated_path {
            if env.top_level {
                continue;
            }
            for prior in &env.nodes[..*index] {
                match &prior.kind {
                    NodeKind::Structural(Fact::Proposition(p)) | NodeKind::Claim(p)
                        if !matches!(
                            p.source.source_type,
                            crate::source::SourceType::ConstantDefinition(..)
                                | crate::source::SourceType::NegatedGoal
                        ) =>
                    {
                        facts.insert(&p.value);
                    }
                    _ => {}
                }
            }
        }
        // Restrict this fallback to an explicitly stated implication.
        // Each step introduces only a subexpression of an earlier fact.
        let antecedents: Vec<_> = facts
            .iter()
            .filter_map(|&v| match v {
                Binary(Implies, left, right) if right.as_ref() == goal => Some(left.as_ref()),
                _ => None,
            })
            .collect();
        if antecedents.is_empty() {
            return false;
        }
        loop {
            if antecedents.iter().any(|&v| match v {
                Binary(And, a, b) => facts.contains(a.as_ref()) && facts.contains(b.as_ref()),
                _ => facts.contains(v),
            }) {
                return true;
            }
            let negatives: HashSet<_> = facts
                .iter()
                .filter_map(|&v| match v {
                    Not(x) => Some(x.as_ref()),
                    _ => None,
                })
                .collect();
            let mut more = vec![];
            for &v in &facts {
                match v {
                    Binary(Equals, a, b) if a.is_bool_type() => {
                        if facts.contains(a.as_ref()) {
                            more.push(b.as_ref());
                        }
                        if facts.contains(b.as_ref()) {
                            more.push(a.as_ref());
                        }
                    }
                    Binary(Or, a, b) => {
                        if negatives.contains(a.as_ref()) {
                            more.push(b.as_ref());
                        }
                        if negatives.contains(b.as_ref()) {
                            more.push(a.as_ref());
                        }
                    }
                    _ => {}
                }
            }
            let len = facts.len();
            facts.extend(more);
            if facts.len() == len {
                return false;
            }
        }
    }

    /// A claim established before entering this branch remains available.
    /// A branch equality can also rewrite an enclosing claim or assumption.
    /// This check never consults the graph containing the conflict.
    pub(crate) fn has_enclosing_evidence(&self) -> bool {
        use crate::acorn_value::BinaryOp;
        use crate::source::SourceType;
        let NodeKind::Claim(goal) = &self.node().kind else {
            return false;
        };
        let Some(((env, index), enclosing)) = self.annotated_path.split_last() else {
            return false;
        };
        let scope = self.node().proof_scope();
        let equality = env.nodes[..*index].iter().find_map(|node| {
            let prop = node.proposition()?;
            if node.proof_scope() != scope
                || !matches!(prop.source.source_type, SourceType::Premise)
            {
                return None;
            }
            let AcornValue::Binary(BinaryOp::Equals, left, right) = &prop.value else {
                return None;
            };
            match (&**left, &**right) {
                (AcornValue::Constant(a), AcornValue::Constant(b)) if a != b => Some((a, b)),
                _ => None,
            }
        });
        for (env, index) in enclosing.iter().rev() {
            if env.top_level {
                break;
            }
            for prior in env.nodes[..*index].iter().rev() {
                if prior.proof_scope() != scope {
                    continue;
                }
                let Some(prop) = prior.proposition() else {
                    continue;
                };
                let claim = matches!(prior.kind, NodeKind::Claim(_));
                if prop.value == goal.value {
                    if claim {
                        return true;
                    }
                    continue;
                }
                let Some((a, b)) = equality else { continue };
                if !claim && !matches!(prop.source.source_type, SourceType::Premise) {
                    continue;
                }
                // Compare both statements under the same local equality.
                // For example, R(a, b) and R(b, a) both become R(b, b).
                // Only closed constants are substituted, so this cannot
                // capture bound variables or introduce a new witness.
                let replace = |c: &crate::acorn_value::ConstantInstance, _| {
                    (c == a).then(|| AcornValue::Constant(b.clone()))
                };
                if prop.value.replace_constants(0, &replace)
                    == goal.value.replace_constants(0, &replace)
                {
                    return true;
                }
            }
        }
        self.has_local_implication(&goal.value)
    }

    pub fn env(&self) -> &'a Environment {
        self.annotated_path.last().unwrap().0
    }

    pub fn node(&self) -> &'a Node {
        let (env, index) = self.annotated_path.last().unwrap();
        &env.nodes[*index]
    }

    // Compatibility accessor for the selected node.
    pub fn current(&self) -> &'a Node {
        self.node()
    }

    pub(crate) fn module_position(&self) -> (&'a Environment, usize) {
        self.annotated_path[0]
    }

    pub(crate) fn root_node(&self) -> &Node {
        let (env, index) = self.annotated_path[0];
        &env.nodes[index]
    }

    // All nested goals contribute to the enclosing declaration's advice.
    pub(crate) fn top_block_name(&self) -> Cow<'_, str> {
        self.root_node().block_name()
    }

    // Can use this as an identifier for the iterator, to compare two of them
    pub fn path(&self) -> Vec<usize> {
        self.annotated_path.iter().map(|(_, i)| *i).collect()
    }

    /// A node needs traversal if it has a goal or contains child nodes.
    pub fn requires_verification(&self) -> bool {
        self.node().has_goal() || self.num_children() > 0
    }

    pub fn num_children(&self) -> usize {
        match self.node().get_block() {
            Some(b) => b.proof_nodes().len(),
            None => 0,
        }
    }

    // child_index must be less than num_children
    pub fn descend(&mut self, child_index: usize) {
        let new_env = match self.node().get_block() {
            Some(b) => &b.env,
            None => panic!("descend called on a node without a block"),
        };
        assert!(child_index < self.num_children());
        self.annotated_path.push((new_env, child_index));
        self.terminal_index = 0;
    }

    // Whether we can advance to the next sibling, keeping environment the same.
    pub fn has_next(&self) -> bool {
        let (env, index) = self.annotated_path.last().unwrap();
        index + 1 < env.nodes.len()
    }

    // Advances to the next sibling, keeping environment the same.
    pub fn next(&mut self) {
        let (env, index) = self.annotated_path.last_mut().unwrap();
        assert!(*index + 1 < env.nodes.len());
        *index += 1;
        self.terminal_index = 0;
    }

    pub fn can_ascend(&self) -> bool {
        self.annotated_path.len() > 1
    }

    pub fn ascend(&mut self) {
        assert!(self.can_ascend());
        self.annotated_path.pop();
        self.terminal_index = 0;
    }

    // The fact at the current node.
    pub fn get_fact(&self) -> Option<Fact> {
        let truthiness = if self.env().top_level {
            Truthiness::Factual
        } else {
            Truthiness::Hypothetical
        };
        self.node().get_fact_with_truthiness(truthiness)
    }

    // All facts that can be used to prove the current node.
    // This includes imported facts.
    pub fn usable_facts(&self, project: &Project) -> Vec<Fact> {
        self.usable_facts_filtered(project, None)
    }

    pub fn usable_facts_filtered(
        &self,
        project: &Project,
        filter: Option<&ImportFilter>,
    ) -> Vec<Fact> {
        self.facts_in_scope(project, self.goal_scope(), filter, true)
    }

    pub(crate) fn entry_scope(&self) -> &crate::proof_scope::ProofScope {
        self.node()
            .get_block()
            .map_or(self.node().proof_scope(), |b| b.entry_scope())
    }

    /// Blocks own an environment captured after the body. A statement can
    /// borrow its environment only if no later name or change of authority
    /// is visible. Adding witnesses detaches the borrowed map on first write.
    pub(crate) fn replay_bindings(&self) -> std::borrow::Cow<'_, crate::binding_map::BindingMap> {
        use std::borrow::Cow;
        if let Some(block) = self.node().get_block() {
            return Cow::Borrowed(&block.env.bindings);
        }
        let current = &self.env().bindings;
        if self.node().codegen_position == current.codegen_position()
            && self.goal_scope() == current.proof_scope()
        {
            return Cow::Borrowed(current);
        }
        Cow::Owned(self.bindings_for_codegen())
    }

    pub fn bindings_for_codegen(&self) -> crate::binding_map::BindingMap {
        match self.node().get_block() {
            Some(block) => block
                .env
                .bindings
                .for_codegen_at(block.env.bindings.codegen_position(), self.goal_scope()),
            None => self
                .env()
                .bindings
                .for_codegen_at(self.node().codegen_position, self.goal_scope()),
        }
    }

    pub fn goal_scope(&self) -> &crate::proof_scope::ProofScope {
        self.node()
            .get_block()
            .map_or(self.node().proof_scope(), |b| b.env.bindings.proof_scope())
    }

    pub(crate) fn local_nodes(&self, include_children: bool) -> Vec<(&Node, Truthiness)> {
        self.nodes_from_frame(0, include_children)
    }

    /// The replay cache has consumed frame zero through module_position().
    /// Include proof children in the same order as the uncached walk.
    pub(crate) fn replay_tail(&self) -> Vec<(&Node, Truthiness)> {
        self.nodes_from_frame(1, true)
    }

    fn nodes_from_frame(&self, first: usize, include_children: bool) -> Vec<(&Node, Truthiness)> {
        let mut nodes = vec![];
        for (env, index) in &self.annotated_path[first..] {
            let truthiness = if env.top_level {
                Truthiness::Factual
            } else {
                Truthiness::Hypothetical
            };
            nodes.extend(env.nodes[..*index].iter().map(|n| (n, truthiness)));
        }
        if include_children {
            if let Some(block) = self.node().get_block() {
                nodes.extend(
                    block
                        .proof_nodes()
                        .iter()
                        .map(|n| (n, Truthiness::Hypothetical)),
                );
            }
        }
        nodes
    }

    // A nullary theorem's label is not a premise for its own proof.
    // Induction may still use the defining equation of a predicate.
    pub(crate) fn is_goal_alias(&self, fact: &Fact) -> bool {
        let source = fact.source();
        if !matches!(&source.source_type,crate::source::SourceType::ConstantDefinition(v,_) if !v.get_type().is_functional())
        {
            return false;
        }
        let goal = self
            .node()
            .get_block()
            .and_then(|b| b.goals.get(self.terminal_index))
            .map(|g| &g.proposition.source)
            .or_else(|| self.node().source());
        goal.is_some_and(|g| g.module == source.module && g.range == source.range)
    }

    pub(crate) fn facts_in_scope(
        &self,
        project: &Project,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
        include_children: bool,
    ) -> Vec<Fact> {
        let mut facts = project.imported_facts_in_scope(scope, filter);
        facts.extend(self.local_facts(include_children));
        facts
    }

    // Omit only a prefix of the reversed run of ordinary sibling claims.
    // An intervening declaration or a change of lexical frame is a barrier.
    pub(crate) fn evaluation_facts(&self, skip: usize) -> Option<Vec<Fact>> {
        let (env, index) = *self.annotated_path.last()?;
        let siblings = if let Some(block) = self.node().get_block() {
            block.proof_nodes()
        } else {
            &env.nodes[..index]
        };
        let omitted = siblings.get(siblings.len().checked_sub(skip)?..)?;
        if !omitted.iter().all(|n|matches!(&n.kind,NodeKind::Claim(p) if matches!(p.source.source_type,crate::source::SourceType::Anonymous))){return None;}
        let mut nodes = self.local_nodes(true);
        nodes.truncate(nodes.len().checked_sub(skip)?);
        Some(
            nodes
                .into_iter()
                .filter_map(|(n, t)| n.get_fact_with_truthiness(t))
                .filter(|fact| !self.is_goal_alias(fact))
                .collect(),
        )
    }

    pub(crate) fn local_facts(&self, include_children: bool) -> impl Iterator<Item = Fact> + '_ {
        self.local_nodes(include_children)
            .into_iter()
            .filter_map(|(node, truthiness)| node.get_fact_with_truthiness(truthiness))
            .filter(|fact| !self.is_goal_alias(fact))
    }

    /// The lexical environment that owns the selected goal. Use
    /// bindings_for_codegen to restrict visibility to the insertion point.
    pub fn goal_env(&self) -> Result<&'a Environment, String> {
        if self.node().is_structural() {
            return Err("a structural node has no proof goal".into());
        }
        if let Some(block) = self.node().get_block() {
            if block.goals.is_empty() {
                return Err("block has no proof goal".into());
            }
            Ok(&block.env)
        } else if self.node().proposition().is_some() {
            Ok(self.env())
        } else {
            Err("node has no proof proposition".into())
        }
    }

    pub fn needs_proof_block(&self) -> bool {
        self.node().get_block().is_some_and(|b| b.needs_proof_block)
    }

    /// Insert before the closing line of a block, or above a standalone claim.
    pub fn proof_insertion_line(&self) -> Result<u32, String> {
        let env = self.goal_env()?;
        if self.node().get_block().is_some() {
            Ok(env.last_line())
        } else {
            Ok(self
                .node()
                .proposition()
                .ok_or("missing proof claim")?
                .source
                .range
                .start
                .line)
        }
    }

    /// Compatibility accessor for the current proof obligation.
    pub fn goal_context(&self) -> Result<Goal, String> {
        self.goal()
    }

    /// Resolve the current proof obligation in its lexical environment.
    pub fn goal(&self) -> Result<Goal, String> {
        let node = self.node();
        if node.is_structural() {
            return Err(format!(
                "node {} does not need a proof, so it has no goal context",
                self
            ));
        }

        let mut context = if let Some(block) = node.get_block() {
            let mut goal = block
                .goals
                .get(self.terminal_index)
                .cloned()
                .ok_or_else(|| format!("block at {} has no goal", self))?;
            // Policy is live even when the source, name and proposition have not changed.
            // A previously verified cache entry must never acquire a new scope.
            goal.proof_scope = block.env.bindings.proof_scope().clone();
            goal.inconsistency_okay = block.env.permits_contradiction();
            goal
        } else {
            let NodeKind::Claim(proposition) = &node.kind else {
                return Err(format!("node {} has no proposition", self));
            };
            Goal::shared_interior(self.env(), Arc::clone(proposition), &node.proof_scope)?
        };
        for (env, _) in &self.annotated_path {
            if !env.top_level {
                context.cache_last_line = context.cache_last_line.max(env.last_line());
            }
        }
        Ok(context)
    }

    /// Select each obligation at this path after its children. The index is
    /// local to the declaration, distinct from its position in the module.
    pub fn terminal_goals(&self) -> impl Iterator<Item = Self> + '_ {
        (0..self.node().terminal_count()).map(|i| self.at_terminal(i))
    }
    pub(crate) fn at_terminal(&self, terminal_index: usize) -> Self {
        Self {
            annotated_path: self.annotated_path.clone(),
            terminal_index,
        }
    }

    // Does a postorder traversal of everything with a goal, at and below this node
    pub fn find_goals(&mut self, output: &mut Vec<NodeCursor<'a>>) {
        for i in 0..self.num_children() {
            self.descend(i);
            self.find_goals(output);
            self.ascend();
        }
        output.extend(self.terminal_goals());
    }
}

#[test]
fn a_claim_shares_its_proposition_with_its_fact_and_goal() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let b: Bool = axiom\nif b {\n b or not b\n}",
    );
    let id = project.expect_ok("main");
    let cursor = project
        .get_env_by_id(id)
        .unwrap()
        .iter_goals()
        .next()
        .unwrap();
    let Some(Fact::Proposition(fact)) = cursor.node().get_fact() else {
        panic!("expected a claim")
    };
    assert!(Arc::ptr_eq(&fact, &cursor.goal().unwrap().proposition));
}
