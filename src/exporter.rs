//! Deterministic declaration export from the loaded source and its elaborated environment.
use crate::{
    acorn_value::AcornValue,
    certificate::write_atomic,
    checker::Checker,
    environment::Environment,
    expression::Declaration,
    module::{ModuleId, ModuleRef},
    persistent_cache::CachePolicy,
    project::{Project, ProjectConfig},
    statement::{Statement, StatementInfo as S},
    token::{Token, TokenIter},
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeSet, HashMap},
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[derive(clap::Args, Default)]
pub struct ExportOptions {
    /// Indent the index. Each declaration remains on one line.
    #[arg(long)]
    pub pretty: bool,
    /// Include typed identifiers from the statement and proof.
    #[arg(long)]
    pub type_annotations: bool,
    /// List constants used by the proof beyond the statement.
    #[arg(long)]
    pub proof_deps: bool,
    /// Include elaborated claims from the source proof.
    #[arg(long)]
    pub elaborated: bool,
    /// Include all optional declaration metadata.
    #[arg(long)]
    pub full: bool,
}

/// Read source and any available valid saved proofs without triggering proof search.
pub fn export(
    library: Option<&Path>,
    out: &Path,
    only: Option<&str>,
    options: ExportOptions,
) -> Result<(), String> {
    let mut project = Project::with_library(
        &std::env::current_dir().map_err(|e| e.to_string())?,
        library,
        ProjectConfig {
            cache_policy: CachePolicy::ReadOnly,
            use_certs: true,
            verify: false,
            check_hashes: false,
        },
    )
    .map_err(|e| e.to_string())?;
    if let Some(name) = only {
        project
            .try_add_target_by_name(name)
            .map_err(|e| e.to_string())?;
    } else {
        project.add_src_targets().map_err(|e| e.to_string())?;
    }
    if let Some((id, e)) = project.errors().first() {
        return Err(format!(
            "{}: {e}",
            project
                .path_from_module_id(*id)
                .unwrap_or_default()
                .display()
        ));
    }
    let modules: std::collections::BTreeMap<_, _> = project
        .iter_modules()
        .filter_map(|(key, id)| Some((key.import_name()?, id)))
        .collect();
    let owners: HashMap<_, _> = modules.iter().map(|(&name, &id)| (id, name)).collect();
    let mut index = Vec::new();
    let mut totals = [0usize; 6];
    let kinds = [
        "type",
        "typeclass",
        "instance",
        "definition",
        "theorem",
        "attributes",
    ];
    let selected = only.map(|_| project.target_names());
    for (name, id) in modules {
        if selected
            .as_ref()
            .is_some_and(|targets| !targets.iter().any(|s| s == name))
        {
            continue;
        }
        let env = project
            .get_env_by_id(id)
            .ok_or_else(|| format!("incomplete module {name}"))?;
        let source = project
            .module_source(id)
            .ok_or_else(|| format!("missing source for {name}"))?;
        let mut rows = Vec::new();
        let mut tokens = TokenIter::new(Token::scan(source));
        let mut declarations = Vec::new();
        while let Some(s) = Statement::parse(&mut tokens, false)
            .map_err(|e| e.to_string())?
            .0
        {
            declarations.push(s);
        }
        let mut proofs = HashMap::new();
        if let Some(work) = project.certificate_worklist(&ModuleRef::Name(name.into())) {
            for cursor in env.iter_goals() {
                let Some((key, _)) = cursor.node().as_theorem() else {
                    continue;
                };
                if let Some(lines) = work
                    .get_indexes(key)
                    .iter()
                    .filter_map(|i| work.get_cert(*i))
                    .find(|c| c.has_proof() && Checker::check_cert(&project, &cursor, c).is_ok())
                    .and_then(|c| c.proof.clone())
                {
                    proofs.insert(key.to_owned(), lines);
                }
            }
        }
        let context = Context {
            name,
            env,
            options: &options,
            owners: &owners,
            theorems: env
                .nodes
                .iter()
                .filter_map(|node| Some((node.as_theorem()?.0, node)))
                .collect(),
            proofs,
            lines: source.lines().collect(),
        };
        context.collect(&declarations, "", &mut rows);
        let mut counts = json!({"name":name});
        for (i, kind) in kinds.iter().enumerate() {
            let count = rows.iter().filter(|r| r["kind"] == *kind).count();
            totals[i] += count;
            counts[if *kind == "attributes" {
                kind.to_string()
            } else if i == 1 {
                "typeclasses".to_owned()
            } else {
                format!("{kind}s")
            }] = json!(count);
        }
        let imports: Vec<_> = env
            .bindings
            .direct_dependencies()
            .into_iter()
            .filter_map(|id| owners.get(&id).copied())
            .collect();
        let mut metadata = json!({"kind":"module", "name":name, "imports":imports});
        if let Some(ty) = env.bindings.default_numerals() {
            metadata["numerals"] = json!(ty.name);
        }
        let path = module_path(out, name)?;
        write_atomic(&path, |w| {
            for row in std::iter::once(&metadata).chain(&rows) {
                serde_json::to_writer(&mut *w, row)?;
                w.write_all(b"\n")?;
            }
            Ok(())
        })
        .map_err(|e| format!("{}: {e}", path.display()))?;
        index.push(counts);
    }
    if index.is_empty() {
        return Err("no modules selected for export".into());
    }
    let summary = json!({
        "modules": index,
        "total_types": totals[0],
        "total_typeclasses": totals[1],
        "total_instances": totals[2],
        "total_definitions": totals[3],
        "total_theorems": totals[4],
        "total_attributes": totals[5]
    });
    write_atomic(&out.join("index.json"), |w| {
        if options.pretty {
            serde_json::to_writer_pretty(&mut *w, &summary)?;
        } else {
            serde_json::to_writer(&mut *w, &summary)?;
        }
        w.write_all(b"\n")
    })
    .map_err(|e| e.to_string())
}

fn module_path(out: &Path, name: &str) -> Result<PathBuf, String> {
    let mut path = out.to_owned();
    let mut parts = name.split('.').peekable();
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    while let Some(part) = parts.next() {
        crate::project::check_valid_module_part(part, name).map_err(|e| e.to_string())?;
        path.push(part);
        if parts.peek().is_some() {
            if path.is_symlink() {
                return Err(format!("refusing a symlink in the export path for {name}"));
            }
            fs::create_dir_all(&path).map_err(|e| e.to_string())?;
        }
    }
    path.set_extension("jsonl");
    Ok(path)
}

struct Context<'a> {
    name: &'a str,
    options: &'a ExportOptions,
    env: &'a Environment,
    theorems: HashMap<&'a str, &'a crate::node::Node>,
    owners: &'a HashMap<ModuleId, &'a str>,
    proofs: HashMap<String, Vec<String>>,
    lines: Vec<&'a str>,
}

impl Context<'_> {
    fn dependencies(&self, value: Option<&AcornValue>) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        if let Some(v) = value {
            v.for_each_constant(&mut |c| {
                if !c.name.is_internal() {
                    if let Some(module) = self.owners.get(&c.name.module_id) {
                        names.insert(format!("{module}.{}", c.name.local_name));
                    }
                }
            });
        }
        names
    }

    fn annotate(
        &self,
        row: &mut Value,
        node: &crate::node::Node,
        params: &[Value],
        statement: &BTreeSet<String>,
    ) {
        let options = self.options;
        let annotations = options.type_annotations || options.full;
        let dependencies = options.proof_deps || options.full;
        let elaborated = options.elaborated || options.full;
        if !(annotations || dependencies || elaborated) {
            return;
        }
        let names: Vec<_> = params.iter().filter_map(|p| p["name"].as_str()).collect();
        if annotations {
            let mut ids = Identifiers::default();
            if let Some((_, claim)) = node.as_theorem() {
                self.identifiers(&mut ids, claim, &names, false);
            }
            row["statement_annotations"] = json!(ids.into_values().collect::<Vec<_>>());
        }
        let Some(block) = node.get_block() else {
            return;
        };
        let mut ids = Identifiers::default();
        let mut deps = BTreeSet::new();
        let mut lines = Vec::new();
        walk_proof(block, &mut |value, env| {
            if annotations {
                self.identifiers(&mut ids, value, &names, true);
            }
            if dependencies {
                value.for_each_constant(&mut |c| {
                    if c.name.is_internal() {
                        return;
                    }
                    let Some(&owner) = self.owners.get(&c.name.module_id) else {
                        return;
                    };
                    let local = c.name.local_name.to_string();
                    if owner == self.name
                        && (names.contains(&local.as_str())
                            || row["name"] == local
                            || !self.env.bindings.has_constant_name(&local))
                    {
                        return;
                    }
                    let qualified = format!("{owner}.{local}");
                    if !statement.contains(&qualified) {
                        deps.insert(qualified);
                    }
                });
            }
            if elaborated {
                lines.push(
                    env.bindings
                        .value_to_code(value)
                        .unwrap_or_else(|_| value.to_string()),
                );
            }
        });
        if annotations {
            row["proof_annotations"] = json!(ids.into_values().collect::<Vec<_>>());
        }
        if dependencies {
            self.add_citations(block, statement, &mut deps);
            row["proof_dependencies"] = json!(deps);
        }
        if elaborated {
            row["elaborated_proof"] = json!(lines);
        }
    }

    fn add_citations(
        &self,
        block: &crate::block::Block,
        statement: &BTreeSet<String>,
        deps: &mut BTreeSet<String>,
    ) {
        for name in block.env.cited_theorems() {
            if let Some(owner) = self.owners.get(&name.module_id) {
                let full = format!("{owner}.{}", name.local_name);
                if !statement.contains(&full) {
                    deps.insert(full);
                }
            }
        }
        for child in block
            .proof_nodes()
            .iter()
            .filter_map(crate::node::Node::block)
        {
            self.add_citations(child, statement, deps);
        }
    }

    fn identifiers(
        &self,
        ids: &mut Identifiers,
        value: &AcornValue,
        names: &[&str],
        in_proof: bool,
    ) {
        value.visit_until(&mut |v| {
            let (kind, name, full, ty) = match v {
                AcornValue::Constant(c) if !c.name.is_internal() => {
                    let name = c.name.local_name.to_string();
                    let full = self
                        .owners
                        .get(&c.name.module_id)
                        .map(|m| format!("{m}.{name}"))
                        .unwrap_or_default();
                    let local = self.owners.get(&c.name.module_id).copied() == Some(self.name);
                    if in_proof && local && names.contains(&name.as_str()) {
                        (
                            "parameter",
                            name,
                            String::new(),
                            c.instance_type.to_string(),
                        )
                    } else if in_proof && local && !self.env.bindings.has_constant_name(&name) {
                        ("variable", name, String::new(), c.instance_type.to_string())
                    } else {
                        ("constant", name, full, c.instance_type.to_string())
                    }
                }
                AcornValue::Variable(i, t) => {
                    let name = (!in_proof)
                        .then(|| names.get(*i as usize))
                        .flatten()
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| format!("x{i}"));
                    ("variable", name, String::new(), t.to_string())
                }
                _ => return false,
            };
            ids.entry((full.clone(), name.clone(), ty.clone()))
                .or_insert_with(|| {
                    json!({
                        "name":name,"full_name":full,"id_type":ty,"kind":kind
                    })
                });
            false
        });
    }

    // Tokens and source lines use byte offsets. Preserve indentation, comments
    // and proof text without scanning for braces inside the declaration.
    fn source_block(&self, first: &Token, last: &Token) -> String {
        let start = first.line_number as usize;
        let end = last.line_number as usize;
        let mut lines = self.lines[start..=end].to_vec();
        lines[end - start] = &lines[end - start][..(last.start + last.len) as usize];
        lines[0] = &lines[0][first.start as usize..];
        lines.join("\n").trim_end().to_owned()
    }

    fn collect(&self, statements: &[Statement], prefix: &str, rows: &mut Vec<Value>) {
        let mut docs = Vec::new();
        let mut first_doc = None;
        for s in statements {
            let line = s.first_token.line_number + 1;
            if let S::DocComment(text) = &s.statement {
                first_doc.get_or_insert(&s.first_token);
                docs.push(text.as_str());
                continue;
            }
            let first = first_doc.take().unwrap_or(&s.first_token);
            let block = || {
                let source = self.source_block(first, &s.last_token);
                match self.env.bindings.default_numerals() {
                    Some(ty) => qualify_numerals(&source, &ty.name),
                    None => source,
                }
            };
            let definition = |token: &Token, body: String| {
                let name = format!("{prefix}{}", token.text());
                let sig = self
                    .env
                    .bindings
                    .get_type_for_constant_name(&name)
                    .map(|ty| ty.to_string());
                json!({
                    "kind": "definition",
                    "name": name,
                    "qualified_name": format!("{}.{name}",self.name),
                    "type_signature": sig,
                    "definition_body": body
                })
            };
            let mut record = match &s.statement {
                S::Type(t) => {
                    json!({
                        "kind": "type",
                        "name": t.name_token.text(),
                        "attributes": [],
                        "definition_string": t.type_expr.to_string(),
                        "type_params": []
                    })
                }
                S::Inductive(t) => {
                    json!({
                        "kind": "type",
                        "name": t.name_token.text(),
                        "type_params": t.type_params.iter().map(ToString::to_string).collect::<Vec<_>>(),
                        "attributes": t.constructors.iter().map(|c|c.0.text()).collect::<Vec<_>>(),
                        "definition_string": s.to_string()
                    })
                }
                S::Structure(t) => {
                    json!({
                        "kind": "type",
                        "name": t.name_token.text(),
                        "type_params": t.type_params.iter().map(ToString::to_string).collect::<Vec<_>>(),
                        "attributes": t.fields.iter().map(|f|f.0.text()).collect::<Vec<_>>(),
                        "definition_string": s.to_string()
                    })
                }
                S::Typeclass(t) => {
                    let attrs: Vec<_> = t
                        .constants
                        .iter()
                        .map(|(n, ty)| (n.text(), Some(ty.to_string())))
                        .chain(t.conditions.iter().map(|c| (c.name.text(), None)))
                        .map(|(key, sig)| {
                            let docs: Vec<_> = t
                                .member_docs
                                .get(key)
                                .into_iter()
                                .flat_map(|s| s.lines())
                                .collect();
                            json!({"name":key,"type_signature":sig,"doc_comments":docs})
                        })
                        .collect();
                    json!({
                        "kind": "typeclass",
                        "name": t.typeclass_name.text(),
                        "attributes": attrs,
                        "extends": t.extends.iter().map(ToString::to_string).collect::<Vec<_>>()
                    })
                }
                S::Instance(t) => {
                    json!({"kind":"instance","type_name":t.type_name.text(),"typeclass":t.typeclass.to_string()})
                }
                S::Attributes(t) => {
                    let type_name = match &t.instance_name {
                        Some(var) => format!("{}: {}", var.text(), t.name_token.text()),
                        None => t.name_token.text().to_owned(),
                    };
                    rows.push(
                        json!({"kind":"attributes","type_name":type_name,"line":line,
                        "doc_comments":docs,"source_block":block()}),
                    );
                    self.collect(
                        &t.body.statements,
                        &format!("{}.", t.name_token.text()),
                        rows,
                    );
                    docs.clear();
                    continue;
                }
                S::Define(t) => definition(&t.name_token, t.return_value.to_string()),
                S::Let(t) => definition(&t.name_token, t.value.to_string()),
                S::FunctionSatisfy(t) => definition(&t.name_token, t.condition.to_string()),
                S::VariableSatisfy(t) => {
                    for d in &t.declarations {
                        let mut r = definition(d.token(), t.condition.to_string());
                        r["line"] = json!(line);
                        r["doc_comments"] = json!(docs);
                        rows.push(r);
                    }
                    docs.clear();
                    continue;
                }
                S::Theorem(t) => {
                    let name = t
                        .name_token
                        .as_ref()
                        .map(|n| format!("{prefix}{}", n.text()))
                        .unwrap_or_else(|| format!("anonymous_{line}"));
                    let params: Vec<_> = t
                        .args
                        .iter()
                        .map(|d| {
                            let ty = match d {
                                Declaration::Typed(_, expr) => expr.to_string(),
                                Declaration::SelfToken(_) => {
                                    prefix.trim_end_matches('.').to_owned()
                                }
                            };
                            json!({"name": d.token().text(), "type": ty})
                        })
                        .collect();
                    let source_proof = t.body.as_ref().map(|body| {
                        let a = body.left_brace.start_pos();
                        let b = body.right_brace.start_pos();
                        let mut lines = Vec::new();
                        for k in a.line..=b.line {
                            let text = self.lines[k as usize];
                            let start = if k == a.line {
                                body.left_brace.end_pos().character as usize
                            } else {
                                0
                            };
                            let end = if k == b.line {
                                b.character as usize
                            } else {
                                usize::MAX
                            };
                            let mut col = 0;
                            let fragment: String = text
                                .chars()
                                .filter(|c| {
                                    let keep = col >= start && col < end;
                                    col += c.len_utf16();
                                    keep
                                })
                                .collect();
                            lines.push(fragment);
                        }
                        lines.join("\n").trim().to_owned()
                    });
                    let node = self.theorems.get(name.as_str()).copied();
                    let value = node.and_then(|n| n.as_theorem()).map(|(_, v)| v);
                    let deps = self.dependencies(value);
                    let mut row = json!({
                        "kind": "theorem",
                        "name": name,
                        "qualified_name": format!("{}.{name}",self.name),
                        "params": params,
                        "statement": t.claim.to_string(),
                        "is_axiom": t.axiomatic,
                        "proof": self.proofs.get(&name),
                        "source_proof": source_proof,
                        "dependencies": deps
                    });
                    if let Some(node) = node {
                        self.annotate(&mut row, node, &params, &deps);
                    }
                    row
                }
                _ => {
                    docs.clear();
                    continue;
                }
            };
            record["line"] = json!(line);
            record["doc_comments"] = json!(docs);
            if prefix.is_empty() {
                record["source_block"] = json!(block());
            }
            docs.clear();
            rows.push(record);
        }
    }
}

// An overloaded identifier can have several instantiated types.
type Identifiers = std::collections::BTreeMap<(String, String, String), Value>;

fn walk_proof(block: &crate::block::Block, visit: &mut impl FnMut(&AcornValue, &Environment)) {
    for node in block.proof_nodes() {
        if let Some(inner) = node.get_block() {
            walk_proof(inner, visit);
        }
        if let Some(prop) = node.proposition() {
            visit(&prop.value, &block.env);
        }
    }
}

// Qualify numeric values for use outside the declaring module. Rely on the
// lexer so identifiers, comments and multibyte characters retain their spelling.
fn qualify_numerals(source: &str, ty: &str) -> String {
    use crate::token::TokenType::*;
    let mut lines: Vec<_> = source.lines().map(str::to_owned).collect();
    let mut previous = None;
    let mut places = Vec::new();
    for token in Token::scan(source) {
        if token.token_type == Numeral && !matches!(previous, Some(Dot | Let | Define)) {
            places.push((token.line_number as usize, token.start as usize));
        }
        if token.token_type != NewLine {
            previous = Some(token.token_type);
        }
    }
    let prefix = format!("{ty}.");
    for (line, offset) in places.into_iter().rev() {
        lines[line].insert_str(offset, &prefix);
    }
    lines.join("\n")
}

#[test]
fn qualify_only_numeric_values() {
    let text = "/// 2\nlet 2: Nat = Nat.1.suc\nlet x2 = f(0, 12) // 3";
    assert_eq!(
        qualify_numerals(text, "Nat"),
        "/// 2\nlet 2: Nat = Nat.1.suc\nlet x2 = f(Nat.0, Nat.12) // 3"
    );
}
