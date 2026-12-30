//! Keep package entry points distinct from implementation modules.
//! Importers see declarations only. A package target checks all exports.
use super::*;
use crate::elaboration::ErrorSource;
use crate::statement::{Statement, StatementInfo};

fn signature(s: &Statement) -> Option<(String, String)> {
    use StatementInfo::*;
    let name = match &s.statement {
        Let(d) => &d.name_token,
        Define(d) => &d.name_token,
        Theorem(d) if !d.lemma => return Some((d.name()?.to_owned(), d.statement_string())),
        Structure(d) => &d.name_token,
        Inductive(d) => &d.name_token,
        Type(d) => &d.name_token,
        Attributes(d) => &d.name_token,
        Instance(d) => {
            return Some((
                format!("{}: {}", d.type_name.text(), d.typeclass),
                s.declaration_text(),
            ))
        }
        Typeclass(d) => &d.typeclass_name,
        FunctionSatisfy(d) => &d.name_token,
        _ => return None,
    };
    Some((name.to_string(), s.declaration_text()))
}

fn signatures(s: &Statement) -> Vec<(String, String)> {
    if let StatementInfo::Destructure(d) = &s.statement {
        let text = s.declaration_text();
        return d
            .args
            .iter()
            .map(|t| (t.text().to_owned(), text.clone()))
            .collect();
    }
    if let StatementInfo::VariableSatisfy(d) = &s.statement {
        let text = s.declaration_text();
        return d
            .declarations
            .iter()
            .map(|decl| (decl.token().text().to_owned(), text.clone()))
            .collect();
    }
    if let StatementInfo::Attributes(a) = &s.statement {
        let mut result = vec![];
        let header = s.declaration_text();
        let head = header
            .split_once('{')
            .map_or(header.as_str(), |(prefix, _)| prefix)
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        for member in &a.body.statements {
            for (name, text) in signatures(member) {
                result.push((
                    format!("{}.{name}", a.name_token.text()),
                    format!("{head} {{ {text} }}"),
                ));
            }
        }
        result
    } else {
        signature(s).into_iter().collect()
    }
}

impl Project {
    pub(super) fn package_root<'a>(&self, path: &'a Path) -> Option<&'a Path> {
        path.strip_prefix(&self.src_dir).ok()?;
        path.parent()?
            .ancestors()
            .take_while(|p| *p != self.src_dir)
            .find(|p| self.module_path_exists(&p.join("interface.ac")))
    }

    pub(crate) fn check_import_visibility(&self, from: ModuleId, name: &str) -> Result<(), String> {
        let Ok(path) = self.path_from_module_name(name) else {
            return Ok(());
        };
        let Some(root) = self.package_root(&path) else {
            return Ok(());
        };
        let importer = self.path_from_module_id(from);
        let interface = root.join("interface.ac");
        if path == interface {
            if importer.as_ref().is_some_and(|p| p.starts_with(root)) {
                return Err("an implementation cannot assume its own interface".into());
            }
            return Ok(());
        }
        if importer
            .as_ref()
            .is_some_and(|p| p.starts_with(root) && *p != interface)
        {
            return Ok(());
        }
        Err(format!("module '{name}' is private to its package"))
    }

    pub(super) fn is_interface(&self, module: &ModuleRef) -> bool {
        matches!(module, ModuleRef::Name(_))
            && self.path_from_module_ref(module).is_some_and(|path| {
                path.ends_with("interface.ac") && path.parent() != Some(self.src_dir.as_path())
            })
    }

    pub(super) fn prepare_package_source(
        &self,
        path: &Path,
        source: &mut ParsedSource,
    ) -> elaboration::Result<()> {
        let interface =
            path.ends_with("interface.ac") && path.parent() != Some(self.src_dir.as_path());
        if !interface {
            return Ok(());
        }
        let mut names = HashSet::new();
        for s in &mut source.statements {
            if matches!(
                s.statement,
                StatementInfo::Import(_)
                    | StatementInfo::DocComment(_)
                    | StatementInfo::Numerals(_)
            ) {
                continue;
            }
            if matches!(&s.statement,StatementInfo::Theorem(t) if t.axiomatic) {
                return Err(s.error("interface axioms are not allowed"));
            }
            if matches!(&s.statement, StatementInfo::Theorem(t) if t.lemma) {
                return Err(s.error("interface.ac cannot contain lemmas"));
            }
            match &s.statement {
                StatementInfo::Instance(i) if i.proof.is_some() => {
                    return Err(s.error("interface instances cannot have proof bodies"))
                }
                StatementInfo::Structure(i) if i.body.is_some() => {
                    return Err(s.error("interface structures cannot have proof bodies"))
                }
                StatementInfo::Attributes(a) => {
                    for member in &a.body.statements {
                        if !matches!(
                            member.statement,
                            StatementInfo::Let(_)
                                | StatementInfo::Define(_)
                                | StatementInfo::VariableSatisfy(_)
                                | StatementInfo::FunctionSatisfy(_)
                                | StatementInfo::DocComment(_)
                        ) {
                            return Err(member.error("only let, let ... satisfy, define, and doc comment statements are allowed in attributes bodies"));
                        }
                    }
                }
                _ => {}
            }
            let members = match &s.statement {
                StatementInfo::Attributes(a) => a.body.statements.as_slice(),
                _ => std::slice::from_ref(&*s),
            };
            for member in members {
                if matches!(&member.statement,StatementInfo::FunctionSatisfy(f) if f.body.is_some())
                    || matches!(&member.statement,StatementInfo::VariableSatisfy(f) if f.proof.is_some())
                {
                    return Err(
                        member.error("interface let-satisfy declarations cannot have proof bodies")
                    );
                }
            }
            let items = signatures(s);
            if items.is_empty() && !matches!(s.statement, StatementInfo::Attributes(_)) {
                return Err(s.error("expected a named package declaration"));
            }
            for (name, _) in items {
                if !names.insert(name) {
                    return Err(s.error("duplicate package declaration"));
                }
            }
            if matches!(&s.statement, StatementInfo::Theorem(t) if t.body.is_some()) {
                return Err(s.error("interface theorems cannot have proof bodies"));
            }
            if let StatementInfo::Theorem(t) = &mut s.statement {
                t.interface_declaration = true;
            }
        }
        if let Some(token) = &source.proof_marker {
            return Err(token.error("interfaces cannot contain by blocks"));
        }
        Ok(())
    }

    fn package_members(&self, root: &Path) -> Result<Vec<PathBuf>, LoadError> {
        let mut paths = std::collections::BTreeSet::new();
        if self.use_filesystem {
            for entry in WalkDir::new(root) {
                let entry = entry.map_err(|e| LoadError(e.to_string()))?;
                if entry.file_type().is_file() {
                    paths.insert(entry.into_path());
                }
            }
        }
        paths.extend(
            self.open_files
                .keys()
                .filter(|p| p.starts_with(root))
                .cloned(),
        );
        paths.remove(&root.join("interface.ac"));
        paths.retain(|p| p.extension().is_some_and(|x| x == "ac"));
        if paths.iter().any(|p| p.ends_with("interface.ac")) {
            return Err(LoadError("nested packages are not supported".into()));
        }
        Ok(paths.into_iter().collect())
    }

    pub(super) fn add_package_targets(
        &mut self,
        module: &ModuleRef,
        packages: &mut HashSet<PathBuf>,
    ) -> Result<(), LoadError> {
        if !matches!(module, ModuleRef::Name(_)) {
            return Ok(());
        }
        let Some(path) = self.path_from_module_ref(module) else {
            return Ok(());
        };
        let Some(root) = self.package_root(&path) else {
            return Ok(());
        };
        if packages.contains(root) {
            return Ok(());
        }
        let path = root.join("interface.ac");
        // When a member is selected, validate the public contract too.
        let root = path.parent().unwrap();
        let mut declarations = BTreeMap::new();
        let mut exports = BTreeMap::new();
        let mut members = self.package_members(root)?;
        members.push(path.clone());
        for p in members {
            let implementation = p != path;
            let key = self.module_ref_from_path(&p)?;
            let id = self
                .load_module_by_ref(&key)
                .map_err(|e| LoadError(e.to_string()))?;
            self.targets.insert(key);
            // Preserve the original error on the failed module.
            if matches!(self.get_module_by_id(id), Module::Error(_)) {
                return Ok(());
            }
            let text = self
                .module_source(id)
                .ok_or_else(|| LoadError(format!("cannot read {}", p.display())))?;
            let parsed = ParsedSource::parse(Token::scan(text));
            for s in &parsed.statements {
                for (name, sig) in signatures(s) {
                    if implementation {
                        let axiom =
                            matches!(&s.statement, StatementInfo::Theorem(t) if t.axiomatic);
                        exports
                            .entry(name)
                            .or_insert_with(Vec::new)
                            .push((sig, axiom));
                    } else {
                        declarations.insert(name, sig);
                    }
                }
            }
        }
        for (name, sig) in declarations {
            let Some(found) = exports.get(&name) else {
                return Err(LoadError(format!(
                    "missing implementation for interface declaration '{name}'"
                )));
            };
            let [(provided, axiom)] = found.as_slice() else {
                return Err(LoadError(format!(
                    "multiple implementations found for interface declaration '{name}'"
                )));
            };
            if *axiom {
                return Err(LoadError(format!(
                    "implementation theorem '{name}' cannot be an axiom"
                )));
            }
            if &sig != provided {
                return Err(LoadError(format!(
                    "implementation '{name}' does not match interface declaration"
                )));
            }
        }
        packages.insert(root.to_owned());
        Ok(())
    }
}

#[test]
fn packages_reject_missing_and_mismatched_exports_on_every_build() {
    for implementation in ["", "let flag: Bool = false", "let extra: Bool = true"] {
        let mut project = Project::new_mock();
        project.mock("/mock/pkg/interface.ac", "let flag: Bool = true");
        project.mock("/mock/pkg/internal.ac", implementation);
        // mock registers and reloads open files, so the package is already
        // an error target. Registering again must preserve the diagnostic.
        for _ in 0..2 {
            let errors = project.errors();
            assert_eq!(errors.len(), 1);
            let message = errors[0].1.to_string();
            assert!(
                message.contains("missing implementation")
                    || message.contains("does not match interface"),
                "{message}"
            );
            let _ = project.try_add_target_by_name("pkg");
        }
        project.mock("/mock/pkg/internal.ac", "let flag: Bool = true");
        project.try_add_target_by_name("pkg").unwrap();
        assert!(project.errors().is_empty());
    }
}
