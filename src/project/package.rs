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
        Theorem(d) => return Some((d.name()?.to_owned(), d.statement_string())),
        Structure(d) => &d.name_token,
        Inductive(d) => &d.name_token,
        Type(d) => &d.name_token,
        Attributes(d) => &d.name_token,
        Instance(d) => &d.type_name,
        Typeclass(d) => &d.typeclass_name,
        VariableSatisfy(d) if d.declarations.len() == 1 => d.declarations[0].token(),
        FunctionSatisfy(d) => &d.name_token,
        _ => return None,
    };
    Some((name.to_string(), s.declaration_text()))
}

impl Project {
    fn package_root<'a>(&self, path: &'a Path) -> Option<&'a Path> {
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

    pub(super) fn prepare_package_source(
        &self,
        path: &Path,
        source: &mut ParsedSource,
    ) -> elaboration::Result<()> {
        let interface =
            path.ends_with("interface.ac") && path.parent() != Some(self.src_dir.as_path());
        if !interface && !source.statements.iter().any(Statement::exported) {
            return Ok(());
        }
        let root = self.package_root(path);
        let mut names = HashSet::new();
        for s in &mut source.statements {
            if s.exported() && (interface || root.is_none()) {
                return Err(s.error("export is only allowed in package implementation files"));
            }
            if !interface && !s.exported() {
                continue;
            }
            if !s.exported()
                && matches!(
                    s.statement,
                    StatementInfo::Import(_)
                        | StatementInfo::DocComment(_)
                        | StatementInfo::Numerals(_)
                )
            {
                continue;
            }
            let (name, _) =
                signature(s).ok_or_else(|| s.error("expected a named package declaration"))?;
            if !names.insert(name) {
                return Err(s.error("duplicate package declaration"));
            }
            if interface && matches!(&s.statement, StatementInfo::Theorem(t) if t.body.is_some()) {
                return Err(s.error("interface theorems cannot have proof bodies"));
            }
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

    pub(super) fn add_package_targets(&mut self, module: &ModuleRef) -> Result<(), LoadError> {
        if !matches!(module, ModuleRef::Name(_)) {
            return Ok(());
        }
        let Some(path) = self.path_from_module_ref(module) else {
            return Ok(());
        };
        if !path.ends_with("interface.ac") || path.parent() == Some(self.src_dir.as_path()) {
            return Ok(());
        }
        let Some(root) = path.parent() else {
            return Ok(());
        };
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
                if implementation && !s.exported() {
                    continue;
                }
                if let Some((name, sig)) = signature(s) {
                    let target = if implementation {
                        &mut exports
                    } else {
                        &mut declarations
                    };
                    if target.insert(name.clone(), sig).is_some() {
                        return Err(LoadError(format!("duplicate export '{name}'")));
                    }
                }
            }
        }
        for (name, sig) in declarations {
            let provided = exports.remove(&name).ok_or_else(|| {
                LoadError(format!("missing export for interface declaration '{name}'"))
            })?;
            if sig != provided {
                return Err(LoadError(format!(
                    "export '{name}' does not match interface declaration"
                )));
            }
        }
        if let Some(name) = exports.keys().next() {
            return Err(LoadError(format!(
                "export '{name}' is not declared in interface.ac"
            )));
        }
        Ok(())
    }
}

#[test]
fn packages_reject_missing_and_mismatched_exports_on_every_build() {
    for implementation in [
        "",
        "export let flag: Bool = false",
        "export let extra: Bool = true",
    ] {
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
                message.contains("missing export") || message.contains("does not match interface"),
                "{message}"
            );
            let _ = project.try_add_target_by_name("pkg");
        }
        project.mock("/mock/pkg/internal.ac", "export let flag: Bool = true");
        project.try_add_target_by_name("pkg").unwrap();
        assert!(project.errors().is_empty());
    }
}
