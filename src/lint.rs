// Modified for Venticorn.
//! Report unused named imports using the elaborator’s resolved references.
use crate::{environment::Environment, module::ModuleRef, project::Project, token_map::TokenInfo};
use std::{collections::HashSet, fmt};
use tower_lsp::lsp_types::Position;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LintWarning {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub import_name: String,
    pub module_name: String,
}

impl fmt::Display for LintWarning {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}:{}: unused import '{}' from {}",
            self.path, self.line, self.column, self.import_name, self.module_name
        )
    }
}

/// Check just the selected modules, excluding dependencies.
pub fn lint_project_targets(project: &Project) -> Result<Vec<LintWarning>, String> {
    let targets: Vec<_> = project.lint_targets().cloned().collect();
    lint_targets(project, &targets)
}

pub fn lint_targets(project: &Project, targets: &[ModuleRef]) -> Result<Vec<LintWarning>, String> {
    let mut warnings = Vec::new();
    for target in targets {
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("could not load {target}"))?;
        let path = project.display_path(target);
        let facade = env.imports_only
            && project
                .path_from_module_ref(target)
                .is_some_and(|p| p.ends_with("default.ac"));
        check_scope(env, &path, facade, &mut warnings)?;
    }
    warnings.sort();
    warnings.dedup();
    Ok(warnings)
}

// Use the visible spelling for entities without a declaration key. Operator
// references resolve to constants whose defining name is independent of spelling.
#[derive(Hash, Eq, PartialEq)]
enum Key {
    Declaration(crate::module::ModuleId, crate::names::LocalName),
    Alias(String),
}
fn key(info: &TokenInfo) -> Key {
    match info.documentation_key() {
        Some((module, name)) => Key::Declaration(module, name.into_owned()),
        None => Key::Alias(info.text.clone()),
    }
}

fn check_scope(
    env: &Environment,
    path: &str,
    facade: bool,
    warnings: &mut Vec<LintWarning>,
) -> Result<HashSet<Key>, String> {
    let positions: std::collections::BTreeSet<Position> =
        env.imports.iter().map(|(p, _)| *p).collect();
    let mut used: HashSet<_> = env
        .token_map
        .iter()
        .filter(|(p, _)| !positions.contains(p))
        .map(|(_, info)| key(info))
        .collect();
    for block in env.nodes.iter().filter_map(|n| n.block()) {
        used.extend(check_scope(&block.env, path, false, warnings)?);
    }
    if !facade {
        for (pos, module) in &env.imports {
            let (_, info) = env
                .token_map
                .get(*pos)
                .ok_or_else(|| format!("missing import in {path} at line {}", pos.line + 1))?;
            if !used.contains(&key(info)) {
                warnings.push(LintWarning {
                    path: path.into(),
                    line: pos.line + 1,
                    column: pos.character + 1,
                    import_name: info.text.clone(),
                    module_name: module.clone(),
                });
            }
        }
    }
    Ok(used)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::Project;

    #[test]
    fn test_reports_unused_import() {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", "let bar: Bool = true\n");
        project.mock(
            "/mock/main.ac",
            "from foo import bar\n\ntheorem goal { true }\n",
        );
        project.try_add_target_by_name("main").unwrap();

        assert!(project.errors().is_empty());

        let warnings = lint_targets(&project, &[ModuleRef::named("main")]).unwrap();
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0].path, "main.ac");
        assert_eq!(warnings[0].line, 1);
        assert_eq!(warnings[0].column, 17);
        assert_eq!(warnings[0].import_name, "bar");
        assert_eq!(warnings[0].module_name, "foo");
    }

    #[test]
    fn test_import_used_in_child_block_is_not_reported() {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", "let bar: Bool = true\n");
        project.mock(
            "/mock/main.ac",
            "from foo import bar\n\nif true {\n    bar\n}\n",
        );
        project.try_add_target_by_name("main").unwrap();

        assert!(project.errors().is_empty());
        let warnings = lint_targets(&project, &[ModuleRef::named("main")]).unwrap();
        assert!(warnings.is_empty());
    }

    #[test]
    fn test_dependency_warnings_are_not_reported_for_non_targets() {
        let mut project = Project::new_mock();
        project.mock("/mock/base.ac", "let x: Bool = true\n");
        project.mock("/mock/foo.ac", "from base import x\nlet y: Bool = true\n");
        project.mock("/mock/main.ac", "from foo import y\nlet z: Bool = y\n");
        project.try_add_target_by_name("main").unwrap();

        assert!(project.errors().is_empty());
        let warnings = lint_targets(&project, &[ModuleRef::named("main")]).unwrap();
        assert!(warnings.is_empty());
    }

    #[test]
    fn test_default_module_allows_unused_top_level_reexport_import() {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", "let bar: Bool = true\n");
        project.mock("/mock/pkg/default.ac", "from foo import bar\n");
        project.try_add_target_by_name("pkg").unwrap();

        assert!(project.errors().is_empty());
        let warnings = lint_targets(&project, &[ModuleRef::named("pkg")]).unwrap();
        assert!(warnings.is_empty());
    }

    #[test]
    fn test_non_facade_default_module_still_flags_unused_import() {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", "let bar: Bool = true\n");
        project.mock(
            "/mock/pkg/default.ac",
            "from foo import bar\n\ntheorem goal { true }\n",
        );
        project.try_add_target_by_name("pkg").unwrap();

        assert!(project.errors().is_empty());
        let warnings = lint_targets(&project, &[ModuleRef::named("pkg")]).unwrap();
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0].path, "pkg/default.ac");
        assert_eq!(warnings[0].import_name, "bar");
    }

    #[test]
    fn test_default_module_still_flags_nested_unused_import() {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", "let bar: Bool = true\n");
        project.mock(
            "/mock/pkg/default.ac",
            "if true {\n    from foo import bar\n}\n",
        );
        project.try_add_target_by_name("pkg").unwrap();

        assert!(project.errors().is_empty());
        let warnings = lint_targets(&project, &[ModuleRef::named("pkg")]).unwrap();
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0].path, "pkg/default.ac");
        assert_eq!(warnings[0].import_name, "bar");
    }
}
