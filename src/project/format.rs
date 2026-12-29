//! Source project compatibility and the local proof inventory use
//! independent versions. Never write a local inventory version to acorn.toml.
use super::*;
use std::io::Write;
use toml_edit::DocumentMut;

const FORMAT: u32 = 24;
const KEY: &str = "project_format_version";

impl Project {
    pub(super) fn uses_local_certificates(&self) -> bool {
        self.format_config().ok().flatten().is_some_and(|(_, doc)| {
            doc.get(KEY).and_then(|v| v.as_integer()) == Some(i64::from(FORMAT))
        })
    }
    pub(super) fn surface_directories(&self) -> Result<Vec<PathBuf>, LoadError> {
        let Some((path, doc)) = self.format_config().map_err(LoadError)? else {
            return Ok(vec![]);
        };
        let root = path.parent().unwrap();
        let Some(item) = doc
            .get("surface_check_dirs")
            .or_else(|| doc.get("check")?.get("surface_check_dirs"))
        else {
            return Ok(vec![root.join("pending")]);
        };
        let dirs = item
            .as_array()
            .ok_or_else(|| LoadError("surface_check_dirs must be an array of strings".into()))?;
        dirs.iter()
            .map(|item| {
                let s = item.as_str().filter(|s| !s.is_empty()).ok_or_else(|| {
                    LoadError("surface_check_dirs requires nonempty paths".into())
                })?;
                Ok(root.join(s))
            })
            .collect()
    }
    fn format_config(&self) -> Result<Option<(PathBuf, DocumentMut)>, String> {
        let root = if self.src_dir.ends_with("src") {
            self.src_dir.parent().unwrap_or(&self.src_dir)
        } else {
            &self.src_dir
        };
        let path = root.join("acorn.toml");
        let source = match std::fs::read_to_string(&path) {
            Ok(s) => s,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("cannot read {}: {e}", path.display())),
        };
        let doc = source
            .parse::<DocumentMut>()
            .map_err(|e| format!("invalid {}: {e}", path.display()))?;
        Ok(Some((path, doc)))
    }

    pub(crate) fn check_project_format(&self, writes: bool, upgrade: bool) -> Result<(), String> {
        let Some((path, doc)) = self.format_config()? else {
            return Ok(());
        };
        let version = if let Some(item) = doc.get(KEY) {
            item.as_integer()
                .and_then(|v| u32::try_from(v).ok())
                .ok_or_else(|| format!("{}: {KEY} must be a nonnegative integer", path.display()))?
        } else {
            // Old source projects recorded their format in build/manifest.json.
            let manifest = path.with_file_name("build").join("manifest.json");
            let Some(v) = std::fs::read(manifest)
                .ok()
                .and_then(|s| serde_json::from_slice::<serde_json::Value>(&s).ok())
                .and_then(|value| value.get("version")?.as_u64())
            else {
                return Ok(());
            };
            u32::try_from(v).map_err(|_| "unsupported project format".to_string())?
        };
        if version > FORMAT {
            return Err(format!(
                "project format {version} requires a newer reader (supported through {FORMAT})"
            ));
        }
        if version < FORMAT && writes && !upgrade {
            return Err(format!("project format {version} is older than {FORMAT}. Use --update-version to upgrade or --read-only to avoid writes"));
        }
        Ok(())
    }

    pub(crate) fn update_project_format(&self) -> Result<(), String> {
        self.check_project_format(true, true)?;
        let Some((path, mut doc)) = self.format_config()? else {
            return Err("no acorn.toml in this project".into());
        };
        if !path.symlink_metadata().is_ok_and(|m| m.is_file()) {
            return Err("expected a regular acorn.toml".into());
        }
        if doc.get(KEY).and_then(|v| v.as_integer()) == Some(i64::from(FORMAT)) {
            return Ok(());
        }
        let new = toml_edit::value(i64::from(FORMAT));
        if let Some(old) = doc.get_mut(KEY).and_then(|item| item.as_value_mut()) {
            let decor = old.decor().clone();
            *old = toml_edit::Value::from(i64::from(FORMAT));
            *old.decor_mut() = decor;
        } else {
            doc[KEY] = new;
        }
        crate::certificate::write_atomic(&path, |writer| {
            writer.write_all(doc.to_string().as_bytes())
        })
        .map_err(|e| format!("cannot update {}: {e}", path.display()))
    }
}
