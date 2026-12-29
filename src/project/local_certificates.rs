//! Storage for format 24 projects. The inventory identifies source versions.
//! A reader must still check each certificate against the loaded goal.
use super::*;
use crate::build_cache::CertificateCache;
use serde::{Deserialize, Serialize};
use std::io::Write;

#[derive(Default, Serialize, Deserialize)]
struct Inventory {
    #[serde(skip_serializing_if = "Option::is_none")]
    interface: Option<String>,
    #[serde(default)]
    implementation: BTreeMap<String, String>,
    #[serde(default)]
    dependencies: BTreeMap<String, String>,
}
impl Inventory {
    fn load(file: &Path) -> io::Result<Self> {
        match file.symlink_metadata() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Self::default()),
            Err(e) => Err(e),
            Ok(m) if !m.is_file() => Err(io::Error::other("expected a regular package manifest")),
            _ => Ok(serde_json::from_slice(&std::fs::read(file)?)?),
        }
    }
    fn store(&self, file: &Path) -> io::Result<()> {
        let bytes = serde_json::to_vec_pretty(self)?;
        if std::fs::read(file).is_ok_and(|old| old == bytes) {
            return Ok(());
        }
        crate::certificate::write_atomic(file, |w| w.write_all(&bytes))
    }
}
fn proof_dir(root: &Path) -> io::Result<PathBuf> {
    let dir = root.join("certs");
    match std::fs::create_dir(&dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && dir.symlink_metadata()?.is_dir() => {}
        Err(e) => return Err(e),
    }
    Ok(dir)
}
impl Project {
    pub(super) fn local_proof_location(&self, module: &ModuleRef) -> Option<(PathBuf, String)> {
        let source = self.path_from_module_ref(module)?;
        let dir = source.parent()?;
        let mut current = self.src_dir.clone();
        for part in dir.strip_prefix(&self.src_dir).ok()?.components() {
            let std::path::Component::Normal(part) = part else {
                return None;
            };
            current.push(part);
            if !current.symlink_metadata().ok()?.is_dir() {
                return None;
            }
        }
        Some((dir.join("certs"), source.file_stem()?.to_str()?.to_owned()))
    }

    // Compare public dependency digests separately from replay. A match
    // never skips certificate checks or establishes an implementation.
    pub(super) fn check_package_dependencies(&self) -> io::Result<()> {
        let mut expected: BTreeMap<PathBuf, BTreeMap<String, String>> = BTreeMap::new();
        for module in &self.targets {
            let ModuleRef::Name(_) = module else { continue };
            let Some(id) = self.module_map.get(module) else {
                continue;
            };
            let Some(_) = self.local_proof_location(module) else {
                return Err(io::Error::other("invalid package source"));
            };
            let source = self.path_from_module_ref(module).unwrap();
            let root = self.package_root(&source).unwrap_or(&self.src_dir);
            let dependencies = expected.entry(root.join("certs")).or_default();
            self.record_external_dependencies(root, *id, dependencies);
        }
        for (dir, required) in expected {
            if dir.symlink_metadata().is_ok_and(|info| !info.is_dir()) {
                return Err(io::Error::other("invalid certificate directory"));
            }
            let file = dir.join("manifest.json");
            let stored = Inventory::load(&file)?.dependencies;
            if (self.scanned_library && required.len() != stored.len())
                || required
                    .iter()
                    .any(|(name, digest)| stored.get(name) != Some(digest))
            {
                return Err(io::Error::other(format!("dependency hashes in package manifests are out of date at {}. Run venticorn verify to refresh them.",file.display())));
            }
        }
        Ok(())
    }
    fn record_external_dependencies(
        &self,
        package: &Path,
        id: ModuleId,
        dependencies: &mut BTreeMap<String, String>,
    ) {
        for dep in self.all_proof_dependencies(id) {
            let Some(path) = self.path_from_module_id(dep) else {
                continue;
            };
            if self.package_root(&path).unwrap_or(&self.src_dir) == package {
                continue;
            }
            if let (ModuleRef::Name(name), Some(digest)) = (
                &self.modules[dep.index()].descriptor,
                self.get_module_content_hash(dep),
            ) {
                dependencies.insert(name.clone(), digest.to_hex().to_string());
            }
        }
    }
    pub(super) fn save_local_proofs(
        &self,
        cache: &CertificateCache,
        hash: impl Fn(&ModuleRef) -> Option<blake3::Hash>,
    ) -> io::Result<()> {
        let mut inventories = BTreeMap::new();
        for module in &self.targets {
            let ModuleRef::Name(_) = module else { continue };
            let Some(digest) = hash(module) else { continue };
            let Some(store) = cache.get(module) else {
                continue;
            };
            let (root, key) = self
                .local_proof_location(module)
                .ok_or_else(|| io::Error::other("invalid package source"))?;
            let parent = root.parent().unwrap();
            let source = parent.join(format!("{key}.ac"));
            let package = self.package_root(&source).unwrap_or(&self.src_dir);
            let file = proof_dir(package)?.join("manifest.json");
            let inventory = match inventories.entry(file) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let mut prior = Inventory::load(e.key())?;
                    if self.scanned_library && self.open_files.is_empty() {
                        prior.dependencies.clear();
                    }
                    e.insert(prior)
                }
            };
            if key == "interface" && package != self.src_dir {
                inventory.interface = Some(digest.to_hex().to_string());
            } else {
                let relative = source
                    .strip_prefix(package)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/");
                inventory
                    .implementation
                    .insert(relative, digest.to_hex().to_string());
                let dir = proof_dir(parent)?;
                if CertificateCache::load_module(&dir, &ModuleRef::Name(key.clone())).as_ref()
                    != Some(store)
                {
                    CertificateCache::save_module(&dir, &key, store)?;
                }
            }
            self.record_external_dependencies(
                package,
                self.module_map[module],
                &mut inventory.dependencies,
            );
        }
        for (file, contents) in inventories {
            contents.store(&file)?;
        }
        Ok(())
    }
}
