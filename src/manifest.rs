//! An inventory of source files used to produce saved certificates.
//! A matching entry is never evidence that a proof is valid.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::Path;

// Covers the arrangement of saved proof obligations as well as the file inventory.
// Explicit universal applications require a reader that can verify their premise.
// Shared Boolean heads change the premises available to certificates.
// Explicit examples change which witness declarations a reader accepts.
// Binder-aware application decoding requires rechecking older proof text.
// Choice expressions require readers to validate the selected predicate.
// A direct disequality and a pointwise witness have different premises.
// Only explicit witness declarations can bind names in a certificate.
// Direct forwarders now share a normal form with the function they call.
// Compound facts now use the same checked definition in every build.
// A reader must recheck certificates when switching quantifier policies.
// Inline projections eliminate a private symbol from asserted pairs.
// Captured universals and compound guards no longer introduce a private predicate.
// Checked constructions no longer supply unconditional witnesses.
// Optional construction permits empty constrained structures.
// Checked constructor names are now canonical.
// Ordered dependent annotations and proof import scope must be rechecked.
// Empty-domain discharge and Boolean elimination now use scoped evidence.
// Local obligations and explicit implication grouping require fresh checks.
const VERSION: u32 = 35;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    version: u32,
    modules: BTreeMap<String, String>,
}

impl Default for Manifest {
    fn default() -> Self {
        Self {
            version: VERSION,
            modules: BTreeMap::new(),
        }
    }
}

impl Manifest {
    /// Version of the local certificate inventory, independent of the
    /// package version and of the source project format.
    pub fn current_version() -> u32 {
        VERSION
    }

    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, name: &str, hash: blake3::Hash) -> io::Result<()> {
        validate_name(name)?;
        self.modules
            .insert(name.to_owned(), hash.to_hex().to_string());
        Ok(())
    }

    pub fn contains(&self, name: &str) -> bool {
        self.modules.contains_key(name)
    }

    pub fn matches_entry(&self, name: &str, hash: blake3::Hash) -> bool {
        self.modules
            .get(name)
            .is_some_and(|stored| blake3::Hash::from_hex(stored).ok() == Some(hash))
    }

    /// Read an advisory inventory, treating a missing file as an empty one.
    pub fn load(directory: &Path) -> io::Result<Self> {
        let path = directory.join("manifest.json");
        let metadata = match path.symlink_metadata() {
            Ok(m) => m,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Self::new()),
            Err(e) => return Err(e),
        };
        if !metadata.is_file() || metadata.len() > 16 * 1024 * 1024 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid manifest file",
            ));
        }
        Self::from_bytes(&std::fs::read(path)?)
    }

    /// An unreadable or malformed current inventory is advisory. A future
    /// inventory protects every file in the store, including partial results.
    pub(crate) fn compatible(directory: &Path) -> io::Result<Self> {
        match Self::load(directory) {
            Err(error) if error.kind() == io::ErrorKind::Unsupported => Err(error),
            result => Ok(result.unwrap_or_default()),
        }
    }

    /// Publish the inventory beside this directory's certificates.
    pub fn save(&self, directory: &Path) -> io::Result<()> {
        let path = directory.join("manifest.json");
        if path.symlink_metadata().is_ok_and(|m| !m.is_file()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a manifest file",
            ));
        }
        let bytes = self.to_bytes()?;
        crate::certificate::write_atomic(&path, |w| w.write_all(&bytes))
    }

    pub fn from_bytes(bytes: &[u8]) -> io::Result<Self> {
        // A newer writer may add fields or change the module structure.
        // Check its version independently of our strict schema on parse errors.
        let parsed = serde_json::from_slice::<Self>(bytes);
        let version = match &parsed {
            Ok(v) => v.version,
            Err(_) => {
                #[derive(Deserialize)]
                struct Header {
                    version: u32,
                }
                serde_json::from_slice::<Header>(bytes).map_or(0, |h| h.version)
            }
        };
        if version > VERSION {
            return Err(io::Error::new(io::ErrorKind::Unsupported,
                format!("certificate manifest version {version} requires a newer Venticorn (supported through {VERSION}). Please update Venticorn.")));
        }
        let mut value = parsed?;
        if !(1..=VERSION).contains(&value.version) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "unsupported manifest version {} (supported versions 1 through {VERSION})",
                    value.version
                ),
            ));
        }
        for (name, hash) in &value.modules {
            validate_name(name)?;
            blake3::Hash::from_hex(hash)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid source hash"))?;
        }
        // Older inventories still describe source files. Every certificate
        // must independently match and replay against the current goals.
        if value.version < VERSION {
            value.modules.clear();
        }
        value.version = VERSION;
        Ok(value)
    }

    pub fn to_bytes(&self) -> io::Result<Vec<u8>> {
        let mut data = serde_json::to_vec_pretty(self)?;
        data.push(b'\n');
        Ok(data)
    }
}

fn validate_name(name: &str) -> io::Result<()> {
    for part in name.split('.') {
        crate::project::check_valid_module_part(part, name).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid module name in manifest",
            )
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn different_lowering_modes_cannot_share_skips() {
        let hash = blake3::hash(b"source");
        let mut other = Manifest::new();
        other.insert("sample", hash).unwrap();
        other.version = VERSION - 1;
        assert!(!Manifest::from_bytes(&other.to_bytes().unwrap())
            .unwrap()
            .matches_entry("sample", hash));
        other.version = VERSION + 1;
        assert!(Manifest::from_bytes(&other.to_bytes().unwrap()).is_err());
    }
    #[test]
    fn sorted_entries_round_trip_and_invalid_names_are_rejected() {
        let mut first = Manifest::new();
        let mut second = Manifest::new();
        let hash = blake3::hash(b"source");
        first.insert("z", hash).unwrap();
        first.insert("a.child", hash).unwrap();
        second.insert("a.child", hash).unwrap();
        second.insert("z", hash).unwrap();
        assert!(first.insert("a..x", hash).is_err());
        assert!(first.insert("../name", hash).is_err());
        let bytes = first.to_bytes().unwrap();
        assert_eq!(bytes, second.to_bytes().unwrap());
        assert_eq!(Manifest::from_bytes(&bytes).unwrap(), first);
        assert!(Manifest::from_bytes(br#"{"version":1,"modules":{"a":"xyz"}}"#).is_err());
    }
}

#[cfg(test)]
#[test]
fn replacing_a_module_invalidates_only_its_old_digest() {
    let mut m = Manifest::default();
    let a = blake3::hash(b"before");
    let b = blake3::hash(b"after");
    m.insert("a.b", a).unwrap();
    assert!(m.contains("a.b"));
    assert!(!m.contains("a"));
    assert!(!m.matches_entry("b", a));
    m.insert("a.b", b).unwrap();
    assert!(!m.matches_entry("a.b", a));
    assert!(m.matches_entry("a.b", b));
}

#[cfg(test)]
#[test]
fn loading_an_absent_inventory_does_not_create_build_products() {
    let dir = std::env::temp_dir().join(format!("venticorn_inventory_{}", std::process::id()));
    assert_eq!(Manifest::load(&dir).unwrap(), Manifest::new());
    assert!(!dir.exists());
    std::fs::create_dir(&dir).unwrap();
    let mut m = Manifest::new();
    m.insert("parent.child", blake3::hash(b"contents")).unwrap();
    m.save(&dir).unwrap();
    assert_eq!(Manifest::load(&dir).unwrap(), m);
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[cfg(test)]
#[test]
fn a_future_inventory_cannot_be_accepted_as_a_current_one() {
    let future = format!(r#"{{"version":{},"modules":{{}}}}"#, VERSION + 1);
    let err = Manifest::from_bytes(future.as_bytes()).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::Unsupported);
    assert!(err
        .to_string()
        .contains(&format!("version {}", VERSION + 1)));
    let newer = br#"{"future":true,"version":999,"modules":[]}"#;
    assert_eq!(
        Manifest::from_bytes(newer).unwrap_err().kind(),
        io::ErrorKind::Unsupported
    );
}

#[cfg(test)]
#[test]
fn upgrade_only_known_inventory_formats() {
    assert!(Manifest::from_bytes(br#"{"version":0,"modules":{}}"#).is_err());
    let old = Manifest::from_bytes(br#"{"version":1,"modules":{}}"#).unwrap();
    assert_eq!(old, Manifest::new());
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&old.to_bytes().unwrap()).unwrap()["version"],
        VERSION
    );
    let explicit = Manifest::from_bytes(br#"{"version":3,"modules":{}}"#);
    assert!(explicit.is_ok());
}

#[test]
fn a_prior_source_digest_cannot_skip_current_scope_checks() {
    let hash = blake3::hash(b"stable source");
    let mut m = Manifest::new();
    m.insert("stable", hash).unwrap();
    m.version = VERSION - 1;
    let upgraded = Manifest::from_bytes(&m.to_bytes().unwrap()).unwrap();
    assert!(!upgraded.matches_entry("stable", hash));
    assert_eq!(upgraded, Manifest::new());
}
