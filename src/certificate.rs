// Modified for Venticorn.
//! Portable proof lines for independent replay under the negated goal.
mod claim_codec;
use crate::binding_map::BindingMap;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Certificate {
    /// Display name only. Replay must always use the selected source context.
    pub goal: String,
    /// None is an unproved entry. Some(empty) still requires successful replay.
    pub proof: Option<Vec<String>>,
}
impl Certificate {
    /// Write the proof to a writer in flat format.
    /// Uses @P as a marker followed by the proof lines.
    /// If the proof is None, nothing is written.
    pub fn write_proof_to<W: Write>(&self, mut w: W) -> io::Result<()> {
        if let Some(proof_lines) = &self.proof {
            writeln!(w, "@P")?;
            for line in proof_lines {
                writeln!(w, "{}", line)?;
            }
        }
        Ok(())
    }

    /// Record the goal without claiming that it has been proved.
    pub fn placeholder(goal: String) -> Self {
        Self::new(goal, None)
    }

    /// A certificate can only be replayed against the selected goal. An
    /// empty proof is still a request for the checker to establish closure.
    pub(crate) fn lines_for(&self, goal: &str) -> Result<&[String], crate::checker::CheckError> {
        use crate::checker::CheckError;
        if self.goal != goal {
            return Err(CheckError::Unsupported("certificate goal mismatch".into()));
        }
        self.proof
            .as_deref()
            .ok_or_else(|| CheckError::Unproved("certificate has no proof".into()))
    }

    /// Extract lines without treating an absent proof as an empty proof.
    pub(crate) fn into_proof(self) -> Result<Vec<String>, crate::checker::CheckError> {
        self.proof
            .ok_or_else(|| crate::checker::CheckError::Unproved("certificate has no proof".into()))
    }

    /// A present proof still needs independent checking against its source.
    pub fn has_proof(&self) -> bool {
        self.proof.is_some()
    }

    pub fn new(goal: String, proof: Option<Vec<String>>) -> Self {
        Self { goal, proof }
    }
}

/// Certificates in file order. Repeated goal names are preserved.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CertificateStore {
    pub certs: Vec<Certificate>,
}

/// Compatibility name for a JSONL file in source order.
pub type CertificateSet = CertificateStore;

impl CertificateStore {
    /// Resolve a JSONL path to a named module beneath the certificate root.
    /// Nested directories correspond to import components.
    pub fn load_relative(root: &Path, path: &Path) -> Option<(crate::module::ModuleRef, Self)> {
        if !root.symlink_metadata().ok()?.is_dir() {
            return None;
        }
        let relative = path.strip_prefix(root).ok()?;
        if relative.extension()? != "jsonl" {
            return None;
        }
        let stem = relative.with_extension("");
        let mut name = Vec::new();
        for part in stem.components() {
            let std::path::Component::Normal(part) = part else {
                return None;
            };
            let text = part.to_str()?;
            crate::project::check_valid_module_part(text, text).ok()?;
            name.push(text);
        }
        let mut current = root.to_path_buf();
        for part in relative.components() {
            current.push(part);
            if current.symlink_metadata().ok()?.is_symlink() {
                return None;
            }
        }
        let metadata = current.symlink_metadata().ok()?;
        if !metadata.is_file() || metadata.len() > 16 * 1024 * 1024 {
            return None;
        }
        Some((
            crate::module::ModuleRef::Name(name.join(".")),
            Self::load(path).ok()?,
        ))
    }

    /// Move unmatched candidates in original file order. These entries
    /// still require checking before they can count as verified proofs.
    pub fn append(&mut self, worklist: CertificateWorklist) {
        let CertificateWorklist { store, remaining } = worklist;
        self.certs
            .extend(store.certs.into_iter().enumerate().filter_map(|(i, cert)| {
                remaining
                    .get(&cert.goal)
                    .is_some_and(|indices| indices.binary_search(&i).is_ok())
                    .then_some(cert)
            }));
    }

    /// Transfer ownership to a replay pass without duplicating proof strings.
    pub fn into_worklist(self) -> CertificateWorklist {
        CertificateWorklist::new(self)
    }

    /// Read one certificate per nonblank line. Parsing does not verify a proof.
    pub fn load(path: &Path) -> io::Result<Self> {
        let mut certs = Vec::new();
        for (i, line) in BufReader::new(File::open(path)?).lines().enumerate() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            let cert = serde_json::from_str(&line).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}:{}: {e}", path.display(), i + 1),
                )
            })?;
            certs.push(cert);
        }
        Ok(Self { certs })
    }

    /// Flush a complete JSONL file beside the destination before replacing it.
    pub fn save(&self, path: &Path) -> io::Result<()> {
        write_atomic(path, |writer| {
            for cert in &self.certs {
                serde_json::to_writer(&mut *writer, cert)?;
                writer.write_all(b"\n")?;
            }
            Ok(())
        })
    }
}

/// Keep the old output intact if encoding or flushing the new file fails.
pub(crate) fn write_atomic(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let parent = path.parent().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a build output filename",
        )
    })?;
    let (temp, file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let temp = parent.join(format!(".venticorn-cert-{}-{id}.tmp", std::process::id()));
        if temp == path {
            continue;
        }
        match File::options().create_new(true).write(true).open(&temp) {
            Ok(file) => break (temp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let result = (|| {
        let mut writer = BufWriter::new(file);
        write(&mut writer)?;
        writer.flush()?;
        drop(writer);
        fs::rename(&temp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result
}

/// One pass over a module's candidate proofs. Names are lookup hints only.
#[derive(Debug, Default)]
pub struct CertificateWorklist {
    store: CertificateStore,
    remaining: std::collections::HashMap<String, Vec<usize>>,
}

impl CertificateWorklist {
    pub fn new(store: CertificateStore) -> Self {
        let mut remaining = std::collections::HashMap::<String, Vec<usize>>::new();
        for (index, cert) in store.certs.iter().enumerate() {
            remaining.entry(cert.goal.clone()).or_default().push(index);
        }
        Self { store, remaining }
    }

    /// Count unmatched records, including placeholders and rejected duplicates.
    pub fn unused(&self) -> usize {
        self.remaining.values().map(Vec::len).sum()
    }

    /// Iterate without exposing consumed entries or reordering repeated names.
    pub fn iter_unused(&self) -> impl Iterator<Item = &Certificate> {
        (0..self.store.certs.len()).filter_map(|i| self.get_cert(i))
    }

    pub fn get_indexes(&self, goal: &str) -> &[usize] {
        self.remaining
            .get(goal)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    pub fn get_cert(&self, index: usize) -> Option<&Certificate> {
        let cert = self.store.certs.get(index)?;
        self.get_indexes(&cert.goal).binary_search(&index).ok()?;
        Some(cert)
    }

    /// Advance only the selected name when starting in the middle of a module.
    pub(crate) fn skip_occurrences(&mut self, goal: &str, count: usize) {
        if let Some(indices) = self.remaining.get_mut(goal) {
            indices.drain(..count.min(indices.len()));
        }
    }

    /// In verification-only mode a damaged occurrence is an error even if a
    /// later entry with the same display name has a proof.
    pub(crate) fn check_next<E>(
        &mut self,
        goal: &str,
        check: impl FnOnce(&Certificate) -> Result<(), E>,
    ) -> Result<Option<Certificate>, E> {
        let Some(&index) = self.get_indexes(goal).first() else {
            return Ok(None);
        };
        check(&self.store.certs[index])?;
        Ok(Some(self.take_index(goal, index)))
    }

    fn take_index(&mut self, goal: &str, index: usize) -> Certificate {
        self.remove(goal, index);
        std::mem::replace(
            &mut self.store.certs[index],
            Certificate::placeholder(String::new()),
        )
    }

    /// Try same-name proofs in order. Only an accepted entry leaves the queue.
    pub fn take_matching(
        &mut self,
        goal: &str,
        mut accepts: impl FnMut(&Certificate) -> bool,
    ) -> Option<Certificate> {
        let index = self.get_indexes(goal).iter().copied().find(|&i| {
            let candidate = &self.store.certs[i];
            candidate.has_proof() && accepts(candidate)
        })?;
        Some(self.take_index(goal, index))
    }

    /// Remove only the occurrence accepted for this goal.
    pub fn remove(&mut self, goal: &str, index: usize) -> bool {
        let Some(indices) = self.remaining.get_mut(goal) else {
            return false;
        };
        let Ok(position) = indices.binary_search(&index) else {
            return false;
        };
        indices.remove(position);
        if indices.is_empty() {
            self.remaining.remove(goal);
        }
        true
    }
}

#[cfg(test)]
mod tests;

/// A source-level explanation, emitted only after checking evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertificateStep {
    pub statement: String,
    pub reason: crate::checker::StepReason,
}

impl CertificateStep {
    pub(crate) fn from_evidence(
        clause: &crate::clause::Clause,
        reason: crate::checker::StepReason,
        symbols: &crate::kernel::kernel_context::KernelContext,
        bindings: &BindingMap,
    ) -> Self {
        let statement = symbols
            .clause_source(bindings, clause)
            .unwrap_or_else(|_| format!("{clause} (internal)"));
        Self { statement, reason }
    }
}
