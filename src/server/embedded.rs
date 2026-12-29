//! Materialize the built-in fallback only when an editor needs it.
//! Keep real file paths for go-to-definition and never share mutable caches.
use std::{fs, io, path::PathBuf};

const FILES: &[(&str, &[u8])] = include!(concat!(env!("OUT_DIR"), "/library.rs"));

pub(super) struct Library(pub(super) PathBuf);
impl Library {
    pub(super) fn open() -> io::Result<Self> {
        let mut dir = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            dir.mode(0o700);
        }
        for attempt in 0..128 {
            let path = std::env::temp_dir().join(format!(
                "venticorn-library-{}-{attempt}",
                std::process::id()
            ));
            match dir.create(&path) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
            let library = Self(path);
            for (name, data) in FILES {
                fs::write(library.0.join(name), data)?;
            }
            return Ok(library);
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "no free library directory",
        ))
    }
}
impl Drop for Library {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn embedded_sources_are_complete_and_isolated() {
    let first = Library::open().unwrap();
    let second = Library::open().unwrap();
    assert_ne!(first.0, second.0);
    for (name, data) in FILES {
        assert_eq!(fs::read(first.0.join(name)).unwrap(), *data);
    }
    let old = first.0.clone();
    drop(first);
    assert!(!old.exists());
    assert!(second.0.join("nat.ac").is_file());
}
