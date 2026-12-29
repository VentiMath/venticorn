// Modified for Venticorn.
//! Assign stable identities, resolve the prelude and load each module once.
//! Imports are elaborated in source order, including proof-local dependencies.
use super::*;

impl Project {
    /// Fix disk identities before following imports. The prelude has its own
    /// slot and unsaved or external files can still be appended on demand.
    pub(super) fn reserve_modules(&mut self, names: &[String]) -> Result<(), LoadError> {
        if self.modules.len() != FIRST_NORMAL.index() {
            return Ok(());
        }
        for name in names {
            if name == "prelude" {
                continue;
            }
            let id = ModuleId::from_index(self.modules.len())
                .ok_or_else(|| LoadError("too many modules in project".into()))?;
            let descriptor = ModuleRef::named(name);
            self.reserved.insert(descriptor.clone(), id);
            self.modules.push(ModuleRecord::anonymous());
            Arc::make_mut(&mut self.cache_modules).push(descriptor);
        }
        Ok(())
    }

    /// Register all source modules below the selected library, including exercises.
    pub fn add_src_targets(&mut self) -> Result<(), LoadError> {
        self.load_sources(1)
    }

    pub(crate) fn load_sources(&mut self, jobs: usize) -> Result<(), LoadError> {
        self.scanned_library = false;
        if !self.use_filesystem {
            return Err(LoadError("cannot scan an in-memory project".into()));
        }
        let names = self.source_modules()?;
        self.reserve_modules(&names)?;
        // Parse independent syntax concurrently. Keep module IDs, import
        // resolution, scope changes and error precedence on the caller.
        let width = jobs.clamp(1, 8);
        // An interface check loads every member. Share that work across chunks,
        // but never across scans, editor updates or separate target requests.
        let mut packages = HashSet::new();
        for chunk in names.chunks(width * 2) {
            if width > 1 && chunk.len() > 1 {
                self.prepare_sources(chunk, width);
            }
            let result = chunk.iter().try_for_each(|name| {
                self.try_add_target_in_scan(&ModuleRef::named(name), &mut packages)
                    .map_err(|e| LoadError(e.to_string()))
            });
            self.prepared_sources.clear();
            result?;
        }
        self.scanned_library = true;
        Ok(())
    }

    pub(super) fn prepare_sources(&mut self, names: &[String], width: usize) {
        let paths: Vec<_> = names
            .iter()
            .filter_map(|name| {
                let key = ModuleRef::named(name);
                if self.module_map.contains_key(&key) {
                    return None;
                }
                self.resolve_module_path(&key).ok()
            })
            .collect();
        let project: &Self = self;
        let ready = std::thread::scope(|scope| {
            let mut workers = vec![];
            for batch in paths.chunks(paths.len().div_ceil(width).max(1)) {
                workers.push(scope.spawn(move || {
                    batch
                        .iter()
                        .filter_map(|path| {
                            // Read failures go through the ordinary path, which
                            // attaches errors to the first importing declaration.
                            let text = project.read_file(path).ok()?;
                            let parsed = ParsedSource::parse(Token::scan(&text));
                            Some((path.clone(), (text, parsed)))
                        })
                        .collect::<Vec<_>>()
                }));
            }
            workers
                .into_iter()
                .flat_map(|w| w.join().expect("source parser failed"))
                .collect()
        });
        self.prepared_sources = ready;
    }

    // Treat a present prelude as an ordinary proof dependency. Its own
    // dependencies must load without inheriting the unfinished prelude.
    fn prelude(&mut self) -> elaboration::Result<Option<ModuleId>> {
        use crate::elaboration::ErrorSource;
        let descriptor = ModuleRef::named("prelude");
        if self
            .module_map
            .get(&descriptor)
            .is_some_and(|id| matches!(self.get_module_by_id(*id), Module::Loading))
        {
            return Ok(None);
        }
        let token = Token::empty();
        if !self.module_map.contains_key(&descriptor) {
            let path = self
                .resolve_module_path(&descriptor)
                .map_err(|e| token.error(&e.to_string()))?;
            if !self.open_files.contains_key(&path) && !(self.use_filesystem && path.is_file()) {
                return Ok(None);
            }
        }
        let id = self
            .load_module_by_ref(&descriptor)
            .map_err(|e| token.error(&format!("could not load prelude: {e:?}")))?;
        self.get_bindings(id)
            .ok_or_else(|| token.error("error in 'prelude' module"))?;
        Ok(Some(id))
    }

    // Loads a module from cache if possible, or else from the filesystem.
    // Module names are a .-separated list where each one must be [a-z_].
    // The last component can be a source file or a directory with a default.ac entry.
    // load returns an error if the module-loading process itself has an error.
    // For example, we might have an invalid name, the file might not exist, or this
    // might be a circular import.
    // If there is an error in the file, the load will return a module id, but the module
    // for the id will have an error.
    pub(super) fn load_module_by_ref(
        &mut self,
        module_ref: &ModuleRef,
    ) -> Result<ModuleId, ImportError> {
        if let Some(module_id) = self.module_map.get(&module_ref) {
            if let Module::Loading = self.get_module_by_id(*module_id) {
                return Err(ImportError::Circular(*module_id));
            }
            return Ok(*module_id);
        }

        let path = self.resolve_module_path(module_ref)?;
        let (text, prepared) = match self.prepared_sources.remove(&path) {
            Some((text, source)) => (text, Some(source)),
            None => (self.read_file(&path)?, None),
        };

        // Load first so the prelude may explicitly depend on this module
        // regardless of the order in which targets were discovered.
        let prelude = if module_ref.import_name() == Some("prelude") {
            Ok(None)
        } else {
            self.prelude()
        };
        if let Some(id) = self.module_map.get(module_ref) {
            return Ok(*id);
        }

        // A targeted build should still work when an unrelated directory
        // cannot be scanned. A requested whole-library scan reports the error.
        if self.use_filesystem
            && self.modules.len() == FIRST_NORMAL.index()
            && self.reserved.is_empty()
        {
            if let Ok(names) = self.source_modules() {
                self.reserve_modules(&names)?;
            }
        }
        // Give this module an id before parsing it, so that we can catch circular imports.
        let module_id = if let Some(id) = self.reserved.remove(module_ref) {
            self.modules[id.index()] = ModuleRecord::loading(module_ref.clone());
            id
        } else if module_ref.import_name() == Some("prelude") {
            let id = ModuleId::PRELUDE;
            self.modules[id.index()] = ModuleRecord::loading(module_ref.clone());
            Arc::make_mut(&mut self.cache_modules)[id.index()] = module_ref.clone();
            id
        } else {
            let id = ModuleId::from_index(self.modules.len())
                .ok_or_else(|| LoadError("too many modules in project".into()))?;
            self.modules.push(ModuleRecord::loading(module_ref.clone()));
            Arc::make_mut(&mut self.cache_modules).push(module_ref.clone());
            id
        };
        self.module_map.insert(module_ref.clone(), module_id);

        let mut env = Environment::new(module_id);
        let mut parsed = prepared.unwrap_or_else(|| ParsedSource::parse(Token::scan(&text)));
        // External draft files have no importable module identity. Only these
        // files are exempt, never modules that they happen to import.
        let draft = matches!(module_ref, ModuleRef::File(_)) && self.surface_files.contains(&path);
        let forbidden = parsed
            .axiom
            .as_ref()
            .filter(|_| self.reject_axioms && !draft);
        let module = if let Some(token) = forbidden {
            use crate::elaboration::ErrorSource;
            Module::Error(token.error("axiom keyword is not allowed in strict mode"))
        } else if let Err(e) = prelude.and_then(|id| {
            if let Some(id) = id {
                let owner = self.get_bindings(id).expect("loaded prelude");
                env.bindings.import_prelude(self, owner)?;
            }
            self.prepare_package_source(&path, &mut parsed)?;
            env.add_parsed(self, parsed)
        }) {
            Module::Error(e)
        } else {
            Module::Ok(env)
        };
        let fingerprint = if let Module::Ok(env) = &module {
            // Imports local to nested proofs also contribute transitive identity.
            env.proof_dependencies()
                .into_iter()
                .map(|id| {
                    Some((
                        &self.modules.get(id.index())?.descriptor,
                        self.get_hash(id)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()
                .map(|dependencies| {
                    let mut hasher = ModuleHasher::new(&text);
                    for (descriptor, fingerprint) in dependencies {
                        hasher.add_dependency(descriptor, fingerprint);
                    }
                    hasher.finish()
                })
        } else {
            None
        };
        self.modules[module_id.index()].finish_loading(module, fingerprint, text);

        Ok(module_id)
    }

    pub fn load_module_by_name(&mut self, module_name: &str) -> Result<ModuleId, ImportError> {
        let module_ref = ModuleRef::named(module_name);
        self.load_module_by_ref(&module_ref)
    }
}
