// Modified for Venticorn.
//! Assign stable identities, resolve the prelude and load each module once.
//! Imports are elaborated in source order, including proof-local dependencies.
use super::*;

impl Project {
    /// Fix disk identities before following imports. The prelude has its own
    /// slot and unsaved or external files can still be appended on demand.
    fn reserve_modules(&mut self, names: &[String]) -> Result<(), LoadError> {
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
        self.scanned_library = false;
        if !self.use_filesystem {
            return Err(LoadError("cannot scan an in-memory project".into()));
        }
        let names = self.source_modules()?;
        self.reserve_modules(&names)?;
        for name in names {
            self.try_add_target_by_name(&name)
                .map_err(|e| LoadError(e.to_string()))?;
        }
        self.scanned_library = true;
        Ok(())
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
        let text = self.read_file(&path)?;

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
        let tokens = Token::scan(&text);
        // Enforce the source policy before admitting cached evidence. The
        // lexer distinguishes a keyword from comments and identifiers.
        let forbidden = if self.reject_axioms {
            tokens.iter().find(|t| t.token_type == TokenType::Axiom)
        } else {
            None
        };
        let module = if let Some(token) = forbidden {
            use crate::elaboration::ErrorSource;
            Module::Error(token.error("axiom keyword is not allowed in strict mode"))
        } else if let Err(e) = prelude.and_then(|id| {
            if let Some(id) = id {
                let owner = self.get_bindings(id).expect("loaded prelude");
                env.bindings.import_prelude(self, owner)?;
            }
            env.add_tokens(self, tokens)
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
