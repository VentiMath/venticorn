use crate::acorn_type::AcornType;
use crate::acorn_value::AcornValue;
use crate::atom::AtomId;
use std::collections::HashMap;

/// A representation of the variables on the stack.
#[derive(Clone)]
pub struct Stack {
    /// Maps the name of the variable to their depth and their type.
    vars: HashMap<String, (AtomId, AcornType)>,
    // Definitions are substitutions. They never allocate de Bruijn slots.
    locals: HashMap<String, (AtomId, AcornValue)>,
}

impl Stack {
    pub fn new() -> Self {
        Stack {
            vars: HashMap::new(),
            locals: HashMap::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.vars.len()
    }

    pub(crate) fn depth(&self) -> Option<AtomId> {
        self.vars.len().try_into().ok()
    }

    pub(crate) fn bind_local(&mut self, name: String, value: AcornValue) {
        self.locals.insert(name, (self.len() as AtomId, value));
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.vars.contains_key(name) || self.locals.contains_key(name)
    }

    pub(crate) fn local(&self, name: &str) -> Option<AcornValue> {
        let (base, value) = self.locals.get(name)?;
        let count = self.depth()?.checked_sub(*base)?;
        Some(if count == 0 {
            value.clone()
        } else {
            value.clone().insert_stack(*base, count)
        })
    }

    pub fn names(&self) -> Vec<&str> {
        let mut answer: Vec<&str> = vec![""; self.vars.len()];
        for (name, (i, _)) in &self.vars {
            answer[*i as usize] = name;
        }
        answer
    }

    pub fn insert(&mut self, name: String, acorn_type: AcornType) -> AtomId {
        let i = self.vars.len() as AtomId;
        self.vars.insert(name, (i, acorn_type));
        i
    }

    pub(crate) fn remove(&mut self, name: &str) {
        self.vars.remove(name);
    }

    pub fn remove_all(&mut self, names: &[String]) {
        for name in names {
            self.remove(name);
        }
    }

    /// Returns the depth and type of the variable with this name.
    pub(crate) fn get(&self, name: &str) -> Option<&(AtomId, AcornType)> {
        self.vars.get(name)
    }
}
