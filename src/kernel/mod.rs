pub mod type_store;

pub mod fat_term;
pub use fat_term as term;

pub mod fat_literal;
pub use fat_literal as literal;

pub mod fat_clause;
pub use fat_clause as clause;

pub mod atom;

pub mod cnf;

pub mod unifier;

pub mod variable_map;

pub(crate) mod extended_term;

pub mod symbol_table;

pub mod symbol;

pub mod local_context;
pub use local_context as context;

pub mod thin_literal;

pub mod thin_clause;

pub mod thin_term;

pub mod trace;

pub mod kernel_context;

mod ordering;

pub mod aliases;

mod inference;
