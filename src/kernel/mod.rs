// Modified for Venticorn.
pub mod type_expression;
pub mod type_match;
pub mod type_store;

pub mod typed_term;
pub use typed_term as fat_term;
pub use typed_term as term;

pub mod typed_literal;
pub use typed_literal as fat_literal;
pub use typed_literal as literal;

pub mod typed_clause;
pub use typed_clause as fat_clause;
pub use typed_clause as clause;

pub mod atom;

pub mod cnf;

pub mod unifier;

pub mod variable_map;

pub(crate) mod extended_term;

pub mod symbol_table;

pub mod symbol;

pub mod local_context;
pub use local_context as context;

pub mod compact_literal;
pub use compact_literal as thin_literal;

pub mod compact_clause;
pub use compact_clause as thin_clause;

pub mod compact_term;
pub mod expression;
pub use compact_term as thin_term;

pub mod trace;

pub mod kernel_context;

mod ordering;

pub(crate) mod stored_definition;

mod inference;

pub mod display;

pub mod closed_type;

pub mod generalization_set;
pub mod pdt;
pub use pdt as pattern_tree;
pub mod signature_index;

pub mod fingerprint;

pub mod term_graph;
pub use term_graph as equality_graph;

pub(crate) mod certificate_step;

pub mod logic;

pub mod synthetic;

pub(crate) mod clausifier;

pub mod canonicalize;
