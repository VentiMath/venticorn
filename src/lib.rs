// Modified for Venticorn.
pub use elaborator::acorn_type;
pub use elaborator::acorn_value;
pub use elaborator::binding_map;
pub use elaborator::block;
pub use kernel::atom;
pub use saturation::active_set;
pub mod build_cache;
pub mod builder;
pub mod certificate;
pub mod checker;
pub mod concrete_proof;
pub use kernel::clause;
pub mod clause_set;
pub mod lint;
pub use kernel::cnf;
pub mod code_gen_error;
pub mod code_generator;
pub mod common;
pub mod elaboration;
pub use elaboration as compilation;
pub mod constant_map;
pub mod constant_name;
pub use kernel::display;
pub use saturation::dataset;
pub mod doc_generator;
pub mod exporter;
pub use elaborator::environment;
pub use elaborator::evaluator;
pub use elaborator::fact;
pub use kernel::fingerprint;
pub use kernel::generalization_set;
pub use saturation::features;
pub use syntax::expression;
pub mod generative;
pub use elaborator::goal;
pub use generative::goal_context;
pub mod interfaces;
pub use kernel::literal;
pub use server::live_document;
pub mod manifest;
pub mod maybe_owned;
pub mod module;
pub mod module_cache_set;
pub mod monomorphizer;
pub(crate) use elaborator::named_entity;
pub use elaborator::names;
pub use elaborator::node;
/// Source compatibility for older clients. All state and operations
/// belong to the kernel context and elaborator modules.
pub mod normalizer {
    pub use crate::elaborator::normalization::*;
    pub use crate::kernel::kernel_context::KernelContext as Normalizer;
}
pub use kernel::symbol_table;
#[cfg(feature = "onnx")]
pub use saturation::ort_model;
#[cfg(feature = "onnx")]
mod ort_utils;
pub use kernel::pattern_tree;
pub use kernel::pattern_tree as application_tree;
pub use kernel::pdt;
pub use saturation::passive_set;
pub mod persistent_cache;
pub use elaborator::potential_value;
pub mod processor;
pub mod project;
pub use saturation::proof;
pub mod proof_scope;
pub mod proof_step;
pub use elaborator::proposition;
pub mod prover;
pub mod saturation;
pub use saturation::rewrite_tree;
pub use saturation::score;
pub use saturation::scorer;
pub mod server;
pub use elaborator::source;
pub mod specializer;
pub use elaborator::stack;
pub use elaborator::termination_checker;
use elaborator::type_unifier;
pub use elaborator::unresolved_constant;
pub use generative::training_data_writer;
pub use kernel::equality_graph;
pub use kernel::term;
pub use kernel::term_graph;
pub use kernel::type_store;
pub use kernel::unifier;
pub use kernel::variable_map;
pub use syntax::statement;
pub use syntax::token;
pub use syntax::token_map;
pub mod verifier;

pub mod build_info;

pub mod kernel;

pub mod syntax;

pub mod elaborator;

pub mod trace_project;
