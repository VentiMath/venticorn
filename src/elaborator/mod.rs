pub mod acorn_type;

pub mod acorn_value;

pub mod binding_map;

pub mod evaluator;

pub(crate) mod inference;

pub mod environment;

pub mod block;

pub mod fact;

pub mod goal;

pub mod node;

pub mod potential_value;

pub mod proposition;

pub(crate) mod type_unifier;

pub mod unresolved_constant;

pub(crate) mod named_entity;

pub mod names;

pub mod source;

pub mod stack;

pub mod termination_checker;

pub mod to_term;

pub(crate) mod term_bridge;

pub mod normalization;

pub mod premises;

pub(crate) mod witness;
