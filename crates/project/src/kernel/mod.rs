// Modified for Venticorn.
pub mod atom;
pub mod certificate_step;
pub mod checker;
pub mod clause;
pub mod clause_set;
pub mod clausifier;
pub mod display;
pub mod equality_graph;
pub mod extended_term;
pub mod fingerprint;
pub mod generalization_set;
pub mod inference;
pub mod kernel_context;
pub mod literal;
pub mod local_context;
pub mod pdt;
pub mod proof_step;
pub mod symbol;
pub mod symbol_table;
pub mod term;
pub mod term_normalization;
pub mod type_store;
pub mod types;
pub mod unifier;
pub mod variable_map;

pub use equality_graph::{
    EqualityGraph, EqualityGraphContradiction, RewriteSource, RewriteStep, StepId,
};

/// Overwrite a contiguous prefix. When the new prefix covers the old vector
/// we can share the persistent vector as a whole, including its backing nodes.
fn merge_vec<T: Clone>(target: &mut im::Vector<T>, source: &im::Vector<T>) {
    if source.len() >= target.len() {
        *target = source.clone();
    } else {
        for (i, item) in source.iter().enumerate() {
            target.set(i, item.clone());
        }
    }
}

/// The outer index is the module ID. Do not copy an outer node merely to
/// visit a missing module. Set unions still use their own combining merge.
fn merge_nested_vecs<T: Clone>(
    target: &mut im::Vector<im::Vector<T>>,
    source: &im::Vector<im::Vector<T>>,
) {
    while target.len() < source.len() {
        target.push_back(im::Vector::new());
    }
    for (i, row) in source.iter().enumerate() {
        if !row.is_empty() {
            merge_vec(&mut target[i], row);
        }
    }
}

#[cfg(test)]
mod merge_tests {
    use super::merge_nested_vecs;
    use im::vector;

    #[test]
    fn overwrite_rows_preserve_longer_tails_and_empty_slots() {
        let mut target = vector![vector![0, 1, 2], vector![3], vector![4]];
        let source = vector![vector![5], vector![], vector![6, 7], vector![], vector![8]];
        merge_nested_vecs(&mut target, &source);
        assert_eq!(
            target,
            vector![
                vector![5, 1, 2],
                vector![3],
                vector![6, 7],
                vector![],
                vector![8]
            ]
        );
        target[2].set(0, 9);
        assert_eq!(source[2][0], 6);
    }
}
