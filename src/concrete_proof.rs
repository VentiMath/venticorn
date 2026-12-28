// Modified for Venticorn.
/// Ground statements for independent checking in the current environment.
/// Indirect statements additionally assume the negation of the goal.
#[derive(Debug, PartialEq, Eq)]
pub struct ConcreteProof {
    pub direct: Vec<String>,
    pub indirect: Vec<String>,
}
