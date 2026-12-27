// Modified for Venticorn.
use super::atom::Atom;
use serde::{Deserialize, Serialize};

/// An atomic head or a length-prefixed application in an argument position.
/// The span includes the marker, the head and every descendant.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub enum ThinTermComponent {
    Composite { span: u16 },
    Atom(Atom),
}

use ThinTermComponent::{Atom as Leaf, Composite};

/// A head followed by its arguments. Only nested applications carry markers.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(try_from = "Components")]
pub struct ThinTerm {
    components: Vec<ThinTermComponent>,
}

#[derive(Deserialize)]
struct Components {
    components: Vec<ThinTermComponent>,
}

impl TryFrom<Components> for ThinTerm {
    type Error = &'static str;
    fn try_from(value: Components) -> Result<Self, Self::Error> {
        Self::new(value.components)
    }
}

impl ThinTerm {
    /// Validate nested boundaries before any traversal, including on deserialization.
    pub fn new(components: Vec<ThinTermComponent>) -> Result<Self, &'static str> {
        if !matches!(components.first(), Some(Leaf(_))) {
            return Err("missing term head");
        }
        let mut ends = Vec::new();
        for (i, component) in components.iter().enumerate().skip(1) {
            while ends.last() == Some(&i) {
                ends.pop();
            }
            if let Composite { span } = component {
                let limit = ends.last().copied().unwrap_or(components.len());
                if *span < 3
                    || usize::from(*span) > limit - i
                    || !matches!(components.get(i + 1), Some(Leaf(_)))
                {
                    return Err("invalid application span");
                }
                ends.push(i + usize::from(*span));
            }
        }
        Ok(Self { components })
    }

    pub fn atom(atom: Atom) -> Self {
        Self {
            components: vec![Leaf(atom)],
        }
    }
    pub fn components(&self) -> &[ThinTermComponent] {
        &self.components
    }
    pub fn get_head_atom(&self) -> &Atom {
        let Leaf(head) = &self.components[0] else {
            unreachable!("checked head")
        };
        head
    }
}

#[test]
fn validate_nested_spans_on_input() {
    let a = Leaf(Atom::True);
    let mark = |span| Composite { span };
    for input in [
        vec![],
        vec![mark(3), a, a],
        vec![a, mark(0)],
        vec![a, mark(2), a],
        vec![a, mark(4), a, a],
        vec![a, mark(3), mark(3), a],
        vec![a, mark(4), a, mark(3), a, a],
    ] {
        assert!(ThinTerm::new(input).is_err());
    }
    let t = ThinTerm::new(vec![a, mark(5), a, mark(3), a, a, a]).unwrap();
    let encoded = serde_json::to_string(&t).unwrap();
    assert_eq!(serde_json::from_str::<ThinTerm>(&encoded).unwrap(), t);
    assert!(
        serde_json::from_str::<ThinTerm>(&encoded.replace("\"span\":3", "\"span\":0")).is_err()
    );
}
