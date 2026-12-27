// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

pub type AtomId = u16;

pub const INVALID_ATOM_ID: AtomId = 0xffff;

/// A named head. Each index belongs to exactly one namespace.
#[derive(
    Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize,
)]
pub enum Symbol {
    GlobalConstant(AtomId),
    LocalConstant(AtomId),
    Monomorph(AtomId),
    Synthetic(AtomId),
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::GlobalConstant(i) => write!(f, "g{}", i),
            Self::LocalConstant(i) => write!(f, "c{}", i),
            Self::Monomorph(i) => write!(f, "m{}", i),
            Self::Synthetic(i) => write!(f, "s{}", i),
        }
    }
}

/// The head of a kernel term, including variables and the truth constant.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(from = "OrderedAtom", into = "OrderedAtom")]
pub enum Atom {
    True,
    Variable(AtomId),
    Symbol(Symbol),
}

// Preserve the serialized form and the ordering used to orient equalities.
// In particular, variable heads sort between monomorphs and synthetic symbols.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
enum OrderedAtom {
    True,
    GlobalConstant(AtomId),
    LocalConstant(AtomId),
    Monomorph(AtomId),
    Variable(AtomId),
    Synthetic(AtomId),
}

impl From<Atom> for OrderedAtom {
    fn from(atom: Atom) -> Self {
        match atom {
            Atom::True => Self::True,
            Atom::Symbol(Symbol::GlobalConstant(i)) => Self::GlobalConstant(i),
            Atom::Symbol(Symbol::LocalConstant(i)) => Self::LocalConstant(i),
            Atom::Symbol(Symbol::Monomorph(i)) => Self::Monomorph(i),
            Atom::Variable(i) => Self::Variable(i),
            Atom::Symbol(Symbol::Synthetic(i)) => Self::Synthetic(i),
        }
    }
}
impl From<OrderedAtom> for Atom {
    fn from(atom: OrderedAtom) -> Self {
        match atom {
            OrderedAtom::True => Atom::True,
            OrderedAtom::GlobalConstant(i) => Atom::Symbol(Symbol::GlobalConstant(i)),
            OrderedAtom::LocalConstant(i) => Atom::Symbol(Symbol::LocalConstant(i)),
            OrderedAtom::Monomorph(i) => Atom::Symbol(Symbol::Monomorph(i)),
            OrderedAtom::Variable(i) => Atom::Variable(i),
            OrderedAtom::Synthetic(i) => Atom::Symbol(Symbol::Synthetic(i)),
        }
    }
}
impl Ord for Atom {
    fn cmp(&self, other: &Self) -> Ordering {
        OrderedAtom::from(*self).cmp(&OrderedAtom::from(*other))
    }
}
impl PartialOrd for Atom {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Atom::True => f.write_str("true"),
            Atom::Variable(i) => write!(f, "x{}", i),
            Atom::Symbol(s) => s.fmt(f),
        }
    }
}

impl Atom {
    pub fn new(s: &str) -> Atom {
        Atom::parse(s).unwrap_or_else(|| panic!("failed to parse atom: {s:?}"))
    }

    pub fn parse(s: &str) -> Option<Atom> {
        let text = s.trim();
        if text == "true" {
            return Some(Atom::True);
        }
        let mut chars = text.chars();
        let kind = chars.next()?;
        let digits = chars.as_str();
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let id = digits.parse().ok()?;
        match kind {
            'g' => Some(Atom::Symbol(Symbol::GlobalConstant(id))),
            'c' => Some(Atom::Symbol(Symbol::LocalConstant(id))),
            'x' => Some(Atom::Variable(id)),
            's' => Some(Atom::Symbol(Symbol::Synthetic(id))),
            'm' => Some(Atom::Symbol(Symbol::Monomorph(id))),
            _ => None,
        }
    }

    pub fn is_local_constant(&self) -> bool {
        matches!(self, Atom::Symbol(Symbol::LocalConstant(_)))
    }

    pub fn is_variable(&self) -> bool {
        matches!(self, Atom::Variable(_))
    }

    pub fn shift_variables(self, shift: u16) -> Atom {
        match self {
            Atom::Variable(i) => Atom::Variable(i + shift),
            _ => self,
        }
    }

    // Orders two atoms, but considers all references the same, so that the ordering
    // is stable under variable renaming.
    pub fn stable_partial_order(&self, other: &Atom) -> Ordering {
        match (self, other) {
            (Atom::Variable(_), Atom::Variable(_)) => Ordering::Equal,
            (x, y) => x.cmp(y),
        }
    }

    // Replaces x_i with x_{var_map[i]}.
    pub fn remap_variables(&self, var_map: &[AtomId]) -> Atom {
        match self {
            Atom::Variable(i) => Atom::Variable(var_map[*i as usize]),
            a => *a,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_atom_ordering() {
        assert!(Atom::True < Atom::Symbol(Symbol::GlobalConstant(0)));
        assert!(Atom::Symbol(Symbol::GlobalConstant(0)) < Atom::Symbol(Symbol::GlobalConstant(1)));
    }

    #[test]
    fn test_atom_stable_partial_ordering() {
        assert_eq!(
            Atom::Symbol(Symbol::GlobalConstant(0))
                .stable_partial_order(&Atom::Symbol(Symbol::GlobalConstant(1))),
            Ordering::Less
        );
        assert_eq!(
            Atom::Variable(0).stable_partial_order(&Atom::Variable(1)),
            Ordering::Equal
        );
    }
}

/// Reserve a variable prefix for selected symbols. Build the mapping once per
/// group of clauses so all occurrences share an identity across literal boundaries.
pub struct VariablePrefix {
    slots: std::collections::HashMap<Atom, AtomId>,
    width: AtomId,
}

impl VariablePrefix {
    pub fn new(symbols: &[Atom]) -> Result<Self, &'static str> {
        let width = AtomId::try_from(symbols.len()).map_err(|_| "too many variable slots")?;
        let mut slots = std::collections::HashMap::with_capacity(symbols.len());
        for (slot, &symbol) in (0..width).zip(symbols) {
            if matches!(symbol, Atom::Variable(_) | Atom::True)
                || slots.insert(symbol, slot).is_some()
            {
                return Err("expected distinct constant symbols");
            }
        }
        Ok(Self { slots, width })
    }

    pub fn convert(&self, atom: Atom) -> Result<Atom, &'static str> {
        match atom {
            Atom::Variable(id) => id
                .checked_add(self.width)
                .map(Atom::Variable)
                .ok_or("variable shift overflow"),
            other => Ok(self
                .slots
                .get(&other)
                .copied()
                .map(Atom::Variable)
                .unwrap_or(other)),
        }
    }
}

#[test]
fn variable_prefix_rejects_collisions_and_overflow() {
    let selected = Atom::Symbol(Symbol::Synthetic(4));
    let prefix = VariablePrefix::new(&[selected, Atom::Symbol(Symbol::Synthetic(2))]).unwrap();
    assert_eq!(prefix.convert(selected), Ok(Atom::Variable(0)));
    assert_eq!(prefix.convert(Atom::Variable(0)), Ok(Atom::Variable(2)));
    assert_eq!(
        prefix.convert(Atom::Symbol(Symbol::GlobalConstant(4))),
        Ok(Atom::Symbol(Symbol::GlobalConstant(4)))
    );
    assert!(prefix.convert(Atom::Variable(AtomId::MAX)).is_err());
    for invalid in [selected, Atom::Variable(0), Atom::True] {
        assert!(VariablePrefix::new(&[selected, invalid]).is_err());
    }
}

#[test]
fn parse_displayed_atoms_without_panicking_on_bad_indices() {
    for atom in [
        Atom::True,
        Atom::Symbol(Symbol::GlobalConstant(1)),
        Atom::Symbol(Symbol::LocalConstant(2)),
        Atom::Variable(3),
        Atom::Symbol(Symbol::Monomorph(4)),
        Atom::Symbol(Symbol::Synthetic(AtomId::MAX)),
    ] {
        assert_eq!(Atom::parse(&atom.to_string()), Some(atom));
    }
    for text in ["", "c", "x-1", "s+2", "gno", "m65536", "q3", "true1"] {
        assert_eq!(Atom::parse(text), None, "{text}");
    }
}

#[test]
fn atom_fits_in_four_bytes() {
    assert_eq!(std::mem::size_of::<Atom>(), 4);
}

#[test]
fn symbols_preserve_atom_order_and_saved_forms() {
    let values = ["true", "g1", "c2", "m3", "x4", "s5"].map(Atom::new);
    assert!(values.windows(2).all(|p| p[0] < p[1]));
    let bytes = r#"["True",{"GlobalConstant":1},{"LocalConstant":2},{"Monomorph":3},{"Variable":4},{"Synthetic":5}]"#;
    assert_eq!(serde_json::to_string(&values).unwrap(), bytes);
    assert_eq!(serde_json::from_str::<[Atom; 6]>(bytes).unwrap(), values);
}
