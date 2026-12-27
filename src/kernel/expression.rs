//! Binary applications for kernel expressions. Each child is a contiguous
//! slice. Construction is checked before a view can be borrowed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Component<A> {
    Atom(A),
    Apply { span: u16 },
    Pi { span: u16 },
}
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Expression<A>(Vec<Component<A>>);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct View<'a, A>(&'a [Component<A>]);

impl<A: Copy> Expression<A> {
    pub fn atom(atom: A) -> Self {
        Self(vec![Component::Atom(atom)])
    }
    pub fn apply(self, arg: Self) -> Result<Self, &'static str> {
        self.join(arg, |span| Component::Apply { span })
    }
    pub fn pi(self, output: Self) -> Result<Self, &'static str> {
        self.join(output, |span| Component::Pi { span })
    }
    fn join(
        self,
        arg: Self,
        marker: impl FnOnce(u16) -> Component<A>,
    ) -> Result<Self, &'static str> {
        let span =
            u16::try_from(1 + self.0.len() + arg.0.len()).map_err(|_| "expression too large")?;
        let mut out = Vec::with_capacity(usize::from(span));
        out.push(marker(span));
        out.extend(self.0);
        out.extend(arg.0);
        Ok(Self(out))
    }
    pub fn view(&self) -> View<'_, A> {
        View(&self.0)
    }
}
impl<'a, A: Copy> View<'a, A> {
    pub fn components(self) -> &'a [Component<A>] {
        self.0
    }
    pub fn atom(self) -> Option<A> {
        match self.0[0] {
            Component::Atom(a) => Some(a),
            _ => None,
        }
    }
    pub fn split_application(self) -> Option<(Self, Self)> {
        let Component::Apply { .. } = self.0[0] else {
            return None;
        };
        Some(self.children())
    }
    pub fn split_pi(self) -> Option<(Self, Self)> {
        if !matches!(self.0[0], Component::Pi { .. }) {
            return None;
        }
        Some(self.children())
    }
    fn children(self) -> (Self, Self) {
        let n = match self.0[1] {
            Component::Atom(_) => 1,
            Component::Apply { span } | Component::Pi { span } => usize::from(span),
        };
        let (l, r) = self.0[1..].split_at(n);
        (Self(l), Self(r))
    }
}

#[test]
fn application_views_share_the_underlying_slice() {
    let leaf = Expression::atom;
    let app = leaf(1).apply(leaf(2)).unwrap().apply(leaf(3)).unwrap();
    let (f, x) = app.view().split_application().unwrap();
    assert_eq!(x.atom(), Some(3));
    assert_eq!(f.split_application().unwrap().1.atom(), Some(2));
    assert!(std::ptr::eq(
        &app.view().components()[1],
        &f.components()[0]
    ));
}

impl<A: Copy> Expression<A> {
    pub fn from_components(data: Vec<Component<A>>) -> Result<Self, &'static str> {
        let mut sizes = vec![];
        for c in data.iter().rev() {
            let size = match *c {
                Component::Atom(_) => 1usize,
                Component::Apply { span } | Component::Pi { span } => {
                    let left = sizes.pop().ok_or("missing function")?;
                    let right = sizes.pop().ok_or("missing argument")?;
                    let total = 1 + left + right;
                    if usize::from(span) != total {
                        return Err("invalid application span");
                    }
                    total
                }
            };
            sizes.push(size);
        }
        if sizes.len() != 1 {
            return Err("expected one expression");
        }
        Ok(Self(data))
    }
}

#[test]
fn malformed_trees_cannot_create_views() {
    use Component::{Apply, Atom};
    for data in [
        vec![],
        vec![Atom(0), Atom(1)],
        vec![Apply { span: 2 }, Atom(1)],
        vec![Apply { span: 4 }, Atom(1), Atom(2)],
        vec![
            Apply { span: 5 },
            Apply { span: 2 },
            Atom(0),
            Atom(1),
            Atom(2),
        ],
    ] {
        assert!(Expression::from_components(data).is_err());
    }
}
impl<'a, A: Copy> View<'a, A> {
    /// Return the application head and the arguments in source order.
    pub fn spine(mut self) -> (Self, Vec<Self>) {
        let mut args = vec![];
        while let Some((f, x)) = self.split_application() {
            args.push(x);
            self = f;
        }
        args.reverse();
        (self, args)
    }
}

#[test]
fn function_types_are_distinct_from_applications() {
    let f = Expression::atom(1).pi(Expression::atom(2)).unwrap();
    let outer = f.clone().pi(Expression::atom(3)).unwrap();
    assert!(outer.view().split_application().is_none());
    assert_eq!(outer.view().split_pi().unwrap().0, f.view());
    assert_eq!(
        Expression::from_components(outer.view().components().to_vec()).unwrap(),
        outer
    );
}
