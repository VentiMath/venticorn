//! Binary applications for kernel expressions. Each child is a contiguous
//! slice. Construction is checked before a view can be borrowed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Component<A> {
    Atom(A),
    Apply { right_offset: u16 },
    Pi { right_offset: u16 },
    Exists { right_offset: u16 },
    Forall { right_offset: u16 },
    Lambda { right_offset: u16 },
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
        self.join(arg, |right_offset| Component::Apply { right_offset })
    }
    pub fn pi(self, output: Self) -> Result<Self, &'static str> {
        self.join(output, |right_offset| Component::Pi { right_offset })
    }
    fn join(
        self,
        arg: Self,
        marker: impl FnOnce(u16) -> Component<A>,
    ) -> Result<Self, &'static str> {
        let right_offset = u16::try_from(1 + self.0.len()).map_err(|_| "left subtree too large")?;
        let mut out = Vec::with_capacity(usize::from(right_offset) + arg.0.len());
        out.push(marker(right_offset));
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
        let n = match self.0[0] {
            Component::Atom(_) => unreachable!("expected binary expression"),
            Component::Apply { right_offset }
            | Component::Pi { right_offset }
            | Component::Exists { right_offset }
            | Component::Forall { right_offset }
            | Component::Lambda { right_offset } => usize::from(right_offset),
        };
        let (l, r) = self.0[1..].split_at(n - 1);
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
                Component::Apply { right_offset }
                | Component::Pi { right_offset }
                | Component::Exists { right_offset }
                | Component::Forall { right_offset }
                | Component::Lambda { right_offset } => {
                    let left = sizes.pop().ok_or("missing function")?;
                    let right = sizes.pop().ok_or("missing argument")?;
                    let total = 1 + left + right;
                    if usize::from(right_offset) != left + 1 {
                        return Err("invalid right offset");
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
        vec![Apply { right_offset: 2 }, Atom(1)],
        vec![Apply { right_offset: 4 }, Atom(1), Atom(2)],
        vec![
            Apply { right_offset: 5 },
            Apply { right_offset: 2 },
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

#[test]
fn right_offsets_do_not_count_the_argument() {
    let leaf = Expression::atom;
    let app = leaf(0).apply(leaf(1).apply(leaf(2)).unwrap()).unwrap();
    assert_eq!(
        app.view().components()[0],
        Component::Apply { right_offset: 2 }
    );
    assert_eq!(
        Expression::from_components(app.view().components().to_vec()).unwrap(),
        app
    );
    assert_eq!(
        app.view()
            .split_application()
            .unwrap()
            .1
            .split_application()
            .unwrap()
            .1
            .atom(),
        Some(2)
    );
}

impl<A: Copy> Expression<A> {
    pub fn lambda(self, body: Self) -> Result<Self, &'static str> {
        self.join(body, |right_offset| Component::Lambda { right_offset })
    }
}
impl<'a, A: Copy> View<'a, A> {
    pub fn split_lambda(self) -> Option<(Self, Self)> {
        matches!(self.0[0], Component::Lambda { .. }).then(|| self.children())
    }
}
#[test]
fn lambda_preserves_domain_and_scope() {
    let leaf = Expression::atom;
    let body = leaf(1).apply(leaf(2)).unwrap();
    let term = leaf(0).lambda(body.clone()).unwrap();
    let copy = Expression::from_components(term.view().components().to_vec()).unwrap();
    assert_eq!(
        copy.view().split_lambda(),
        Some((leaf(0).view(), body.view()))
    );
    assert!(copy.view().split_pi().is_none());
    assert!(copy.view().split_application().is_none());
    assert!(Expression::from_components(vec![
        Component::Lambda { right_offset: 3 },
        Component::Atom(0),
        Component::Atom(1)
    ])
    .is_err());
}

impl<A: Copy> Expression<A> {
    pub fn forall(self, body: Self) -> Result<Self, &'static str> {
        self.join(body, |right_offset| Component::Forall { right_offset })
    }
}
impl<'a, A: Copy> View<'a, A> {
    /// Return the polarity, domain and body together. Keep the quantifier
    /// kind attached to both children when walking nested binders.
    pub(crate) fn split_quantifier(self) -> Option<(bool, Self, Self)> {
        self.split_forall()
            .map(|(ty, x)| (true, ty, x))
            .or_else(|| self.split_exists().map(|(ty, x)| (false, ty, x)))
    }
    pub fn split_forall(self) -> Option<(Self, Self)> {
        matches!(self.0[0], Component::Forall { .. }).then(|| self.children())
    }
}
#[test]
fn forall_preserves_domain_and_scope() {
    let leaf = Expression::atom;
    let body = leaf(1).apply(leaf(2)).unwrap();
    let term = leaf(0).forall(body.clone()).unwrap();
    let copy = Expression::from_components(term.view().components().to_vec()).unwrap();
    assert_eq!(
        copy.view().split_forall(),
        Some((leaf(0).view(), body.view()))
    );
    assert!(copy.view().split_pi().is_none());
    assert!(copy.view().split_application().is_none());
    assert!(Expression::from_components(vec![
        Component::Forall { right_offset: 3 },
        Component::Atom(0),
        Component::Atom(1)
    ])
    .is_err());
}

impl<A: Copy> Expression<A> {
    pub fn exists(self, body: Self) -> Result<Self, &'static str> {
        self.join(body, |right_offset| Component::Exists { right_offset })
    }
}
impl<'a, A: Copy> View<'a, A> {
    pub fn split_exists(self) -> Option<(Self, Self)> {
        matches!(self.0[0], Component::Exists { .. }).then(|| self.children())
    }
}
#[test]
fn exists_preserves_domain_and_scope() {
    let leaf = Expression::atom;
    let body = leaf(1).apply(leaf(2)).unwrap();
    let term = leaf(0).exists(body.clone()).unwrap();
    let copy = Expression::from_components(term.view().components().to_vec()).unwrap();
    assert_eq!(
        copy.view().split_exists(),
        Some((leaf(0).view(), body.view()))
    );
    assert!(copy.view().split_pi().is_none());
    assert!(copy.view().split_application().is_none());
    assert!(Expression::from_components(vec![
        Component::Exists { right_offset: 3 },
        Component::Atom(0),
        Component::Atom(1)
    ])
    .is_err());
}
