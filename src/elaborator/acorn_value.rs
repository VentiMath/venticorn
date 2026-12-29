use crate::acorn_type::Datatype;
// Modified for Venticorn: preserve Boolean-literal polarity during normalization.
use std::collections::HashMap;
use std::fmt;

use crate::acorn_type::{AcornType, TypeParam, Typeclass};
use crate::atom::AtomId;
use crate::elaboration::{self, ErrorSource};
use crate::module::ModuleId;
use crate::names::{GlobalName, InstanceName, LocalName};
use crate::token::TokenType;

/// A function together with its ordered argument values.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct FunctionApplication {
    /// The function being applied.
    pub function: Box<AcornValue>,
    /// Argument values in application order.
    pub args: Vec<AcornValue>,
}

impl FunctionApplication {
    /// The head followed by arguments in source order.
    pub fn iter_spine(&self) -> impl Iterator<Item = &AcornValue> {
        std::iter::once(self.function.as_ref()).chain(&self.args)
    }

    /// Return the result type after applying these arguments.
    pub fn get_type(&self) -> AcornType {
        match self.function.get_type() {
            AcornType::Function(ftype) => ftype.result_for(&self.args),
            _ => panic!("FunctionApplication's function is not a function type"),
        }
    }

    /// Format the application using its current variable-stack depth.
    fn fmt_helper(&self, f: &mut fmt::Formatter, stack_size: usize) -> fmt::Result {
        write!(f, "{}(", Subvalue::new(&self.function, stack_size))?;
        fmt_values(&self.args, f, stack_size)?;
        write!(f, ")")
    }

    /// Validate function arity and the type of each supplied argument.
    pub(crate) fn typecheck(&self) -> Result<(), String> {
        let function_type = self.function.get_type();
        let AcornType::Function(function) = function_type else {
            return Err(format!(
                "function application has non-function type {}",
                function_type
            ));
        };
        if self.args.len() > function.arg_types.len() {
            return Err(format!(
                "function application has {} arguments, but expected at most {}",
                self.args.len(),
                function.arg_types.len()
            ));
        }
        for (i, (value, expected)) in self.args.iter().zip(&function.arg_types).enumerate() {
            let expected = expected.after_inputs(&self.args[..i]);
            if !value.is_type(&expected) {
                let actual = value.get_type();
                return Err(format!(
                    "argument {} has type {}, but expected {}",
                    i, actual, expected
                ));
            }
        }
        Ok(())
    }
}

/// Boolean and equality operators represented directly in values.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum BinaryOp {
    /// Logical implication.
    Implies,
    /// Equality.
    Equals,
    /// Inequality.
    NotEquals,
    /// Logical conjunction.
    And,
    /// Logical disjunction.
    Or,
}

impl BinaryOp {
    /// Return the corresponding language token.
    pub fn token_type(&self) -> TokenType {
        match self {
            BinaryOp::Implies => TokenType::Implies,
            BinaryOp::Equals => TokenType::Equals,
            BinaryOp::NotEquals => TokenType::NotEquals,
            BinaryOp::And => TokenType::And,
            BinaryOp::Or => TokenType::Or,
        }
    }
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.token_type().to_str())
    }
}

/// An instance of a constant. Could be generic or not.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct ConstantInstance {
    /// The complete canonical constant identity, including its defining module.
    pub name: GlobalName,

    /// Actual type arguments in declaration order. Empty for ordinary constants.
    pub params: Vec<AcornType>,

    /// The effective type after applying the ordered argument mapping.
    pub instance_type: AcornType,
}

impl fmt::Display for ConstantInstance {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.name)?;
        if !self.params.is_empty() {
            let types: Vec<_> = self.type_arguments().map(ToString::to_string).collect();
            write!(f, "[{}]", types.join(", "))?;
        }
        Ok(())
    }
}

impl ConstantInstance {
    /// Return the member only when its declaring module and receiver agree.
    pub fn as_attribute(&self, receiver: &AcornType) -> Option<&str> {
        match receiver {
            AcornType::Data(class, _) if self.name.is_attribute_of(class) => self
                .name
                .local_name
                .as_attribute()
                .map(|(_, member)| member),
            _ if self.params.as_slice() == std::slice::from_ref(receiver) => self
                .name
                .as_typeclass_attribute(receiver.as_typeclass_representative()?),
            _ => None,
        }
    }

    /// Rewrite every type slot in order while retaining the declaration.
    fn map_types(&self, transform: impl Fn(&AcornType) -> AcornType) -> Self {
        Self {
            name: self.key(),
            params: self.params.iter().map(&transform).collect(),
            instance_type: transform(&self.instance_type),
        }
    }

    /// Substitute types from the surrounding scope. The declaration's formal names
    /// belong to a separate namespace from the actual arguments of a polymorphic instance.
    pub fn instantiate(&self, substitutions: &[(String, AcornType)]) -> Self {
        self.map_types(|t| t.instantiate(substitutions))
    }

    pub fn is_generic(&self) -> bool {
        self.instance_type.is_generic() || self.type_arguments().any(AcornType::is_generic)
    }

    pub fn has_arbitrary(&self) -> bool {
        self.instance_type.has_arbitrary() || self.type_arguments().any(AcornType::has_arbitrary)
    }

    pub fn has_generic(&self) -> bool {
        self.is_generic()
    }

    /// Selectively convert actual arguments and the effective type without changing identity.
    pub fn genericize(&self, params: &[TypeParam]) -> Self {
        self.genericize_selected(Some(params))
    }

    pub fn to_generic(&self) -> Self {
        self.genericize_selected(None)
    }

    fn genericize_selected(&self, params: Option<&[TypeParam]>) -> Self {
        self.map_types(|t| t.genericize_selected(params))
    }

    /// Borrow the defining identity without copying a name on each lookup.
    pub(crate) fn global_name(&self) -> &GlobalName {
        &self.name
    }

    /// Compatibility accessor for callers that need an owned canonical identity.
    pub fn key(&self) -> GlobalName {
        self.global_name().clone()
    }

    /// Actual arguments in declaration order.
    pub fn type_arguments(&self) -> impl ExactSizeIterator<Item = &AcornType> {
        self.params.iter()
    }
}

/// Two AcornValue compare to equal if they are structurally identical.
/// Comparison doesn't do any evaluations.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum AcornValue {
    /// A bound value and its type. The index is a level counted from the
    /// bottom of the stack. Appending an inner binder leaves earlier levels
    /// alone. Inserting an outer binder shifts levels at and above the
    /// insertion point (see `insert_stack`).
    Variable(AtomId, AcornType),

    Application(FunctionApplication),

    /// A function definition that introduces variables onto the stack.
    Lambda(Vec<AcornType>, Box<AcornValue>),

    /// The boolean binary operators are treated specially during inference
    Binary(BinaryOp, Box<AcornValue>, Box<AcornValue>),

    Not(Box<AcornValue>),

    /// A postfix extraction and the specialized constructor payload type.
    Try(Box<AcornValue>, AcornType),

    /// Quantifiers that introduce variables onto the stack.
    ForAll(Vec<AcornType>, Box<AcornValue>),
    Exists(Vec<AcornType>, Box<AcornValue>),

    /// A resolved constant instance, with or without generic arguments.
    Constant(ConstantInstance),

    /// A plain old bool. True or false
    Bool(bool),

    /// If-then-else requires all parts: condition, if-value, else-value.
    IfThenElse(Box<AcornValue>, Box<AcornValue>, Box<AcornValue>),

    /// The first value is the one being matched. It needs to be evaluated in the outside context.
    /// Each triple represents a case. The types express which variables are getting bound,
    /// the first value is the pattern, and the final value is the result.
    Match(
        Box<AcornValue>,
        Vec<(Vec<AcornType>, AcornValue, AcornValue)>,
    ),
}

/// An AcornValue has an implicit stack size that determines what index new stack variables
/// will have.
/// The Subvalue includes this implicit stack size.
/// The stack size of a "root" AcornValue is always zero.
struct Subvalue<'a> {
    value: &'a AcornValue,
    stack_size: usize,
}

/// This is a formatting helper, doing a "best effort" that should always display *something*
/// but should not be used for generating usable code.
/// It may reuse temporary variable names, or use constants that have not been imported.
impl fmt::Display for Subvalue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.value {
            AcornValue::Variable(i, _) => write!(f, "x{}", i),
            AcornValue::Application(a) => a.fmt_helper(f, self.stack_size),
            AcornValue::Lambda(args, body) => {
                fmt_binder(f, "function", args, body, self.stack_size)
            }
            AcornValue::Binary(op, left, right) => {
                write!(
                    f,
                    "({} {} {})",
                    Subvalue::new(left, self.stack_size),
                    op,
                    Subvalue::new(right, self.stack_size)
                )
            }
            AcornValue::Try(value, _) => write!(f, "{}?", Subvalue::new(value, self.stack_size)),
            AcornValue::Not(a) => {
                write!(f, "not {}", Subvalue::new(a, self.stack_size))
            }
            AcornValue::ForAll(args, body) => fmt_binder(f, "forall", args, body, self.stack_size),
            AcornValue::Exists(args, body) => fmt_binder(f, "exists", args, body, self.stack_size),
            AcornValue::Constant(c) => write!(f, "{}", c),
            AcornValue::Bool(b) => write!(f, "{}", b),
            AcornValue::IfThenElse(cond, if_value, else_value) => write!(
                f,
                "if {} {{ {} }} else {{ {} }}",
                Subvalue::new(cond, self.stack_size),
                Subvalue::new(if_value, self.stack_size),
                Subvalue::new(else_value, self.stack_size)
            ),
            AcornValue::Match(scrutinee, cases) => {
                write!(f, "match {} {{", Subvalue::new(scrutinee, self.stack_size))?;
                for (new_vars, pattern, result) in cases {
                    let new_stack_size = self.stack_size + new_vars.len();
                    write!(
                        f,
                        " {} {{ {} }}",
                        Subvalue::new(pattern, new_stack_size),
                        Subvalue::new(result, new_stack_size)
                    )?;
                }
                write!(f, " }}")
            }
        }
    }
}

impl Subvalue<'_> {
    fn new(value: &AcornValue, stack_size: usize) -> Subvalue<'_> {
        Subvalue {
            value: value,
            stack_size: stack_size,
        }
    }

    fn root(value: &AcornValue) -> Subvalue<'_> {
        Subvalue::new(value, 0)
    }
}

fn fmt_values(v: &[AcornValue], f: &mut fmt::Formatter, stack_size: usize) -> fmt::Result {
    for (i, item) in v.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{}", Subvalue::new(item, stack_size))?;
    }
    Ok(())
}

fn fmt_binder(
    f: &mut fmt::Formatter,
    name: &str,
    decs: &[AcornType],
    body: &AcornValue,
    stack_size: usize,
) -> fmt::Result {
    write!(
        f,
        "{}({}) {{ {} }}",
        name,
        AcornType::decs_to_str(decs, stack_size),
        Subvalue::new(body, stack_size + decs.len())
    )
}

impl fmt::Display for AcornValue {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        Subvalue::root(self).fmt(f)
    }
}

impl AcornValue {
    /// Expand a function definition into equality for every argument.
    /// The caller must provide a validated definition of the same type as this value.
    pub fn inflate_function_definition(&self, definition: AcornValue) -> AcornValue {
        if let AcornValue::Lambda(mut acorn_types, mut return_value) = definition {
            // The declaration signature flattens consecutive lambdas. Expose
            // the same arguments in its defining equation so applications
            // with a dependent result use the original absolute levels.
            while let AcornValue::Lambda(inner, body) = *return_value {
                acorn_types.extend(inner);
                return_value = body;
            }
            let args = acorn_types
                .iter()
                .enumerate()
                .map(|(i, acorn_type)| AcornValue::Variable(i as AtomId, acorn_type.clone()))
                .collect();
            AcornValue::ForAll(
                acorn_types,
                Box::new(AcornValue::equals(
                    AcornValue::apply(self.clone(), args),
                    *return_value,
                )),
            )
        } else {
            AcornValue::equals(self.clone(), definition)
        }
    }

    /// Compare a lambda at its original depth, before closing any outer binders.
    pub(crate) fn is_type_at_depth(&self, expected: &AcornType, depth: usize) -> bool {
        if depth > 0 && matches!(self, Self::Lambda(..)) {
            self.type_at_depth(depth) == *expected
        } else {
            self.is_type(expected)
        }
    }

    /// Compare the result type of a checked value without copying stored types.
    pub fn is_type(&self, expected: &AcornType) -> bool {
        match self {
            Self::Try(_, ty) => ty == expected,
            Self::Variable(_, ty) => ty == expected,
            Self::Constant(c) => &c.instance_type == expected,
            Self::IfThenElse(_, yes, _) => yes.is_type(expected),
            Self::Match(_, cases) => cases.first().is_some_and(|(_, _, v)| v.is_type(expected)),
            // A lambda returning a function has a flattened signature.
            Self::Lambda(..) | Self::Application(_) => self.get_type() == *expected,
            Self::Binary(..)
            | Self::Not(_)
            | Self::ForAll(..)
            | Self::Exists(..)
            | Self::Bool(_) => *expected == AcornType::Bool,
        }
    }

    /// Whether the value has a Boolean result.
    pub fn is_bool_type(&self) -> bool {
        self.is_type(&AcornType::Bool)
    }

    pub fn check_type(
        &self,
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<()> {
        match expected {
            Some(expected) if self.is_type(expected) => Ok(()),
            Some(expected) => self.get_type().check_eq(Some(expected), source),
            None => Ok(()),
        }
    }

    pub fn get_type(&self) -> AcornType {
        self.type_at_depth(0)
    }

    pub(crate) fn type_at_depth(&self, depth: usize) -> AcornType {
        match self {
            AcornValue::Variable(_, t) => t.clone(),
            AcornValue::Application(t) => t.get_type(),
            AcornValue::Lambda(args, return_value) => {
                // Quoting a kernel lambda yields one binder per node. Close
                // the signature once, while the original levels still refer
                // to the full argument list.
                let mut domains = args.clone();
                let mut body = return_value.as_ref();
                while let Self::Lambda(inner, rest) = body {
                    domains.extend_from_slice(inner);
                    body = rest;
                }
                AcornType::declaration_at(domains, body.get_type(), depth)
            }
            AcornValue::Binary(_, _, _) => AcornType::Bool,
            AcornValue::Try(_, ty) => ty.clone(),
            AcornValue::Not(_) => AcornType::Bool,
            AcornValue::ForAll(_, _) => AcornType::Bool,
            AcornValue::Exists(_, _) => AcornType::Bool,
            AcornValue::Constant(c) => c.instance_type.clone(),
            AcornValue::Bool(_) => AcornType::Bool,
            AcornValue::IfThenElse(_, if_value, _) => if_value.get_type(),
            AcornValue::Match(_, cases) => {
                if let Some((_, _, result)) = cases.first() {
                    result.get_type()
                } else {
                    panic!("Match with no cases");
                }
            }
        }
    }

    /// Check supplied arguments and the result type, allowing partial application.
    pub fn check_apply(
        self,
        args: Vec<AcornValue>,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<AcornValue> {
        if !args.is_empty() {
            let AcornType::Function(ft) = self.get_type() else {
                return Err(source.error("expected a function"));
            };
            if args.len() > ft.arg_types.len() {
                return Err(source.error(&format!(
                    "expected <= {} arguments, but got {}",
                    ft.arg_types.len(),
                    args.len()
                )));
            }
            for (i, (arg, expected)) in args.iter().zip(&ft.arg_types).enumerate() {
                arg.check_type(Some(&expected.after_inputs(&args[..i])), source)?;
            }
        }
        let value = AcornValue::apply(self, args);
        value.check_type(expected_type, source)?;
        Ok(value)
    }

    /// Construct an application if we have arguments, but omit it otherwise.
    /// Use check_apply at an input boundary. This constructor assumes well-typed arguments.
    pub fn apply(function: AcornValue, args: Vec<AcornValue>) -> AcornValue {
        if args.is_empty() {
            function
        } else {
            AcornValue::Application(FunctionApplication {
                function: Box::new(function),
                args,
            })
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_apply(function: AcornValue, args: Vec<AcornValue>) -> AcornValue {
        Self::apply(function, args)
    }

    /// Construct a lambda if we have arguments, but omit it otherwise.
    pub fn lambda(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::Lambda(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_lambda(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::lambda(args, value)
    }

    /// Construct a forall if we have arguments, but omit it otherwise.
    pub fn forall(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::ForAll(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_forall(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::forall(args, value)
    }

    /// Construct an exists if we have arguments, but omit it otherwise.
    pub fn exists(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        if args.is_empty() {
            value
        } else {
            AcornValue::Exists(args, Box::new(value))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_exists(args: Vec<AcornType>, value: AcornValue) -> AcornValue {
        Self::exists(args, value)
    }

    /// Construct logical implication.
    pub fn implies(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Implies, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_implies(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::implies(left, right)
    }

    /// Construct equality.
    pub fn equals(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Equals, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::equals(left, right)
    }

    /// Construct inequality.
    pub fn not_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::NotEquals, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_not_equals(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::not_equals(left, right)
    }

    /// Split only a top-level conjunction, preserving the order of its leaves.
    pub fn into_conjuncts(self, output: &mut Vec<Self>) {
        let result: Result<(), std::convert::Infallible> = self.try_for_each_conjunct(|value| {
            output.push(value);
            Ok(())
        });
        match result {
            Ok(()) => (),
            Err(e) => match e {},
        }
    }

    /// Visit leaves from left to right. Keep only deferred right branches
    /// and stop immediately when a visitor fails.
    pub(crate) fn try_for_each_conjunct<E>(
        self,
        mut visit: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut pending = Vec::new();
        let mut value = self;
        loop {
            match value {
                Self::Binary(BinaryOp::And, left, right) => {
                    pending.push(right);
                    value = *left;
                }
                leaf => {
                    visit(leaf)?;
                    let Some(next) = pending.pop() else {
                        return Ok(());
                    };
                    value = *next;
                }
            }
        }
    }

    /// Construct logical conjunction.
    pub fn and(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::And, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_and(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::and(left, right)
    }

    /// Construct logical disjunction.
    pub fn or(left: AcornValue, right: AcornValue) -> AcornValue {
        AcornValue::Binary(BinaryOp::Or, Box::new(left), Box::new(right))
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_or(left: AcornValue, right: AcornValue) -> AcornValue {
        Self::or(left, right)
    }

    /// Construct an instance whose ordered arguments and effective type are resolved.
    pub fn constant(
        module_id: ModuleId,
        name: String,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        Self::constant_named(
            GlobalName::new(module_id, LocalName::from_legacy(&name)),
            params,
            instance_type,
        )
    }

    /// Construct the generic class-member side of a checked instance relationship.
    /// This preserves explicit canonical identities and does not grant membership.
    pub fn instance_constant(
        class: Typeclass,
        member: String,
        target: Datatype,
        instance_type: AcornType,
    ) -> Self {
        Self::instance_constant_named(
            InstanceName {
                typeclass: class,
                attribute: member,
                datatype: target,
            },
            instance_type,
        )
    }

    /// Construct a generic member specialization from its complete relationship name.
    pub fn instance_constant_named(name: InstanceName, instance_type: AcornType) -> Self {
        Self::constant_named(
            GlobalName::owned_typeclass_attribute(name.typeclass, name.attribute),
            vec![AcornType::Data(name.datatype, vec![])],
            instance_type,
        )
    }

    /// A lexical index is a value in the body of a generic member.
    /// Its single parameter becomes the actual index on specialization.
    pub(crate) fn index_parameter(module: ModuleId, slot: AcornType, ty: AcornType) -> Self {
        Self::constant_named(
            GlobalName::unqualified(module, "$index".into()),
            vec![slot],
            ty,
        )
    }

    pub fn constant_named(
        name: GlobalName,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        AcornValue::Constant(ConstantInstance {
            name,
            params,
            instance_type,
        })
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_constant(
        module_id: ModuleId,
        name: String,
        params: Vec<AcornType>,
        instance_type: AcornType,
    ) -> AcornValue {
        Self::constant(module_id, name, params, instance_type)
    }

    /// Whether this value is a lambda expression.
    pub fn is_lambda(&self) -> bool {
        matches!(self, AcornValue::Lambda(_, _))
    }

    /// Whether this value can be converted to a term, rather than requiring a literal or clause.
    /// Terms can have no boolean operators, lambdas, etc.
    pub fn is_term(&self) -> bool {
        match self {
            AcornValue::Variable(_, _) => true,
            AcornValue::Application(app) => {
                app.args.iter().all(|x| x.is_term()) && app.function.is_term()
            }
            AcornValue::Lambda(_, _) => false,
            AcornValue::Binary(_, _, _) => false,
            AcornValue::Try(..) => false,
            AcornValue::Not(_) => false,
            AcornValue::ForAll(_, _) => false,
            AcornValue::Exists(_, _) => false,
            AcornValue::Constant(_) => true,

            // Bit of a weird case. "true" is a term but "false" is not.
            AcornValue::Bool(value) => *value,

            AcornValue::IfThenElse(_, _, _) => false,
            AcornValue::Match(..) => false,
        }
    }

    /// Negate the value, simplifying its outermost Boolean form.
    pub fn negate(self) -> AcornValue {
        match self {
            AcornValue::Not(x) => *x,
            AcornValue::Binary(BinaryOp::Equals, x, y) => {
                AcornValue::Binary(BinaryOp::NotEquals, x, y)
            }
            AcornValue::Binary(BinaryOp::NotEquals, x, y) => {
                AcornValue::Binary(BinaryOp::Equals, x, y)
            }
            AcornValue::Bool(b) => AcornValue::Bool(!b),
            _ => AcornValue::Not(Box::new(self)),
        }
    }

    /// Negates, but pushes the negation inwards when possible.
    pub fn pretty_negate(self) -> AcornValue {
        match self {
            AcornValue::Not(x) => *x,
            AcornValue::Binary(BinaryOp::Equals, x, y) => {
                AcornValue::Binary(BinaryOp::NotEquals, x, y)
            }
            AcornValue::Binary(BinaryOp::NotEquals, x, y) => {
                AcornValue::Binary(BinaryOp::Equals, x, y)
            }
            AcornValue::Binary(BinaryOp::Or, x, y) => {
                AcornValue::and(x.pretty_negate(), y.pretty_negate())
            }
            AcornValue::Binary(BinaryOp::And, x, y) => {
                AcornValue::or(x.pretty_negate(), y.pretty_negate())
            }
            AcornValue::Binary(BinaryOp::Implies, x, y) => AcornValue::and(*x, y.pretty_negate()),
            AcornValue::Bool(b) => AcornValue::Bool(!b),
            AcornValue::ForAll(quants, value) => AcornValue::exists(quants, value.pretty_negate()),
            AcornValue::Exists(quants, value) => AcornValue::forall(quants, value.pretty_negate()),
            _ => AcornValue::Not(Box::new(self)),
        }
    }

    /// Binds the provided values to stack variables.
    ///
    /// The first_binding_index is the first index that we should bind to.
    /// For example, if stack_index is 2, and the values
    /// are "foo", "bar", and "baz" we should set x2 = foo, x3 = bar, x4 = baz.
    /// Any subsequent variables, x5 x6 x7 etc, should be renumbered downwards.
    ///
    /// The stack_size is the size of the stack where this value occurs. This is relevant because any
    /// variables in the bound values will be moved into this environment, so we need to renumber
    /// their variables appropriately.
    pub fn bind_values(
        self,
        first_binding_index: AtomId,
        stack_size: AtomId,
        values: &[AcornValue],
    ) -> AcornValue {
        let map_index = |v: AcornValue| v.bind_values(first_binding_index, stack_size, values);
        let rebase = |ty: AcornType| {
            if ty.has_indices() {
                ty.map_indices(&map_index)
            } else {
                ty
            }
        };
        let rebase_list = |mut types: Vec<AcornType>| {
            for t in &mut types {
                if t.has_indices() {
                    *t = t.map_indices(&map_index);
                }
            }
            types
        };
        match self {
            AcornValue::Variable(i, var_type) => {
                let var_type = rebase(var_type);
                if i < first_binding_index {
                    // This reference is unchanged
                    return AcornValue::Variable(i, var_type);
                }
                if i < first_binding_index + values.len() as AtomId {
                    // This reference is bound to a new value
                    let new_value = values[(i - first_binding_index) as usize].clone();

                    // We are moving this value between contexts with possibly different stack sizes
                    assert!(stack_size >= first_binding_index);
                    return new_value
                        .insert_stack(first_binding_index, stack_size - first_binding_index);
                }
                // This reference just needs to be shifted
                AcornValue::Variable(i - values.len() as AtomId, var_type)
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.bind_values(
                    first_binding_index,
                    stack_size,
                    values,
                )),
                args: app
                    .args
                    .into_iter()
                    .map(|x| x.bind_values(first_binding_index, stack_size, values))
                    .collect(),
            }),
            AcornValue::Lambda(args, return_value) => {
                let return_value_stack_size = stack_size + args.len() as AtomId;
                AcornValue::Lambda(
                    rebase_list(args),
                    Box::new(return_value.bind_values(
                        first_binding_index,
                        return_value_stack_size,
                        values,
                    )),
                )
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.bind_values(first_binding_index, stack_size, values)),
                Box::new(right.bind_values(first_binding_index, stack_size, values)),
            ),
            AcornValue::Try(x, t) => AcornValue::Try(
                Box::new(x.bind_values(first_binding_index, stack_size, values)),
                rebase(t),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.bind_values(
                first_binding_index,
                stack_size,
                values,
            ))),
            AcornValue::ForAll(quants, value) => {
                let value_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    rebase_list(quants),
                    Box::new(value.bind_values(first_binding_index, value_stack_size, values)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let value_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(
                    rebase_list(quants),
                    Box::new(value.bind_values(first_binding_index, value_stack_size, values)),
                )
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.bind_values(first_binding_index, stack_size, values)),
                Box::new(if_value.bind_values(first_binding_index, stack_size, values)),
                Box::new(else_value.bind_values(first_binding_index, stack_size, values)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.bind_values(first_binding_index, stack_size, values);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            rebase_list(new_vars),
                            pattern.bind_values(first_binding_index, new_stack_size, values),
                            result.bind_values(first_binding_index, new_stack_size, values),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Constant(mut c) => {
                if c.instance_type.has_indices() || c.params.iter().any(AcornType::has_indices) {
                    c.params = rebase_list(c.params);
                    c.instance_type = rebase(c.instance_type);
                }
                AcornValue::Constant(c)
            }
            AcornValue::Bool(_) => self,
        }
    }

    /// Inserts 'increment' stack entries, starting with the provided index, that this value
    /// doesn't use.
    /// This moves the value from a context that has 'index' stack entries, to one that
    /// has 'index + increment' entries.
    /// Every reference at index or higher should be incremented by increment.
    pub fn insert_stack(self, index: AtomId, increment: AtomId) -> AcornValue {
        if increment == 0 {
            return self;
        }
        let map_index = |v: AcornValue| v.insert_stack(index, increment);
        let rebase = |ty: AcornType| {
            if ty.has_indices() {
                ty.map_indices(&map_index)
            } else {
                ty
            }
        };
        let rebase_list = |mut types: Vec<AcornType>| {
            for t in &mut types {
                if t.has_indices() {
                    *t = t.map_indices(&map_index);
                }
            }
            types
        };
        match self {
            AcornValue::Variable(i, var_type) => {
                let var_type = rebase(var_type);
                if i < index {
                    // This reference is unchanged
                    return AcornValue::Variable(i, var_type);
                }
                // This reference just needs to be shifted
                AcornValue::Variable(i + increment, var_type)
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.insert_stack(index, increment)),
                args: app
                    .args
                    .into_iter()
                    .map(|x| x.insert_stack(index, increment))
                    .collect(),
            }),
            AcornValue::Lambda(args, return_value) => AcornValue::Lambda(
                rebase_list(args),
                Box::new(return_value.insert_stack(index, increment)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.insert_stack(index, increment)),
                Box::new(right.insert_stack(index, increment)),
            ),
            AcornValue::Try(x, t) => {
                AcornValue::Try(Box::new(x.insert_stack(index, increment)), rebase(t))
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.insert_stack(index, increment))),
            AcornValue::ForAll(quants, value) => AcornValue::ForAll(
                rebase_list(quants),
                Box::new(value.insert_stack(index, increment)),
            ),
            AcornValue::Exists(quants, value) => AcornValue::Exists(
                rebase_list(quants),
                Box::new(value.insert_stack(index, increment)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.insert_stack(index, increment)),
                Box::new(if_value.insert_stack(index, increment)),
                Box::new(else_value.insert_stack(index, increment)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.insert_stack(index, increment);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            rebase_list(new_vars),
                            pattern.insert_stack(index, increment),
                            result.insert_stack(index, increment),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Constant(mut c) => {
                if c.instance_type.has_indices() || c.params.iter().any(AcornType::has_indices) {
                    c.params = rebase_list(c.params);
                    c.instance_type = rebase(c.instance_type);
                }
                AcornValue::Constant(c)
            }
            AcornValue::Bool(_) => self,
        }
    }

    /// Converts function types to a primitive type by applying them to new unbound variables.
    /// Inserts these unbound variables as new stack variables starting at stack_size.
    /// Returns the types of the newly created unbound variables, along with the converted value.
    fn apply_to_free_variables(self, stack_size: AtomId) -> (Vec<AcornType>, AcornValue) {
        let current_type = self.get_type();
        if let AcornType::Function(ftype) = current_type {
            let shifted = self.insert_stack(stack_size, ftype.arg_types.len() as AtomId);
            let new_value = AcornValue::Application(FunctionApplication {
                function: Box::new(shifted),
                args: ftype
                    .arg_types
                    .iter()
                    .enumerate()
                    .map(|(i, t)| AcornValue::Variable(stack_size + i as AtomId, t.clone()))
                    .collect(),
            });

            // We need to recurse in case we have functions that generate more functions.
            let (mut new_args, final_value) = new_value.apply_to_free_variables(stack_size);
            new_args.extend(ftype.arg_types);
            (new_args, final_value)
        } else {
            (vec![], self)
        }
    }

    /// Explicit expansion for clients and reference checks. Fact conversion now
    /// lowers a comparison where its binders are in scope.
    /// f = g is equivalent to forall(x) { f(x) = g(x) }
    /// f != g is equivalent to exists(x) { f(x) != g(x) }
    pub fn replace_function_equality(&self, stack_size: AtomId) -> AcornValue {
        match self {
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.replace_function_equality(stack_size)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.replace_function_equality(stack_size))
                    .collect(),
            }),
            AcornValue::Binary(BinaryOp::Equals, left, right) => {
                let (left_quants, left) = left
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                let (right_quants, right) = right
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                assert_eq!(left_quants, right_quants);
                let equality =
                    AcornValue::Binary(BinaryOp::Equals, Box::new(left), Box::new(right));
                let answer = if left_quants.is_empty() {
                    equality
                } else {
                    AcornValue::ForAll(left_quants, Box::new(equality))
                };
                answer
            }
            AcornValue::Binary(BinaryOp::NotEquals, left, right) => {
                let (left_quants, left) = left
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                let (right_quants, right) = right
                    .replace_function_equality(stack_size)
                    .apply_to_free_variables(stack_size);
                assert_eq!(left_quants, right_quants);
                let inequality =
                    AcornValue::Binary(BinaryOp::NotEquals, Box::new(left), Box::new(right));
                if left_quants.is_empty() {
                    inequality
                } else {
                    AcornValue::Exists(left_quants, Box::new(inequality))
                }
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.replace_function_equality(stack_size)),
                Box::new(right.replace_function_equality(stack_size)),
            ),
            AcornValue::Try(x, t) => {
                AcornValue::Try(Box::new(x.replace_function_equality(stack_size)), t.clone())
            }
            AcornValue::Not(x) => {
                AcornValue::Not(Box::new(x.replace_function_equality(stack_size)))
            }
            AcornValue::ForAll(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    quants.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(
                    quants.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::Lambda(args, value) => {
                let new_stack_size = stack_size + args.len() as AtomId;
                AcornValue::Lambda(
                    args.clone(),
                    Box::new(value.replace_function_equality(new_stack_size)),
                )
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.replace_function_equality(stack_size)),
                Box::new(if_value.replace_function_equality(stack_size)),
                Box::new(else_value.replace_function_equality(stack_size)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.replace_function_equality(stack_size);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars.clone(),
                            pattern.replace_function_equality(new_stack_size),
                            result.replace_function_equality(new_stack_size),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Variable(_, _) | AcornValue::Constant(_) | AcornValue::Bool(_) => {
                self.clone()
            }
        }
    }

    /// Attempts to remove all lambdas from a value.
    ///
    /// Replaces lambda(...) { value } (args) by substituting the args into the value.
    ///
    /// stack_size is the number of variables that are already on the stack.
    pub fn expand_lambdas(self, stack_size: AtomId) -> AcornValue {
        self.reduce_lambdas(stack_size, false)
    }

    /// Canonical terms may drop direct forwarders. Proof rendering must
    /// keep a single forwarded function in its declared witness group.
    pub(crate) fn reduce_lambdas(self, stack_size: AtomId, direct: bool) -> AcornValue {
        match self {
            AcornValue::Application(app) => {
                let function = app.function.reduce_lambdas(stack_size, direct);
                if let AcornValue::Lambda(mut params, return_value) = function {
                    // Under-application leaves a lambda over the unused parameters.
                    // Extra arguments apply to the returned function, not its binders.
                    // Reduce each supplied expression in the caller's scope
                    // before substitution can duplicate it under a new binder.
                    let mut args: Vec<_> = app
                        .args
                        .into_iter()
                        .map(|arg| arg.reduce_lambdas(stack_size, direct))
                        .collect();
                    let count = params.len().min(args.len());
                    let remaining = args.split_off(count);
                    let unused = params.split_off(count);
                    let body = return_value.bind_values(stack_size, stack_size, &args);
                    Self::apply(Self::lambda(unused, body), remaining)
                        .reduce_lambdas(stack_size, direct)
                } else {
                    AcornValue::Application(FunctionApplication {
                        function: Box::new(function),
                        args: app
                            .args
                            .into_iter()
                            .map(|x| x.reduce_lambdas(stack_size, direct))
                            .collect(),
                    })
                }
            }
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                op,
                Box::new(left.reduce_lambdas(stack_size, direct)),
                Box::new(right.reduce_lambdas(stack_size, direct)),
            ),
            AcornValue::Try(x, t) => {
                AcornValue::Try(Box::new(x.reduce_lambdas(stack_size, direct)), t)
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.reduce_lambdas(stack_size, direct))),
            AcornValue::ForAll(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::ForAll(
                    quants.clone(),
                    Box::new(value.reduce_lambdas(new_stack_size, direct)),
                )
            }
            AcornValue::Exists(quants, value) => {
                let new_stack_size = stack_size + quants.len() as AtomId;
                AcornValue::Exists(
                    quants,
                    Box::new(value.reduce_lambdas(new_stack_size, direct)),
                )
            }
            AcornValue::Lambda(args, value) => {
                let new_stack_size = stack_size + args.len() as AtomId;
                let body = value.reduce_lambdas(new_stack_size, direct);
                if let Some(short) = Self::eta_prefix(&args, &body, stack_size, direct) {
                    return short;
                }
                AcornValue::Lambda(args, Box::new(body))
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.reduce_lambdas(stack_size, direct)),
                Box::new(if_value.reduce_lambdas(stack_size, direct)),
                Box::new(else_value.reduce_lambdas(stack_size, direct)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.reduce_lambdas(stack_size, direct);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars,
                            pattern.reduce_lambdas(new_stack_size, direct),
                            result.reduce_lambdas(new_stack_size, direct),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Variable(_, _) | AcornValue::Constant(_) | AcornValue::Bool(_) => self,
        }
    }

    /// Extract a match without crossing a binder. Each returned case result contains
    /// the surrounding expression, with its existing binders shifted past the case's
    /// newly introduced variables. Variables below stack_size remain in their scope.
    pub(crate) fn extract_one_match(
        &self,
        stack_size: AtomId,
    ) -> Option<(AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>)> {
        fn in_context(
            extracted: (AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>),
            context: impl Fn(AcornValue, AtomId) -> AcornValue,
        ) -> (AcornValue, Vec<(Vec<AcornType>, AcornValue, AcornValue)>) {
            let (scrutinee, cases) = extracted;
            let cases = cases
                .into_iter()
                .map(|(vars, pattern, result)| {
                    let count = vars.len() as AtomId;
                    (vars, pattern, context(result, count))
                })
                .collect();
            (scrutinee, cases)
        }

        match self {
            AcornValue::Match(scrutinee, cases) => Some((*scrutinee.clone(), cases.clone())),
            AcornValue::Application(app) => {
                if let Some(extracted) = app.function.extract_one_match(stack_size) {
                    return Some(in_context(extracted, |result, count| {
                        AcornValue::Application(FunctionApplication {
                            function: Box::new(result),
                            args: app
                                .args
                                .iter()
                                .map(|arg| arg.clone().insert_stack(stack_size, count))
                                .collect(),
                        })
                    }));
                }
                for (i, arg) in app.args.iter().enumerate() {
                    if let Some(extracted) = arg.extract_one_match(stack_size) {
                        return Some(in_context(extracted, |result, count| {
                            let mut args: Vec<_> = app
                                .args
                                .iter()
                                .map(|arg| arg.clone().insert_stack(stack_size, count))
                                .collect();
                            args[i] = result;
                            AcornValue::Application(FunctionApplication {
                                function: Box::new(
                                    app.function.clone().insert_stack(stack_size, count),
                                ),
                                args,
                            })
                        }));
                    }
                }
                None
            }
            AcornValue::Binary(op, left, right) => {
                if let Some(extracted) = left.extract_one_match(stack_size) {
                    Some(in_context(extracted, |result, count| {
                        AcornValue::Binary(
                            *op,
                            Box::new(result),
                            Box::new(right.clone().insert_stack(stack_size, count)),
                        )
                    }))
                } else {
                    right.extract_one_match(stack_size).map(|extracted| {
                        in_context(extracted, |result, count| {
                            AcornValue::Binary(
                                *op,
                                Box::new(left.clone().insert_stack(stack_size, count)),
                                Box::new(result),
                            )
                        })
                    })
                }
            }
            AcornValue::IfThenElse(cond, yes, no) => {
                let parts = [cond, yes, no];
                for (i, part) in parts.iter().enumerate() {
                    if let Some(extracted) = part.extract_one_match(stack_size) {
                        return Some(in_context(extracted, |result, count| {
                            let mut values: Vec<_> = parts
                                .iter()
                                .map(|part| {
                                    Box::new((*part).clone().insert_stack(stack_size, count))
                                })
                                .collect();
                            values[i] = Box::new(result);
                            let mut values = values.into_iter();
                            AcornValue::IfThenElse(
                                values.next().unwrap(),
                                values.next().unwrap(),
                                values.next().unwrap(),
                            )
                        }));
                    }
                }
                None
            }
            AcornValue::Try(value, t) => value.extract_one_match(stack_size).map(|extracted| {
                in_context(extracted, |result, _| {
                    AcornValue::Try(Box::new(result), t.clone())
                })
            }),
            AcornValue::Not(value) => value.extract_one_match(stack_size).map(|extracted| {
                in_context(extracted, |result, _| AcornValue::Not(Box::new(result)))
            }),
            _ => None,
        }
    }

    pub(crate) fn compare_match_arms(left: &Self, right: &Self) -> bool {
        matches!(left, Self::Match(..)) || matches!(right, Self::Match(..))
    }

    /// For a Boolean context C, an exhaustive match is equivalent to the conjunction
    /// of forall(case variables) { scrutinee = pattern -> C(case result) }.
    /// Keep quantifiers in their original scope; only lift matches within that scope.
    pub fn replace_match(self, stack_size: AtomId) -> Result<AcornValue, String> {
        if !self.contains_match() {
            return Ok(self);
        }
        if !self.is_bool_type() {
            return Err("match lowering requires a Boolean context".to_string());
        }
        match self {
            AcornValue::Binary(op, left, right)
                if left.is_bool_type()
                    && !(matches!(op, BinaryOp::Equals | BinaryOp::NotEquals)
                        && Self::compare_match_arms(&left, &right)) =>
            {
                Ok(AcornValue::Binary(
                    op,
                    Box::new(left.replace_match(stack_size)?),
                    Box::new(right.replace_match(stack_size)?),
                ))
            }
            AcornValue::Try(value, ty) => Ok(AcornValue::Try(
                Box::new(value.replace_match(stack_size)?),
                ty,
            )),
            AcornValue::Not(value) => {
                Ok(AcornValue::Not(Box::new(value.replace_match(stack_size)?)))
            }
            AcornValue::ForAll(vars, value) => {
                let new_stack_size = stack_size + vars.len() as AtomId;
                Ok(AcornValue::ForAll(
                    vars,
                    Box::new(value.replace_match(new_stack_size)?),
                ))
            }
            AcornValue::Exists(vars, value) => {
                let new_stack_size = stack_size + vars.len() as AtomId;
                Ok(AcornValue::Exists(
                    vars,
                    Box::new(value.replace_match(new_stack_size)?),
                ))
            }
            AcornValue::IfThenElse(cond, yes, no) => Ok(AcornValue::IfThenElse(
                Box::new(cond.replace_match(stack_size)?),
                Box::new(yes.replace_match(stack_size)?),
                Box::new(no.replace_match(stack_size)?),
            )),
            value => {
                let (scrutinee, cases) = value.extract_one_match(stack_size).ok_or_else(|| {
                    "match inside a higher-order function cannot be normalized yet".to_string()
                })?;
                if cases.is_empty() {
                    return Err("match must contain at least one case".to_string());
                }
                let mut conjuncts = Vec::with_capacity(cases.len());
                for (vars, pattern, result) in cases {
                    let count = vars.len() as AtomId;
                    let condition = AcornValue::equals(
                        scrutinee.clone().insert_stack(stack_size, count),
                        pattern,
                    );
                    let implication = AcornValue::implies(condition, result)
                        .expand_lambdas(stack_size + count)
                        .replace_match(stack_size + count)?;
                    conjuncts.push(AcornValue::forall(vars, implication));
                }
                Ok(AcornValue::reduce(BinaryOp::And, conjuncts))
            }
        }
    }

    /// Replaces some constants in this value with other values.
    /// 'replacer' tells us what value a constant should be replaced with, or None to not replace it.
    /// The callback receives the current binder depth and returns a value of the same type.
    /// It shifts closed definitions into that depth, but leaves variables already indexed in
    /// the enclosing context unchanged. Replacement values are traversed recursively too.
    pub fn replace_constants(
        &self,
        stack_size: AtomId,
        replacer: &impl Fn(&ConstantInstance, AtomId) -> Option<AcornValue>,
    ) -> AcornValue {
        match self {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => self.clone(),
            AcornValue::Application(fa) => {
                let new_function = fa.function.replace_constants(stack_size, replacer);
                let new_args = fa
                    .args
                    .iter()
                    .map(|x| x.replace_constants(stack_size, replacer))
                    .collect();
                AcornValue::Application(FunctionApplication {
                    function: Box::new(new_function),
                    args: new_args,
                })
            }
            AcornValue::Lambda(arg_types, value) => {
                let new_value =
                    value.replace_constants(stack_size + arg_types.len() as AtomId, replacer);
                AcornValue::Lambda(arg_types.clone(), Box::new(new_value))
            }
            AcornValue::Binary(op, left, right) => {
                let new_left = left.replace_constants(stack_size, replacer);
                let new_right = right.replace_constants(stack_size, replacer);
                AcornValue::Binary(*op, Box::new(new_left), Box::new(new_right))
            }
            AcornValue::Try(x, t) => AcornValue::Try(
                Box::new(x.replace_constants(stack_size, replacer)),
                t.clone(),
            ),
            AcornValue::Not(x) => {
                AcornValue::Not(Box::new(x.replace_constants(stack_size, replacer)))
            }
            AcornValue::ForAll(quants, value) => {
                let new_value =
                    value.replace_constants(stack_size + quants.len() as AtomId, replacer);
                AcornValue::ForAll(quants.clone(), Box::new(new_value))
            }
            AcornValue::Exists(quants, value) => {
                let new_value =
                    value.replace_constants(stack_size + quants.len() as AtomId, replacer);
                AcornValue::Exists(quants.clone(), Box::new(new_value))
            }
            AcornValue::Constant(c) => match replacer(c, stack_size) {
                Some(replacement) => replacement.replace_constants(stack_size, replacer),
                None => self.clone(),
            },
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.replace_constants(stack_size, replacer)),
                Box::new(if_value.replace_constants(stack_size, replacer)),
                Box::new(else_value.replace_constants(stack_size, replacer)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.replace_constants(stack_size, replacer);
                let new_cases = cases
                    .into_iter()
                    .map(|(new_vars, pattern, result)| {
                        let new_stack_size = stack_size + new_vars.len() as AtomId;
                        (
                            new_vars.clone(),
                            pattern.replace_constants(new_stack_size, replacer),
                            result.replace_constants(new_stack_size, replacer),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
        }
    }

    /// Returns an error string if this is not a valid top-level value.
    /// The types of variables should match the type of the quantifier they correspond to.
    pub fn validate(&self) -> Result<(), String> {
        let mut stack: Vec<AcornType> = vec![];
        self.validate_against_stack(&mut stack)
    }

    // Check domains before introducing each binder. In particular, a family
    // index may refer to an earlier argument but never to the argument itself.
    fn push_domains(stack: &mut Vec<AcornType>, domains: &[AcornType]) -> Result<(), String> {
        fn check(ty: &AcornType, stack: &mut Vec<AcornType>) -> Result<(), String> {
            match ty {
                AcornType::Index(v) => v.validate_against_stack(stack)?,
                AcornType::Data(_, args) => {
                    for arg in args {
                        check(arg, stack)?;
                    }
                }
                AcornType::Function(f) => {
                    for arg in &f.arg_types {
                        check(arg, stack)?;
                    }
                    check(&f.return_type, stack)?;
                }
                _ => {}
            }
            Ok(())
        }
        for domain in domains {
            check(domain, stack)
                .map_err(|e| format!("invalid domain for binder {}: {e}", stack.len()))?;
            stack.push(domain.clone());
        }
        Ok(())
    }

    fn validate_against_stack(&self, stack: &mut Vec<AcornType>) -> Result<(), String> {
        match self {
            AcornValue::Variable(i, var_type) => match stack.get(*i as usize) {
                Some(t) => {
                    if var_type == t {
                        Ok(())
                    } else {
                        Err(format!(
                            "variable {} has type {:?} but is used as type {:?}",
                            i, t, var_type
                        ))
                    }
                }
                None => Err(format!("variable {} is not in scope", i)),
            },
            AcornValue::Application(app) => {
                app.function.validate_against_stack(stack)?;
                for arg in &app.args {
                    arg.validate_against_stack(stack)?;
                }
                app.typecheck()
                    .map_err(|e| format!("{e} in application {self}"))
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                let original_len = stack.len();
                Self::push_domains(stack, args)?;
                let answer = value.validate_against_stack(stack);
                stack.truncate(original_len);
                answer
            }
            AcornValue::Binary(_, left, right) => {
                left.validate_against_stack(stack)?;
                right.validate_against_stack(stack)
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.validate_against_stack(stack)?;
                if_value.validate_against_stack(stack)?;
                else_value.validate_against_stack(stack)
            }
            AcornValue::Match(scrutinee, cases) => {
                if cases.is_empty() {
                    return Err("match must contain at least one case".to_string());
                }
                scrutinee.validate_against_stack(stack)?;
                let scrutinee_type = scrutinee.get_type();
                let mut result_type = None;
                for (new_vars, pattern, result) in cases {
                    let original_len = stack.len();
                    Self::push_domains(stack, new_vars)?;
                    let checked = pattern
                        .validate_against_stack(stack)
                        .and_then(|_| result.validate_against_stack(stack));
                    stack.truncate(original_len);
                    checked?;
                    if !pattern.is_type(&scrutinee_type) {
                        return Err(
                            "match pattern has a different type from its scrutinee".to_string()
                        );
                    }
                    let current_type = result.get_type();
                    if let Some(expected) = &result_type {
                        if expected != &current_type {
                            return Err("match cases must have the same result type".to_string());
                        }
                    } else {
                        result_type = Some(current_type);
                    }
                }
                Ok(())
            }
            AcornValue::Not(x) | AcornValue::Try(x, _) => x.validate_against_stack(stack),
            AcornValue::Constant(_) | AcornValue::Bool(_) => Ok(()),
        }
    }

    /// Search subexpressions without building an intermediate syntax tree.
    fn contains_value(&self, mut test: fn(&Self) -> bool) -> bool {
        self.visit_until(&mut test)
    }

    /// Walk in expression order until the visitor requests a stop.
    pub(crate) fn visit_until(&self, test: &mut impl FnMut(&Self) -> bool) -> bool {
        if test(self) {
            return true;
        }
        match self {
            Self::Match(scrutinee, cases) => {
                scrutinee.visit_until(test)
                    || cases.iter().any(|(_, pattern, value)| {
                        pattern.visit_until(test) || value.visit_until(test)
                    })
            }
            Self::Application(app) => app.iter_spine().any(|part| part.visit_until(test)),
            Self::Lambda(_, body)
            | Self::ForAll(_, body)
            | Self::Exists(_, body)
            | Self::Not(body)
            | Self::Try(body, _) => body.visit_until(test),
            Self::Binary(_, left, right) => left.visit_until(test) || right.visit_until(test),
            Self::IfThenElse(c, a, b) => {
                c.visit_until(test) || a.visit_until(test) || b.visit_until(test)
            }
            Self::Variable(..) | Self::Constant(..) | Self::Bool(_) => false,
        }
    }

    /// Whether a match remains anywhere in the value, including function arguments.
    pub fn contains_match(&self) -> bool {
        self.contains_value(|v| matches!(v, Self::Match(..)))
    }

    pub(crate) fn contains_lambda(&self) -> bool {
        self.contains_value(Self::is_lambda)
    }

    /// Visit every type-bearing location, including phantom actuals and match binders.
    pub fn all_types(&self, predicate: &impl Fn(&AcornType) -> bool) -> bool {
        match self {
            Self::Variable(_, ty) => predicate(ty),
            Self::Constant(c) => predicate(&c.instance_type) && c.params.iter().all(predicate),
            Self::Application(app) => {
                app.function.all_types(predicate)
                    && app.args.iter().all(|arg| arg.all_types(predicate))
            }
            Self::Lambda(types, body) | Self::ForAll(types, body) | Self::Exists(types, body) => {
                types.iter().all(predicate) && body.all_types(predicate)
            }
            Self::Binary(_, left, right) => left.all_types(predicate) && right.all_types(predicate),
            Self::Try(body, t) => predicate(t) && body.all_types(predicate),
            Self::Not(body) => body.all_types(predicate),
            Self::IfThenElse(condition, yes, no) => {
                condition.all_types(predicate)
                    && yes.all_types(predicate)
                    && no.all_types(predicate)
            }
            Self::Match(scrutinee, cases) => {
                scrutinee.all_types(predicate)
                    && cases.iter().all(|(types, pattern, result)| {
                        types.iter().all(predicate)
                            && pattern.all_types(predicate)
                            && result.all_types(predicate)
                    })
            }
            Self::Bool(_) => true,
        }
    }

    /// Includes phantom constant arguments and the types bound by match arms.
    pub fn all_type_variables(&self, check: &impl Fn(&TypeParam) -> bool) -> bool {
        self.all_types(&|ty| ty.all_type_variables(check))
    }

    pub fn has_type_variable(&self, name: &str) -> bool {
        !self.all_type_variables(&|param| param.name != name)
    }

    pub fn accepts_substitution(&self, substitutions: &HashMap<String, AcornType>) -> bool {
        self.accepts_substitution_in_scope(
            substitutions,
            &crate::proof_scope::ProofScope::default(),
        )
    }

    pub fn accepts_substitution_in_scope(
        &self,
        substitutions: &HashMap<String, AcornType>,
        scope: &crate::proof_scope::ProofScope,
    ) -> bool {
        self.all_types(&|ty| ty.accepts_substitution_in_scope(substitutions, scope))
    }

    /// Replace some parametric types with other types.
    pub fn instantiate(&self, params: &[(String, AcornType)]) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.instantiate(params))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.instantiate(params)),
                args: app.args.iter().map(|x| x.instantiate(params)).collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter()
                    .map(|x| x.instantiate(params))
                    .collect::<Vec<_>>(),
                Box::new(value.instantiate(params)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.instantiate(params)),
                Box::new(right.instantiate(params)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.instantiate(params)),
                Box::new(if_value.instantiate(params)),
                Box::new(else_value.instantiate(params)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.instantiate(params);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars.iter().map(|t| t.instantiate(params)).collect(),
                            pattern.instantiate(params),
                            result.instantiate(params),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Try(x, t) => {
                AcornValue::Try(Box::new(x.instantiate(params)), t.instantiate(params))
            }
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.instantiate(params))),
            AcornValue::Constant(c) => {
                let actual = c.instantiate(params);
                if matches!(&actual.name.local_name,LocalName::Unqualified(name) if name=="$index")
                {
                    if let [AcornType::Index(v)] = actual.params.as_slice() {
                        if v.is_type(&actual.instance_type) {
                            return (**v).clone();
                        }
                    }
                }
                AcornValue::Constant(actual)
            }
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// parametrize should only be called on concrete types.
    /// It replaces every data type with the given module and name with a type parameter.
    pub fn parametrize(&self, module: ModuleId, type_names: &[String]) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.parametrize(module, type_names))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.parametrize(module, type_names)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter()
                    .map(|x| x.parametrize(module, type_names))
                    .collect(),
                Box::new(value.parametrize(module, type_names)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.parametrize(module, type_names)),
                Box::new(right.parametrize(module, type_names)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.parametrize(module, type_names)),
                Box::new(if_value.parametrize(module, type_names)),
                Box::new(else_value.parametrize(module, type_names)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.parametrize(module, type_names);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars
                                .iter()
                                .map(|t| t.parametrize(module, type_names))
                                .collect(),
                            pattern.parametrize(module, type_names),
                            result.parametrize(module, type_names),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Try(x, t) => AcornValue::Try(
                Box::new(x.parametrize(module, type_names)),
                t.parametrize(module, type_names),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.parametrize(module, type_names))),
            AcornValue::Constant(c) => {
                AcornValue::Constant(c.map_types(|t| t.parametrize(module, type_names)))
            }
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Whether this value contains type variables or pending generic metadata.
    pub fn is_generic(&self) -> bool {
        match self {
            AcornValue::Variable(_, t) => t.is_generic(),
            AcornValue::Application(app) => {
                app.function.is_generic() || app.args.iter().any(|x| x.is_generic())
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                args.iter().any(|x| x.is_generic()) || value.is_generic()
            }
            AcornValue::Binary(_, left, right) => left.is_generic() || right.is_generic(),
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.is_generic() || if_value.is_generic() || else_value.is_generic()
            }
            AcornValue::Try(x, t) => t.is_generic() || x.is_generic(),
            AcornValue::Not(x) => x.is_generic(),
            AcornValue::Constant(c) => c.is_generic(),
            AcornValue::Bool(_) => false,
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.is_generic()
                    || cases.iter().any(|(new_vars, pattern, result)| {
                        new_vars.iter().any(AcornType::is_generic)
                            || pattern.is_generic()
                            || result.is_generic()
                    })
            }
        }
    }

    /// Whether any annotation or nested value contains an arbitrary type.
    pub fn has_arbitrary(&self) -> bool {
        match self {
            AcornValue::Variable(_, t) => t.has_arbitrary(),
            AcornValue::Application(app) => {
                app.function.has_arbitrary() || app.args.iter().any(|x| x.has_arbitrary())
            }
            AcornValue::Lambda(args, value)
            | AcornValue::ForAll(args, value)
            | AcornValue::Exists(args, value) => {
                args.iter().any(|x| x.has_arbitrary()) || value.has_arbitrary()
            }
            AcornValue::Binary(_, left, right) => left.has_arbitrary() || right.has_arbitrary(),
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.has_arbitrary() || if_value.has_arbitrary() || else_value.has_arbitrary()
            }
            AcornValue::Try(x, t) => t.has_arbitrary() || x.has_arbitrary(),
            AcornValue::Not(x) => x.has_arbitrary(),
            AcornValue::Constant(c) => c.has_arbitrary(),
            AcornValue::Bool(_) => false,
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.has_arbitrary()
                    || cases.iter().any(|(new_vars, pattern, result)| {
                        new_vars.iter().any(AcornType::has_arbitrary)
                            || pattern.has_arbitrary()
                            || result.has_arbitrary()
                    })
            }
        }
    }

    pub fn has_generic(&self) -> bool {
        self.is_generic()
    }

    /// Visit the types of a resolved value, including phantom parameters.
    /// This includes types of variables, constants, and the result types of function applications.
    pub fn for_each_type(&self, f: &mut impl FnMut(&AcornType)) {
        match self {
            AcornValue::Variable(_, var_type) => f(var_type),
            AcornValue::Application(app) => {
                app.function.for_each_type(f);
                for arg in &app.args {
                    arg.for_each_type(f);
                }
                let app_type = app.get_type();
                f(&app_type);
            }
            AcornValue::Lambda(arg_types, value) => {
                for arg_type in arg_types {
                    f(arg_type);
                }
                value.for_each_type(f);
            }
            AcornValue::ForAll(quant_types, value) | AcornValue::Exists(quant_types, value) => {
                for quant_type in quant_types {
                    f(quant_type);
                }
                value.for_each_type(f);
            }
            AcornValue::Binary(_, left, right) => {
                left.for_each_type(f);
                right.for_each_type(f);
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.for_each_type(f);
                if_value.for_each_type(f);
                else_value.for_each_type(f);
            }
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.for_each_type(f);
                for (new_vars, pattern, result) in cases {
                    for var_type in new_vars {
                        f(var_type);
                    }
                    pattern.for_each_type(f);
                    result.for_each_type(f);
                }
            }
            AcornValue::Try(x, t) => {
                f(t);
                x.for_each_type(f)
            }
            AcornValue::Not(x) => x.for_each_type(f),
            AcornValue::Constant(c) => {
                f(&c.instance_type);
                for ty in &c.params {
                    f(ty);
                }
            }
            AcornValue::Bool(_) => {}
        }
    }

    /// Apply a function to each constant in this value.
    pub fn for_each_constant(&self, f: &mut impl FnMut(&ConstantInstance)) {
        match self {
            AcornValue::Variable(_, _) | AcornValue::Bool(_) => {}
            AcornValue::Application(app) => {
                app.function.for_each_constant(f);
                for arg in &app.args {
                    arg.for_each_constant(f);
                }
            }
            AcornValue::Lambda(_, value)
            | AcornValue::ForAll(_, value)
            | AcornValue::Exists(_, value) => value.for_each_constant(f),
            AcornValue::Binary(_, left, right) => {
                left.for_each_constant(f);
                right.for_each_constant(f);
            }
            AcornValue::IfThenElse(cond, if_value, else_value) => {
                cond.for_each_constant(f);
                if_value.for_each_constant(f);
                else_value.for_each_constant(f);
            }
            AcornValue::Match(scrutinee, cases) => {
                scrutinee.for_each_constant(f);
                for (_, pattern, result) in cases {
                    pattern.for_each_constant(f);
                    result.for_each_constant(f);
                }
            }
            AcornValue::Not(x) | AcornValue::Try(x, _) => x.for_each_constant(f),
            AcornValue::Constant(c) => f(c),
        }
    }

    /// Collect complete resolved instances selected by the caller.
    pub fn find_constants(
        &self,
        filter: &impl Fn(&ConstantInstance) -> bool,
        output: &mut Vec<ConstantInstance>,
    ) {
        self.for_each_constant(&mut |c| {
            if filter(c) {
                output.push(c.clone());
            }
        });
    }

    /// Converts type variables in this value to fixed arbitrary types.
    pub fn to_arbitrary(&self) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => AcornValue::Variable(*i, var_type.to_arbitrary()),
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.to_arbitrary()),
                args: app.args.iter().map(|x| x.to_arbitrary()).collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter().map(|x| x.to_arbitrary()).collect(),
                Box::new(value.to_arbitrary()),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.to_arbitrary()),
                Box::new(right.to_arbitrary()),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.to_arbitrary()),
                Box::new(if_value.to_arbitrary()),
                Box::new(else_value.to_arbitrary()),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.to_arbitrary();
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars.iter().map(|t| t.to_arbitrary()).collect(),
                            pattern.to_arbitrary(),
                            result.to_arbitrary(),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Try(x, t) => AcornValue::Try(Box::new(x.to_arbitrary()), t.to_arbitrary()),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.to_arbitrary())),
            AcornValue::Constant(c) => AcornValue::Constant(c.map_types(AcornType::to_arbitrary)),
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Convert selected complete descriptors in every annotation, including match binders.
    pub fn genericize(&self, params: &[TypeParam]) -> AcornValue {
        self.genericize_selected(Some(params))
    }

    /// Convert every arbitrary annotation, including constant actuals and match binders.
    pub fn to_generic(&self) -> AcornValue {
        self.genericize_selected(None)
    }

    pub(crate) fn genericize_selected(&self, params: Option<&[TypeParam]>) -> AcornValue {
        match self {
            AcornValue::Variable(i, var_type) => {
                AcornValue::Variable(*i, var_type.genericize_selected(params))
            }
            AcornValue::Application(app) => AcornValue::Application(FunctionApplication {
                function: Box::new(app.function.genericize_selected(params)),
                args: app
                    .args
                    .iter()
                    .map(|x| x.genericize_selected(params))
                    .collect(),
            }),
            AcornValue::Lambda(args, value) => AcornValue::Lambda(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::ForAll(args, value) => AcornValue::ForAll(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::Exists(args, value) => AcornValue::Exists(
                args.iter().map(|x| x.genericize_selected(params)).collect(),
                Box::new(value.genericize_selected(params)),
            ),
            AcornValue::Binary(op, left, right) => AcornValue::Binary(
                *op,
                Box::new(left.genericize_selected(params)),
                Box::new(right.genericize_selected(params)),
            ),
            AcornValue::IfThenElse(cond, if_value, else_value) => AcornValue::IfThenElse(
                Box::new(cond.genericize_selected(params)),
                Box::new(if_value.genericize_selected(params)),
                Box::new(else_value.genericize_selected(params)),
            ),
            AcornValue::Match(scrutinee, cases) => {
                let new_scrutinee = scrutinee.genericize_selected(params);
                let new_cases = cases
                    .iter()
                    .map(|(new_vars, pattern, result)| {
                        (
                            new_vars
                                .iter()
                                .map(|t| t.genericize_selected(params))
                                .collect(),
                            pattern.genericize_selected(params),
                            result.genericize_selected(params),
                        )
                    })
                    .collect();
                AcornValue::Match(Box::new(new_scrutinee), new_cases)
            }
            AcornValue::Try(x, t) => AcornValue::Try(
                Box::new(x.genericize_selected(params)),
                t.genericize_selected(params),
            ),
            AcornValue::Not(x) => AcornValue::Not(Box::new(x.genericize_selected(params))),
            AcornValue::Constant(c) => AcornValue::Constant(c.genericize_selected(params)),
            AcornValue::Bool(_) => self.clone(),
        }
    }

    /// Negates a goal proposition and separates it into the types of its assumptions.
    /// (hypothetical, counterfactual)
    /// Hypotheticals are assumed to be true in a "by" block when proving something, in the
    /// sense that you can write more statements that depend on the hypotheticals.
    /// Counterfactuals are used by the prover to find a contradiction, but cannot be used
    /// in the direct reasoning of the code.
    pub fn negate_goal(self) -> (Option<AcornValue>, AcornValue) {
        match self {
            AcornValue::Binary(BinaryOp::Implies, left, right) => (Some(*left), right.negate()),
            _ => (None, self.negate()),
        }
    }

    /// Combine a bunch of values with the given binary operator.
    pub fn reduce(op: BinaryOp, args: Vec<AcornValue>) -> AcornValue {
        if args.is_empty() {
            panic!("cannot reduce with no arguments");
        }

        let mut answer = None;
        for arg in args {
            if let Some(a) = answer {
                answer = Some(AcornValue::Binary(op, Box::new(a), Box::new(arg)));
            } else {
                answer = Some(arg);
            }
        }
        answer.unwrap()
    }

    /// Borrow a constant's member name for receiver-style syntax.
    pub fn as_attribute(&self, receiver: &AcornType) -> Option<&str> {
        match self {
            Self::Constant(c) => c.as_attribute(receiver),
            _ => None,
        }
    }

    /// Compatibility lookup for members of concrete data types.
    pub fn is_member(&self, class: &AcornType) -> Option<String> {
        if !matches!(class, AcornType::Data(..)) {
            return None;
        }
        self.as_attribute(class).map(str::to_owned)
    }

    /// Borrow the complete canonical identity of a constant, including its class owner.
    pub fn constant_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Constant(c) => Some(c.global_name()),
            _ => None,
        }
    }

    /// Peel applications without copying their arguments or changing the checked head.
    pub(crate) fn unapply(&self) -> &Self {
        let mut value = self;
        while let Self::Application(app) = value {
            value = &app.function;
        }
        value
    }

    /// Borrow the identity only when the constant has no type arguments.
    pub fn simple_constant_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Constant(c) if c.params.is_empty() => Some(c.global_name()),
            _ => None,
        }
    }

    /// Borrow the canonical identity of a directly applied constant function.
    pub fn named_function_name(&self) -> Option<&GlobalName> {
        match self {
            Self::Application(app) => app.function.constant_name(),
            _ => None,
        }
    }

    /// Compatibility display accessor; use `constant_name` for semantic identity.
    pub fn as_name(&self) -> Option<(ModuleId, String)> {
        self.constant_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }

    /// Compatibility display accessor; use `named_function_name` for identity.
    pub fn is_named_function_call(&self) -> Option<(ModuleId, String)> {
        self.named_function_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }

    /// Compatibility display accessor; use `simple_constant_name` for identity.
    pub fn as_simple_constant(&self) -> Option<(ModuleId, String)> {
        self.simple_constant_name()
            .map(|name| (name.module_id, name.local_name.to_string()))
    }
}

#[cfg(test)]
#[test]
fn compare_nested_lambda_types_after_flattening() {
    let ty = AcornType::Bool;
    let value = AcornValue::Lambda(
        vec![ty.clone()],
        Box::new(AcornValue::Lambda(
            vec![ty.clone()],
            Box::new(AcornValue::Variable(1, ty.clone())),
        )),
    );
    assert!(value.is_type(&AcornType::functional(
        vec![ty.clone(), ty.clone()],
        ty.clone()
    )));
    assert!(!value.is_type(&AcornType::functional(vec![ty.clone()], ty)));
}

impl AcornValue {
    // A forwarded suffix can span several applications. Restrict the
    // retained prefix to terms without binders so it needs no reindexing.
    fn eta_prefix(types: &[AcornType], body: &Self, start: AtomId, direct: bool) -> Option<Self> {
        if !direct {
            if let Self::Application(app) = body {
                if app.args.len() == types.len()
                    && !matches!(app.function.as_ref(), Self::Application(_))
                {
                    return None;
                }
            }
        }
        let mut current = body;
        let mut suffix = types.len();
        while suffix > 0 {
            let Self::Application(call) = current else {
                return None;
            };
            let count = suffix.min(call.args.len());
            let (prefix, tail) = call.args.split_at(call.args.len() - count);
            suffix -= count;
            for (i, arg) in tail.iter().enumerate() {
                if !matches!(arg, Self::Variable(id,ty) if usize::from(*id)==usize::from(start)+suffix+i && ty==&types[suffix+i])
                {
                    return None;
                }
            }
            current = &call.function;
            if suffix == 0 {
                let mut captures = |v: &Self| {
                    matches!(v,Self::Variable(id,_) if *id>=start)
                        || matches!(
                            v,
                            Self::Lambda(..)
                                | Self::ForAll(..)
                                | Self::Exists(..)
                                | Self::Match(..)
                        )
                };
                if current.visit_until(&mut captures)
                    || prefix.iter().any(|v| v.visit_until(&mut captures))
                {
                    return None;
                }
                let f = Self::apply(current.clone(), prefix.to_vec());
                let ty = AcornType::functional(types.to_vec(), body.get_type());
                return f.is_type(&ty).then_some(f);
            }
        }
        None
    }
}

#[test]
fn eta_reduction_drops_only_a_forwarded_suffix() {
    let b = AcornType::Bool;
    let x = |i| AcornValue::Variable(i, AcornType::Bool);
    let f = AcornValue::constant(
        crate::module::ModuleId(2),
        "op".into(),
        vec![],
        AcornType::functional(vec![b.clone(); 2], b.clone()),
    );
    let forward = |a, c| AcornValue::apply(AcornValue::apply(f.clone(), vec![a]), vec![c]);
    let both = |v| AcornValue::lambda(vec![b.clone(); 2], v);
    assert_eq!(both(forward(x(0), x(1))).expand_lambdas(0), f);
    for body in [forward(x(1), x(0)), forward(x(0), x(0))] {
        assert_eq!(both(body.clone()).expand_lambdas(0), both(body));
    }
    let captured = AcornValue::lambda(vec![b], forward(x(0), x(0)));
    assert_eq!(captured.clone().expand_lambdas(0), captured);
}

#[test]
fn checked_domains_and_arguments_report_scope_and_type_errors() {
    use AcornType as T;
    use AcornValue as V;
    let idx = T::Index(Box::new(V::Variable(0, T::Bool)));
    let value = V::Bool(true);
    assert!(V::lambda(vec![idx.clone()], value.clone())
        .validate()
        .unwrap_err()
        .contains("not in scope"));
    assert!(V::lambda(vec![T::Bool, idx], value.clone())
        .validate()
        .is_ok());
    let fun = V::lambda(vec![T::Bool], value);
    let invalid = V::apply(fun.clone(), vec![fun]);
    let error = invalid.validate().unwrap_err();
    assert!(
        error.contains("argument 0") && error.contains("in application"),
        "{error}"
    );
}
