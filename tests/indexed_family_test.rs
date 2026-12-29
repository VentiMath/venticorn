use venticorn::environment::Environment;

#[test]
fn families_distinguish_index_types_and_values_in_declaration_order() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom\ntype Matrix[T, r: Nat, c: Nat]: axiom");
    env.add("let k: Nat = axiom\nlet j: Nat = axiom\nlet x: Fin[k] = axiom");
    env.add("let y: Fin[k] = x\nlet a: Matrix[Bool, k, j] = axiom");
    for text in [
        "let bad: Fin[j] = x",
        "let bad: Fin[Nat] = axiom",
        "let bad: Fin[true] = axiom",
        "let bad: Matrix[Bool, j, k] = a",
        "let bad: Matrix[k, k, j] = axiom",
        "theorem bad(n: Nat, z: Fin[n]) { z = x }",
        "theorem bad(z: Fin[n], n: Nat) { z = z }",
        "theorem bad(n: Nat, m: Nat, z: Fin[n], w: Fin[m]) { z = w }",
    ] {
        env.bad(text);
    }
    env.add("theorem goal(n: Nat, z: Fin[n]) { z = z }");
    env.add("theorem same(n: Nat, z: Fin[n], w: Fin[n]) { z = w implies w = z }");
    env.bad("let leak: Fin[n] = axiom");
}

#[test]
fn indexed_fields_and_constructors_preserve_the_receiver_family() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\nlet k: Nat = axiom\nlet j: Nat = axiom");
    env.add("structure Zmod[k: Nat] {\n value: Nat\n}");
    env.add("structure Vector[T, n: Nat] {\n value: T\n modulus: Zmod[n]\n}");
    env.add("let a: Zmod[k] = Zmod[k].new(j)");
    env.add("let b: Vector[Bool, k] = Vector[Bool, k].new(true, a)");
    env.add("theorem round_trip(n: Nat, x: Nat) { Zmod[n].new(x).value = x }");
    env.bad("let wrong: Zmod[j] = b.modulus");
    env.bad("let wrong: Zmod[k] = Zmod[Nat].new(j)");
    env.bad("let wrong: Zmod[k] = Zmod.new[Nat](j)");
    env.bad("structure Bad[b: Bool] {\n field: Zmod[b]\n}");
    env.add("structure Fin[n: Nat] {\n value: Nat\n} constraint { value = value }");
    env.add("theorem member(n: Nat, x: Fin[n]) { x.value = x.value }");
    env.bad("let wrong: Fin[k] = Fin[k].new(j)");
}

#[test]
fn indexed_attributes_require_typed_binders_and_share_one_receiver() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\nlet k: Nat = axiom\nlet j: Nat = axiom\nstructure Zmod[k: Nat] {\n value: Nat\n}");
    for header in ["Zmod[k]", "Zmod[k: Bool]", "Zmod[T]", "Zmod[Nat]"] {
        env.bad(&format!(
            "attributes {header} {{\n let wrong: Bool = axiom\n}}"
        ));
    }
    env.add("attributes Zmod[k: Nat] {\n let zero: Zmod[k] = axiom\n define add(self, other: Zmod[k]) -> Zmod[k] { self }\n let witness: Zmod[k] satisfy { witness = Zmod[k].zero }\n let pick(other: Zmod[k]) -> result: Zmod[k] satisfy { result = Zmod[k].zero }\n}");
    env.add("let x: Zmod[k] = Zmod[k].zero\nlet y: Zmod[k] = x.add(Zmod[k].pick(x))");
    env.bad("let wrong: Zmod[k] = x.add(Zmod[j].zero)");
    env.add("let z: Nat = k");
}

#[test]
fn value_parameters_precede_ordinary_arguments_and_specialize_the_result() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Indexed[n: Nat]: axiom");
    env.add("theorem all_true(n: Nat) { true }");
    env.add("theorem goal[T](n: Nat, x: T, y: Indexed[n]) { x = x and y = y }");
    env.add("define pick[T](n: Nat, x: T, y: Indexed[n]) -> Indexed[n] { y }");
    env.add("define default(n: Nat) -> Indexed[n] { axiom }");
    env.add("let select[T](n: Nat, value: T, x: Indexed[n]) -> y: Indexed[n] satisfy { y = x }");
    env.add("theorem use_all_true(n: Nat) { all_true(n) }");
    env.add("theorem use_goal(n: Nat, x: Indexed[n]) { goal[Bool](n, true, x) }");
    env.add("theorem use_pick(n: Nat, x: Indexed[n]) { pick[Bool](n, true, x) = x }");
    env.add("theorem use_default(n: Nat) { default(n) = default(n) }");
    env.add("theorem use_select(n: Nat, x: Indexed[n]) { select[Bool](n, true, x) = x }");
    env.add("let k: Nat = axiom\nlet j: Nat = axiom\nlet z: Indexed[k] = default(k)");
    env.add("let chosen: Indexed[k] = pick(k,true,z)");
    env.bad("let wrong: Indexed[j] = pick[Bool](j,true,z)");
    env.bad("let wrong: Indexed[j] = select[Bool](k,true,z)");
    env.bad("let wrong: Indexed[k] = default(true)");
}

#[test]
fn attributes_use_the_receiver_index_as_a_value() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\nstructure Fin[n: Nat] {\n value: Nat\n}");
    env.add("let choose_self(n: Nat, x: Fin[n]) -> result: Fin[n] satisfy { result = x }");
    env.add("attributes Fin[n: Nat] {\n define bound(self) -> Nat { n }\n define again(self) -> Fin[n] { choose_self(n, self) }\n}");
    env.add("theorem goal(n: Nat, x: Fin[n]) { x.bound = n and x.again = x }");
    env.bad("let bad: Nat = n");
    env.bad("attributes Fin[m: Nat] {\n define wrong(self) -> Bool { m }\n}");
}

#[test]
fn constrained_indexed_modules_check_later_projections_and_witness_types() {
    let mut p = venticorn::project::Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
inductive Option[T] {
    none
    some(T)
}
let some[T] = Option.some[T]
let none[T] = Option.none[T]
type Nat: axiom
let lt: (Nat,Nat) -> Bool = axiom
structure Fin[n: Nat] {
    value: Nat
} constraint { lt(value,n) }
let choose_self(n: Nat, x: Fin[n]) -> result: Fin[n] satisfy { result = x }
theorem goal(n: Nat, x: Fin[n]) { choose_self(n,x) = x }
"#,
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(env.iter_goals().count(), 2);
    for node in env.iter_goals() {
        node.goal().unwrap().value().validate().unwrap();
    }
}

#[allow(dead_code)]
#[path = "support/proof.rs"]
mod proof;

#[test]
fn dependent_witness_proves_identity_in_the_declared_fiber() {
    proof::verify_succeeds("type Nat: axiom\nstructure Fin[n: Nat] {\n value: Nat\n}\nlet choose_self(n: Nat, x: Fin[n]) -> result: Fin[n] satisfy { result = x }\ntheorem goal(n: Nat, x: Fin[n]) { choose_self(n,x) = x }");
}
#[test]
fn independent_indices_do_not_create_equal_values() {
    proof::verify_fails("type Nat: axiom\nstructure Fin[n: Nat] {\n value: Nat\n}\ntheorem goal(n: Nat, x: Fin[n], y: Fin[n]) { x = y }");
}
#[test]
fn projection_and_bound_are_specialized_to_the_same_index() {
    proof::verify_succeeds("type Nat: axiom\nstructure Zmod[k: Nat] {\n value: Nat\n}\nattributes Zmod[k: Nat] {\n define bound(self) -> Nat { k }\n}\ntheorem goal(k: Nat, x: Nat) { Zmod[k].new(x).value = x and Zmod[k].new(x).bound = k }");
}

#[test]
fn constrained_witness_proves_identity_with_no_total_constructor() {
    proof::verify_succeeds("type Nat: axiom\nlet lt: (Nat,Nat) -> Bool = axiom\nstructure Fin[n: Nat] {\n value: Nat\n} constraint { lt(value,n) }\nlet choose_self(n: Nat, x: Fin[n]) -> result: Fin[n] satisfy { result = x }\ntheorem goal(n: Nat, x: Fin[n]) { choose_self(n,x) = x }");
}
#[test]
fn partial_applications_rebase_only_the_remaining_formals() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom\nlet k: Nat = axiom\nlet j: Nat = axiom");
    env.add("define right(n: Nat,m: Nat, x: Fin[n],y: Fin[m]) -> Fin[m] { y }");
    env.add("let a: Fin[k] = axiom\nlet b: Fin[j] = axiom");
    env.add("let chosen: Fin[j] = right(k)(j)(a,b)");
    env.bad("let wrong: Fin[k] = right(k)(j)(a,b)");
    env.bad("let wrong: Fin[j] = right(k)(j)(b,a)");
}

const CHECKED:&str="inductive Option[T] {\n none\n some(T)\n}\ntype Nat: axiom\nlet lt: (Nat,Nat) -> Bool = axiom\nstructure Fin[n: Nat] {\n value: Nat\n} constraint { lt(value,n) }\n";
#[test]
fn checked_projection_requires_a_successful_result() {
    proof::verify_succeeds(&format!("{CHECKED}theorem goal(n: Nat, x: Nat, y: Fin[n]) {{ Fin[n].new(x) = Option.some(y) implies y.value = x }}"));
    let mut env = Environment::new_test();
    env.add(CHECKED);
    env.bad("theorem wrong(m: Nat, n: Nat, x: Nat, y: Fin[n]) { Fin[m].new(x) = Option.some(y) implies y.value = x }");
}
#[test]
fn the_index_is_the_actual_constraint_operand() {
    proof::verify_succeeds(&format!(
        "{CHECKED}theorem goal(n: Nat, y: Fin[n]) {{ lt(y.value,n) }}"
    ));
}

#[test]
fn checked_reconstruction_identifies_objects_by_all_their_fields() {
    proof::verify_succeeds(&format!(
        "{CHECKED}theorem goal(n: Nat, x: Fin[n], y: Fin[n]) {{ x.value = y.value implies x = y }}"
    ));
}

#[test]
fn indexed_instances_specialize_their_members_at_each_value() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\nstructure Zmod[k: Nat] {\n value: Nat\n}\ntypeclass A: AddGroup {\n zero: A\n}");
    env.bad("instance Zmod[T]: AddGroup {\n let zero: Nat = axiom\n}");
    env.bad("instance Zmod[k: Nat]: AddGroup {\n let zero: Nat = k\n}");
    env.bad("instance Zmod[k: Nat]: AddGroup");
    env.add("instance Zmod[k: Nat]: AddGroup {\n let zero: Zmod[k] = Zmod[k].new(k)\n}");
    env.add("define use_add_group[A: AddGroup](x: A) -> A { x }\nlet k: Nat = axiom\nlet x: Zmod[k] = axiom\nlet y: Zmod[k] = use_add_group(x)");
    env.bad("instance Zmod[n: Nat]: AddGroup");
    env.bad("let leak: Nat = n");
}

#[test]
fn bounded_instance_membership_is_conditional_on_the_actual_type() {
    let mut env = Environment::new_test();
    env.add("typeclass F: Field {\n one: F\n}\ntypeclass G: Group {\n id: G\n}\ntype Foo: axiom\ntype Bar: axiom\nlet foo_one: Foo = axiom\ninstance Foo: Field {\n let one: Foo = foo_one\n}");
    env.add("structure NonZero[T] {\n value: T\n}\ninstance NonZero[F: Field]: Group {\n let id: NonZero[F] = NonZero[F].new(Field.one[F])\n}");
    env.add("define use_group[G: Group](x: G) -> G { x }\nlet good: NonZero[Foo] = axiom\nlet bad: NonZero[Bar] = axiom\nlet used: NonZero[Foo] = use_group(good)");
    env.bad("let wrong: NonZero[Bar] = use_group(bad)");
    env.bad("let wrong: NonZero[Bar] = NonZero[Bar].id");
}

#[test]
fn index_type_is_instantiated_with_the_preceding_type_argument() {
    let mut env = Environment::new_test();
    env.add("type Set[T]: axiom\ntype Fiber[T, a: Set[T]]: axiom\nlet u: Set[Bool] = axiom\ntype Item: axiom");
    env.add("let v: Fiber[Bool, u] = axiom");
    env.bad("let wrong: Fiber[Item, u] = axiom");
    env.bad("type Forward[a: Set[T], T]: axiom");
}

#[test]
fn inference_rejects_mismatched_family_indices_and_unrelated_values() {
    let mut e = Environment::new_test();
    e.add("type Set[T]: axiom\ntype Sub[T,a: Set[T]]: axiom\nlet u: Set[Bool] = axiom\nlet v: Set[Bool] = axiom\nlet x: Sub[Bool,u] = axiom\nlet y: Sub[Bool,v] = axiom");
    e.add("define same[T](a: Set[T], left: Sub[T,a],right: Sub[T,a]) -> Bool { left = right }");
    e.add("let ok: Bool = same(u,x,x)");
    e.bad("let bad: Bool = same(u,x,y)");
    e.bad("let wrong: Bool = same[Bool](v,x,x)");
}

#[test]
fn a_nested_union_predicate_leaves_a_specialized_instance_obligation() {
    let mut project = venticorn::project::Project::new_mock();
    project.mock(
        "/mock/main.ac",
        r#"
structure Set[T] {
    contains: T -> Bool
}

define big_union_contains[T](c: Set[T] -> Bool, x: T) -> Bool {
    exists(s: Set[T]) {
        c(s) and s.contains(x)
    }
}

define big_union[T](c: Set[T] -> Bool) -> Set[T] {
    Set[T].new(big_union_contains(c))
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_big_union(c: Set[T] -> Bool) {
        (forall(s: Set[T]) { c(s) implies T.is_open(s) })
            implies T.is_open(big_union(c))
    }
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

instance Subspace[T: TopologicalSpace, a: Set[T]]: TopologicalSpace {
    let is_open: Set[Subspace[T, a]] -> Bool = function(u: Set[Subspace[T, a]]) {
        exists(v: Set[T]) {
            T.is_open(v) and u = Set[Subspace[T, a]].new(function(x: Subspace[T, a]) {
                v.contains(x.value)
            })
        }
    }
}
"#,
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let mut goals = env.iter_goals();
    let law = goals.next().unwrap().goal().unwrap();
    assert!(goals.next().is_none());
    law.value().validate().unwrap();
    assert!(!law.value().is_generic());
    let mut unions = vec![];
    law.value().find_constants(
        &|c| c.name.local_name.to_string() == "big_union",
        &mut unions,
    );
    assert_eq!(unions.len(), 1, "{}", law.value());
}

#[test]
fn later_family_parameters_see_only_the_prefix() {
    let mut e = Environment::new_test();
    e.add("type Nat: axiom\ntype Fin[n: Nat]: axiom\nlet k: Nat = axiom\nlet j: Nat = axiom\nlet a: Fin[k] = axiom\nlet b: Fin[j] = axiom");
    e.bad("type Future[x: Fin[n], n: Nat]: axiom");
    e.bad("type Cycle[n: Fin[n]]: axiom");
    e.add("type At[n: Nat, x: Fin[n]]: axiom\nlet val: At[k,a] = axiom");
    e.bad("let wrong: At[j,a] = axiom");
    e.bad("let wrong: At[k,b] = axiom");
    e.bad("let leaked: Fin[n] = axiom");
    e.add("let ok: At[j,b] = axiom");
}

#[test]
fn a_witness_for_one_fiber_cannot_establish_a_claim_for_another() {
    proof::verify_fails("type Nat: axiom\nstructure Box[n: Nat] {\n value: Nat\n}\nlet ok: Nat -> Bool = axiom\naxiom law(n: Nat, b: Box[n]) { ok(b.value) }\ntheorem wrong(k: Nat, b: Box[k], m: Nat) { ok(m) }");
}

#[test]
fn nested_constraints_see_only_prior_family_indices() {
    let mut env = Environment::new_test();
    env.add(
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure NestedSubspace[T: TopologicalSpace, a: Set[T], u: Set[Subspace[T, a]]] {
    point: Subspace[T, a]
} constraint {
    u.contains(point)
}
"#,
    );
    env.bad("let leak: Subspace[T, a] = axiom");
}

#[test]
fn types_must_precede_value_indices_even_if_later_types_are_independent() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("type OutOfOrder[n: Nat, T]: axiom");
    env.add("type InOrder[T, n: Nat]: axiom");
}

#[test]
fn function_indices_cannot_capture_an_unrelated_result_index() {
    let mut env = Environment::new_test();
    env.add(
        "type Nat: axiom\ntype Fin[n: Nat]: axiom\ntype Fiber[n: Nat, f: Bool -> Fin[n]]: axiom",
    );
    env.add("let k: Nat = axiom\nlet j: Nat = axiom\nlet f: Bool -> Fin[k] = axiom");
    env.add("let ok: Fiber[k, f] = axiom");
    env.bad("let bad: Fiber[j, f] = axiom");
}

#[test]
fn brackets_on_value_declarations_bind_types_only() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom");
    for text in [
        "theorem old[n: Nat] { true }",
        "let old[n: Nat]: Fin[n] = axiom",
        "define old[T, n: Nat](x: T) -> T { x }",
        "let old[n: Nat](x: Fin[n]) -> y: Fin[n] satisfy { x = y }",
    ] {
        env.bad(text);
    }
    env.add("theorem ok(n: Nat, x: Fin[n]) { x = x }");
}

#[test]
fn returning_a_curried_function_cannot_exchange_outer_indices() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom");
    env.bad("define wrong(n: Nat, m: Nat) -> Fin[n] -> Bool -> Fin[m] { function(x: Fin[n]) { function(y: Bool) { x } } }");
}

#[test]
fn a_match_payload_retains_the_scrutinees_index() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom\ninductive Maybe[T] {\n none\n some(T)\n}");
    env.add("define unwrap(n: Nat, x: Maybe[Fin[n]], fallback: Fin[n]) -> Fin[n] { match x { Maybe.none { fallback } Maybe.some(t) { t } } }");
    env.bad("define bad(n: Nat, m: Nat, x: Maybe[Fin[n]], fallback: Fin[m]) -> Fin[m] { match x { Maybe.none { fallback } Maybe.some(t) { t } } }");
}

#[test]
fn enclosing_family_indices_remain_available_in_nested_proof_blocks() {
    let mut p = venticorn::project::Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
structure Set[T] {
    contains: T -> Bool
}

define big_union_contains[T](c: Set[T] -> Bool, x: T) -> Bool {
    exists(s: Set[T]) {
        c(s) and s.contains(x)
    }
}

define big_union[T](c: Set[T] -> Bool) -> Set[T] {
    Set[T].new(big_union_contains(c))
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_big_union(c: Set[T] -> Bool) {
        (forall(s: Set[T]) { c(s) implies T.is_open(s) })
            implies T.is_open(big_union(c))
    }
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) -> Bool {
    exists(v: Set[T]) {
        T.is_open(v) and u = Set[Subspace[T, a]].new(function(x: Subspace[T, a]) {
            v.contains(x.value)
        })
    }
}

axiom subspace_open_big_union[T: TopologicalSpace](a: Set[T]) {
    forall(c: Set[Subspace[T, a]] -> Bool) {
        (forall(s: Set[Subspace[T, a]]) {
            c(s) implies subspace_open(a, s)
        }) implies subspace_open(a, big_union(c))
    }
}

instance Subspace[T: TopologicalSpace, a: Set[T]]: TopologicalSpace {
    let is_open: Set[Subspace[T, a]] -> Bool = function(u: Set[Subspace[T, a]]) {
        subspace_open(a, u)
    }
} by {
    forall(c: Set[Subspace[T, a]] -> Bool) {
        if forall(s: Set[Subspace[T, a]]) { c(s) implies subspace_open(a, s) } {
            subspace_open(a, big_union(c))
        }
    }
}
"#,
    );
    let id = p.expect_ok("main");
    assert!(p.get_env_by_id(id).unwrap().iter_goals().count() > 1);
}

#[test]
fn constructor_indices_follow_the_actual_argument_under_partial_application() {
    let mut env = Environment::new_test();
    env.add("type Size: axiom\ntype Boxed[n: Size]: axiom\nlet suc: Size -> Size = axiom\nlet n: Size = axiom\nlet m: Size = axiom");
    env.add("define second(i: Size, j: Size, x: Boxed[suc(j)]) -> Boxed[suc(j)] { x }");
    env.add("let val: Boxed[suc(m)] = axiom");
    env.add("let correct: Boxed[suc(m)] = second(n)(m)(val)");
    env.bad("let mismatch: Boxed[suc(n)] = second(n)(m)(val)");
    env.bad("let wrong: Boxed[suc(m)] = second(m)(n)(val)");
}

#[test]
fn transport_hint_requires_matching_non_index_parameters() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\nstructure Box[T, n: Nat] {\n value: T\n}\nlet m: Nat = axiom\nlet n: Nat = axiom\nlet x: Box[Bool, m] = axiom");
    assert!(env.bad("let y: Box[Bool, n] = x").contains("transport"));
    assert!(!env.bad("let y: Box[Nat, n] = x").contains("transport"));
}

#[test]
fn numeral_led_family_indices_are_values_with_checked_types() {
    let mut env = Environment::new_test();
    env.add("inductive Nat {\n 0\n suc(Nat)\n}\nnumerals Nat\ntype Fin[n: Nat]: axiom");
    env.add("let x: Fin[0.suc] = axiom\nlet y: Fin[Nat.suc(0)] = x");
    env.bad("let bad: Fin[0] = x");
    env.bad("let bad: Fin[true] = x");
}
