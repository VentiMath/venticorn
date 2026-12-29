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
