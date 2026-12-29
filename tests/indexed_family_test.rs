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
