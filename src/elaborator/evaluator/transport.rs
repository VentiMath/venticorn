//! Construct an ordinary, independently type-checked value. Index equalities
//! remain separate obligations and never change the kernel's type equality.
use super::*;
use crate::atom::AtomId;
impl Evaluator<'_> {
    pub(crate) fn transport(
        &self,
        input: AcornValue,
        target: &AcornType,
        source: &dyn ErrorSource,
        level: AtomId,
        goals: &mut Vec<AcornValue>,
        depth: usize,
    ) -> elaboration::Result<AcornValue> {
        let original = input.get_type();
        if &original == target {
            return Ok(input);
        }
        if depth > 64 {
            return Err(source.error("transport exceeds the nesting limit"));
        }
        match (&original, target) {
            (AcornType::Data(a, x), AcornType::Data(b, y)) if a == b && x.len() == y.len() => {
                let fields = self
                    .bindings
                    .bindings_for_module(a.module_id, self.project)
                    .and_then(|owner| owner.structure_fields.get(a))
                    .ok_or_else(|| source.error("transport requires an unconstrained structure"))?;
                for (left, right) in x.iter().zip(y) {
                    if left == right {
                        continue;
                    }
                    let (AcornType::Index(v), AcornType::Index(w)) = (left, right) else {
                        return Err(source.error("transport cannot change type arguments"));
                    };
                    if v.get_type() != w.get_type() {
                        return Err(source.error("index types differ"));
                    }
                    let eq = AcornValue::equals(*v.clone(), *w.clone());
                    if !goals.contains(&eq) {
                        goals.push(eq)
                    }
                }
                let constructor = self
                    .direct_datatype_attribute(a, "new")
                    .ok_or_else(|| source.error("no structure constructor"))?
                    .resolve_constant(source, y.clone(), self.bindings.proof_scope())?;
                let AcornType::Function(sig) = constructor.get_type() else {
                    return Err(source.error("not a structure constructor"));
                };
                if sig.arg_types.len() != fields.len() {
                    return Err(source.error("incorrect number of structure fields"));
                }
                let mut args = Vec::with_capacity(fields.len());
                for (name, ty) in fields.iter().zip(&sig.arg_types) {
                    let v = self.evaluate_instance_attribute(source, input.clone(), name)?;
                    args.push(self.transport(v, ty, source, level, goals, depth + 1)?);
                }
                constructor.check_apply(args, Some(target), source)
            }
            (AcornType::Function(a), AcornType::Function(b))
                if a.arg_types.len() == b.arg_types.len() =>
            {
                let n = AtomId::try_from(a.arg_types.len())
                    .map_err(|_| source.error("too many arguments"))?;
                let inner = level
                    .checked_add(n)
                    .ok_or_else(|| source.error("too many nested arguments"))?;
                let mut args = Vec::new();
                for (i, (from, to)) in b.arg_types.iter().zip(&a.arg_types).enumerate() {
                    let var = AcornValue::Variable(level + i as AtomId, from.clone());
                    args.push(self.transport(var, to, source, inner, goals, depth + 1)?);
                }
                let applied = input
                    .insert_stack(level, n)
                    .check_apply(args, None, source)?;
                let body =
                    self.transport(applied, &b.return_type, source, inner, goals, depth + 1)?;
                Ok(AcornValue::lambda(b.arg_types.clone(), body))
            }
            _ => Err(source.error("transport requires matching structures or function signatures")),
        }
    }
}
