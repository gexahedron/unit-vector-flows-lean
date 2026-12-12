module

public import JainFirst.Pairwise.VertexInvariantQuadratic
import all JainFirst.Pairwise.VertexInvariantQuadratic
import Lean

/-! Read back the two opposite entries of the same four-chord matrix at
each of the two indicated changes of order. Neither comparison is required
at an arbitrary assignment of edge values. -/

namespace JainFirst.Pairwise.VertexQuadratic

open GenericCirculation

set_option autoImplicit false

example {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)
    (v : V) (φ : Fin 3 ≃ G.Incident v)
    (D : Coeff E → Coeff E → Coeff E → (Bool × Bool) → (Bool × Bool) → Coeff E)
    (a b : Fin 3 → ZMod 2) :
    let q := fun x y z ↦ D x y z (true, false) (false, false) * D x y z (false, false) (true, false)
    let f := fun i ↦ (circulation G hb (φ i).val.1 : Coeff E)
    (∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → q x y z = sixTerms a b x y z) →
    q (f 0) (f 1) (f 2) = q (f 1) (f 0) (f 2) →
    q (f 0) (f 1) (f 2) = q (f 0) (f 2) (f 1) →
    f 0 * f 1 * f 2 * q (f 0) (f 1) (f 2) ∈
      ({0, f 0 ^ 2 + f 0 * f 1 + f 1 ^ 2} : Set (Coeff E)) := by
  intro q _ hs
  exact vertex_numerator G hb v φ q ⟨a, b, hs⟩

end JainFirst.Pairwise.VertexQuadratic

#check @JainFirst.Pairwise.VertexQuadratic.invariant_quadratic
#check @JainFirst.Pairwise.VertexQuadratic.vertex_numerator

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.VertexInvariantQuadratic
  let required : Array Name := #[`JainFirst.Pairwise.VertexQuadratic.invariant_quadratic, `JainFirst.Pairwise.VertexQuadratic.vertex_numerator]
  unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
      env.imports.any (fun i ↦ i.module == owner && i.isExported) do
    throwError "need direct public and import-all views of the implementation"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if full.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  for head in required do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public theorem from the expected origin: {head}"
    let some (.thmInfo info) := full.find? head
      | throwError m!"expected a theorem: {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"VERTEX_QUADRATIC_AXIOMS {row.compress}"
  logInfo m!"VERTEX_QUADRATIC_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
