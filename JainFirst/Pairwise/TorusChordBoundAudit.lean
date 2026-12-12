module

public import JainFirst.Pairwise.TorusChordBound
import all JainFirst.Pairwise.TorusChordBound
import Lean

/-! Inspect one common neighbourhood with an independently chosen
reference structure for each nearby Hamiltonian, and all declarations. -/

namespace JainFirst.Pairwise

open Filter Set TauCeti Floer Floer.V4 Floer.SplitProduct TrineAmbient
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ U : Set (Dart E → Vec3), IsOpen U ∧ splitTorusAxes G φ ε ∈ U ∧
      ∀ b ∈ U, ∀ P : StripData (sphereProductForm (Dart E)),
        Finite (HamiltonianChord (sphereHeightStripData P b) G.vertexConstraint
          (edgeStage (∅ : Finset E))) ∧
        Nat.card (HamiltonianChord (sphereHeightStripData P b) G.vertexConstraint
          (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V := by
  obtain ⟨U, hU, ho, ha⟩ := mem_nhds_iff.mp (nearby_torus_chord_bound G φ D ε hH hε hπ)
  exact ⟨U, ho, ha, fun b hb P ↦ hU hb (sphereHeightStripData P b) (fun _ _ ↦ rfl)⟩

end JainFirst.Pairwise

#check @JainFirst.Floer.V4.sphereHeight_nearby_chord_embedding
#check @JainFirst.Pairwise.nearby_torus_chord_bound

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.TorusChordBound
  let required : Array Name := #[`JainFirst.Floer.V4.sphereHeight_nearby_chord_embedding, `JainFirst.Pairwise.nearby_torus_chord_bound]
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
    logInfo m!"TORUS_CHORD_BOUND_AXIOMS {row.compress}"
  logInfo m!"TORUS_CHORD_BOUND_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
