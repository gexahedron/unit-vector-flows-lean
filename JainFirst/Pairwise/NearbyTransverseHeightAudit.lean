module

public import JainFirst.Pairwise.NearbyTransverseHeight
import all JainFirst.Pairwise.NearbyTransverseHeight
import Lean

/-! Read back both hypotheses for the ordinary and image-end selector
on exactly the chosen axes, with one supplied family of references. -/

namespace JainFirst.Pairwise

open Filter Set TauCeti Floer Floer.V4 GraphTrace
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

example {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq E] [Countable κ]
    (G : Graph V E) (φ : κ → ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (ref : Finset E × Bool → StripData (sphereProductForm (Dart E))) :
    ∃ U ∈ 𝓝 (0 : Dart E → Vec3), ∀ a₀ ∈ U, ∀ O ∈ 𝓝 a₀,
      ∃ a ∈ O, ∀ j (i : Finset E × Bool),
        NondegenerateChordEndpoints
          (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1) (sphereHeightStripData (ref i) a)
          (vertexBraneParam G (φ j)) (nativeTraceEndStageParam hR hsmall e i) ∧
        Finite (HamiltonianChord (sphereHeightStripData (ref i) a)
          G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall e i))) := by
  obtain ⟨U, ho, hz, hp⟩ :=
    exists_common_nearby_end_height G φ hR hsmall e (ref (∅, false))
  refine ⟨U, ho.mem_nhds hz, ?_⟩
  intro a₀ ha₀ O hO
  obtain ⟨a, ha, h⟩ := hp a₀ ha₀ O hO
  refine ⟨a, ha.2, fun j i ↦ ⟨h j i (ref i), ?_⟩⟩
  rw [← range_vertexBraneParam G (φ j)]
  exact finite_chords_of_nondegenerate_endpoints _
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate _ _
    (contMDiff_vertexBraneParam G (φ j)).continuous
    (contMDiff_nativeTraceEndStageParam hR hsmall e i).continuous (h j i (ref i))

end JainFirst.Pairwise

#check @JainFirst.Floer.V4.exists_nearby_simultaneous_height
#check @JainFirst.Pairwise.exists_common_nearby_end_height
#check @JainFirst.Pairwise.exists_bounded_common_end_height

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.NearbyTransverseHeight
  let required : Array Name := #[`JainFirst.Floer.V4.exists_nearby_simultaneous_height, `JainFirst.Pairwise.exists_common_nearby_end_height, `JainFirst.Pairwise.exists_bounded_common_end_height]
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
    logInfo m!"NEARBY_HEIGHT_AXIOMS {row.compress}"
  logInfo m!"NEARBY_HEIGHT_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
