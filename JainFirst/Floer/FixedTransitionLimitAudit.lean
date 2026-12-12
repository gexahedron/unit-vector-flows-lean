module

public import JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.FixedTransitionLimit
import Lean

/-! Inspect the two constant graphs on the original strip, and check
the recursive axioms of every declaration from the implementation. -/

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Floer.FixedTransition

open PlanarGraphContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
  {σ₀ σ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
  (u : ContinuationStrip D lower upper input output)

include h₀ h₁ in
example :
    collaredArea π σ₀ σ₁ (fun _ ↦ 0) u =
      limUnder atTop (fun n : ℕ ↦ ∫ z in Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (0 : ℝ) 1,
        stripSymplecticAreaDensity form (stripMap u.map) z) := by
  unfold collaredArea
  congr 1
  funext n
  rw [u.planar_collarArea_eq π h₀ h₁ contDiff_const]
  simp [correction]

variable [FiniteDimensional ℝ E]

include h₀ h₁ in
example (hω : form.IsNondegenerate) (K : ℝ → M → ℝ)
    (hK : ∀ z x, D.hamiltonian (z, x) = K z.2 x) :
    u.energy - collaredArea π σ₀ σ₁ (fun _ ↦ 1) u =
      continuationEndIntegral K input - continuationEndIntegral K output -
        (primitive σ₀ σ₁ (π (input (chordParameter 0))).1 -
          primitive σ₀ σ₁ (π (output (chordParameter 0))).1) := by
  have hc := ContinuationData.continuous_fixed_hamiltonian hK
  rw [correction_eq hω π h₀ h₁ contDiff_const
    (show ClockEnds (fun _ ↦ 1) 0 1 1 from ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (ContinuationData.cylindricalEnds_of_fixed_hamiltonian hK 0) hc hc u]
  unfold endpoint transition
  rw [D.integral_curvature_eq_zero_of_fixed_hamiltonian hK]
  simp only [deriv_const, zero_mul, one_mul, integral_zero]
  ring

end JainFirst.Floer.FixedTransition

#check @JainFirst.Floer.FixedTransition.correction_eq
#check @JainFirst.Floer.FixedTransition.fixed_transition_integral

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Floer.FixedTransitionLimit
  let required : Array Name := #[`JainFirst.Floer.FixedTransition.correction_eq, `JainFirst.Floer.FixedTransition.fixed_transition_integral]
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
    logInfo m!"FIXED_TRANSITION_AXIOMS {row.compress}"
  logInfo m!"FIXED_TRANSITION_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
