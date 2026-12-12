module

public import JainFirst.Floer.TorusHomotopyAcyclic
import all JainFirst.Floer.TorusHomotopyAcyclic
import Lean

/-! Read back the full finite weighted relative count at fixed parameter.
Inspect every declaration from the implementation, including private auxiliaries. -/

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Floer.TorusHomotopy

open SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M K : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

local notation "Neck" => Ici (0 : ℝ)
local notation "Ch" => HamiltonianChord A L₀ L₁

example (hω : form.IsNondegenerate) [Fintype Ch] (d : Matrix Ch Ch K)
    (D : Neck → ContinuationData form)
    (state : ∀ T, ∀ x y : Ch, Relative D T x y → ℤ)
    (he : ∀ T, (D T).ExactOnStripData A (Iic (-T.val)) ∧
          (D T).ExactOnStripData A (Ici (T.val + 1)))
    (hi : ∀ T, IntegrableOn (fun z ↦ ⨆ m, |(D T).curvature z m|) openStrip)
    (hbd : BddAbove (range (fun t ↦ ∫ z in openStrip, ⨆ m, |(D t).curvature z m|)))
    (hs : (⨆ t, ∫ z in openStrip, ⨆ m, |(D t).curvature z m|) < Real.pi)
    (hd : ∀ x y : Ch, d y x ≠ 0 → ∃ q : IsolatedStrip x y, q.val.energy = Real.pi)
    (P : Ch → Ch → Type) [∀ x y, Fintype (P x y)]
    (T : ∀ x y, P x y → Neck) (pos : ∀ x y q, 0 < (T x y q).val)
    (u : ∀ x y q, Relative D (T x y q) x y)
    (idx : ∀ x y q, state (T x y q) x y (u x y q) = -1)
    (weight : ∀ x y, P x y → K)
    (compare : ∀ x a i,
      Matched (Level D (fun t x y v ↦ state t x y v = -1)) x x a i →
      ∃ μ : ℤ, 0 - i = μ ∧ 0 - a = Real.pi * (μ : ℝ)) :
    let h : Matrix Ch Ch K := Matrix.of fun y x ↦ ∑ q, weight x y q
    ∀ x, ¬ Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x x := by
  intro h
  refine compact_error_acyclic hω d h D (fun t x y v ↦ state t x y v = -1)
    he hi hbd hs hd ?_ compare
  intro x y hne
  by_cases hp : Nonempty (P x y)
  · obtain ⟨q⟩ := hp
    exact ⟨T x y q, u x y q, pos x y q, idx x y q⟩
  · exact (hne (Finset.sum_eq_zero fun q _ ↦ (hp ⟨q⟩).elim)).elim

end JainFirst.Floer.TorusHomotopy

#check @JainFirst.Floer.TorusHomotopy.error_acyclic
#check @JainFirst.Floer.TorusHomotopy.compact_error_acyclic

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Floer.TorusHomotopyAcyclic
  let required : Array Name := #[`JainFirst.Floer.TorusHomotopy.error_acyclic, `JainFirst.Floer.TorusHomotopy.compact_error_acyclic]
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
    logInfo m!"TORUS_HOMOTOPY_AXIOMS {row.compress}"
  logInfo m!"TORUS_HOMOTOPY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
