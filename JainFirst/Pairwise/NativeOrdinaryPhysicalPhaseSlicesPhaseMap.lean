module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAmbient
import all JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence

/-! The exact original-source phase map is onto. Its elementary compact
interior right inverse is not a right inverse of the strip derivative;
that separate analytic claim is intentionally not asserted. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer NativeInterface.V2 Native.StripAnalysis
open TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The phase map on the unchanged original weighted source has an actual
bounded linear right inverse built from compact interior displacements.
No bound uniform in neck and no relation with the derivative kernel is
inferred from this fact. -/
theorem exists_literalPhaseMap_rightInverse
    (K J : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a b : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {l r : Point → E}
    (hl : (∫ z, K.cutoff z * K.covector (l z)) = 1)
    (hr : (∫ z, J.cutoff z * J.covector (r z)) = 1)
    (hsep : ∀ z, K.cutoff (z+(a,0)) * J.cutoff (z+(b,0)) = 0) :
    let L := literalPhaseFunctional (planes := planes) K hδ a Θ
    let R := literalPhaseFunctional (planes := planes) J hδ b Θ
    ∃ Q : (ℝ × ℝ) →L[ℝ] StripW1p δ planes 4,
      (L.prod R).comp Q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let L := literalPhaseFunctional (planes := planes) K hδ a Θ
  let R := literalPhaseFunctional (planes := planes) J hδ b Θ
  obtain ⟨x,hx₁,hx₂⟩ := K.exists_separating_source_state J hδ a b
    Θ.symm.toContinuousLinearEquiv Θ.symm.toContinuousLinearEquiv
    (K.cutoff_ne_zero_of_normalized hl) (K.covector_ne_zero_of_normalized hl)
    (fun z ↦ (mul_comm _ _).trans (hsep z))
  obtain ⟨y,hy₂,hy₁⟩ := J.exists_separating_source_state K hδ b a
    Θ.symm.toContinuousLinearEquiv Θ.symm.toContinuousLinearEquiv
    (J.cutoff_ne_zero_of_normalized hr) (J.covector_ne_zero_of_normalized hr) hsep
  change 0 < L x at hx₁
  change R x = 0 at hx₂
  change 0 < R y at hy₂
  change L y = 0 at hy₁
  let Q : (ℝ × ℝ) →L[ℝ] StripW1p δ planes 4 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((L x)⁻¹ • x) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((R y)⁻¹ • y)
  refine ⟨Q,?_⟩
  apply ContinuousLinearMap.ext
  intro t
  apply Prod.ext
  · change L (t.1 • ((L x)⁻¹ • x) + t.2 • ((R y)⁻¹ • y)) = t.1
    simp only [map_add, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₁.ne', hy₁, mul_zero,
      add_zero, mul_one]
  · change R (t.1 • ((L x)⁻¹ • x) + t.2 • ((R y)⁻¹ • y)) = t.2
    simp only [map_add, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₂.ne', hx₂, mul_zero,
      zero_add, mul_one]

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_literalPhaseMap_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_literalPhaseMap_rightInverse
