module
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator

/-! The two fibre frames of the translation vector can differ along the test window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

theorem scaled_test_on_vector (v : StripW1p δ P 4)
    (ξ χ : Point → E)
    (hξ : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest E) (a α : ℝ) (hα : |α| ≤ δ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hPlateau : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      e (b.toFun z (ξ (z+(a,0)))) = χ (z+(a,0))) :
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e
        (physicalPatchedColumn v a α hα b) =
      ∫ w, (K.cutoff w * K.covector (χ w)) *
        Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := physicalPatchedColumn v a α hα b
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector (χ w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [physicalPatchedColumn_value_ae v ξ hξ a α hα b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let W := χ (z + (a, 0))
    have hField : e ((u.val z).1) = γ • (η • W) := by
      rw [hz]
      change e (γ • b.toFun z (η • ξ (z+(a,0)))) = γ • (η • W)
      rw [map_smul,map_smul,map_smul,hPlateau z hs]
    rw [hField]
    simp only [map_smul, smul_eq_mul]
    dsimp only [g, γ, η, W, Prod.fst_add]
    rw [add_sub_cancel_right]
    have hExp :
        Real.exp (δ * |a| - δ * Real.sqrt (z.1 ^ 2 + 1) + α * (z.1 + a)) =
          Real.exp (δ * |a|) * Real.exp (-δ * |z.1|) *
            Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) *
            Real.exp (α * (z.1 + a)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
  · have hZero : K.cutoff (z + (a, 0)) = 0 := image_eq_zero_of_notMem_tsupport hs
    simp [g, hZero]

theorem negative_test_on_vector
    (v : StripW1p δ P 4) (ξ χ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ χ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (χ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hPlateau : ∀ z : Point, z + (ℓ, 0) ∈ tsupport K.cutoff →
      e (b.toFun z (ξ (z+(ℓ,0)))) = χ (z+(ℓ,0))) :
    |Real.exp (δ * ℓ) * K.sourceFunctional hδ ℓ e
      (physicalPatchedColumn v ℓ (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) - 1| ≤
        (δ / ℓ) * ∫ w, |phaseColumnDensity K χ w| ∂ν := by
  have hRead := scaled_test_on_vector v ξ χ hValue hδ K ℓ (-δ)
    (by rw [abs_neg, abs_of_nonneg hδ]) e b hPlateau
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact abs_phaseColumnWeightedMoment_sub_one_le K χ hξ hOne
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 - ℓ) ^ 2 + 1) + -δ * w.1))
    (by fun_prop)
    (fun w hw ↦ left_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

theorem positive_test_on_vector
    (v : StripW1p δ P 4) (ξ χ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ χ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (χ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hPlateau : ∀ z : Point, z + (-ℓ, 0) ∈ tsupport K.cutoff →
      e (b.toFun z (ξ (z+(-ℓ,0)))) = χ (z+(-ℓ,0))) :
    |Real.exp (δ * ℓ) * K.sourceFunctional hδ (-ℓ) e
      (physicalPatchedColumn v (-ℓ) δ (by rw [abs_of_nonneg hδ]) b) - 1| ≤
        (δ / ℓ) * ∫ w, |phaseColumnDensity K χ w| ∂ν := by
  have hRead := scaled_test_on_vector v ξ χ hValue hδ K (-ℓ) δ
    (by rw [abs_of_nonneg hδ]) e b hPlateau
  rw [abs_neg, abs_of_pos hℓ] at hRead
  rw [hRead]
  change |(∫ w, phaseColumnDensity K χ w *
    Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 - -ℓ) ^ 2 + 1) + δ * w.1) ∂ν) - 1| ≤ _
  simp only [sub_neg_eq_add]
  exact abs_phaseColumnWeightedMoment_sub_one_le K χ hξ hOne
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 + ℓ) ^ 2 + 1) + δ * w.1))
    (by fun_prop)
    (fun w hw ↦ right_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
