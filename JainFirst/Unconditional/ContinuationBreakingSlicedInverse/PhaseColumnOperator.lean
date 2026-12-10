module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse

/-!
# Operator estimates for the actual completed physical column

The column used by one-phase slice inversion sends a real coefficient to
that coefficient times the supplied completed physical column. Its operator
norm is exactly the norm of that state, and its derivative defect norm is
exactly the norm of the derivative evaluated on the same state.

For this literal column map the scaled phase-composition error is exactly
the scalar physical response error. The two signed estimates therefore
provide the corresponding operator-norm estimates required by the existing
one-phase inverse algebra. Every physical field, fibre patch, phase test
and original weighted trace space is retained.
-/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- The exact one-dimensional column map associated to the supplied
directional, translated, patched and smoothly gauged physical state. -/
def physicalPatchedColumnMap (v : StripW1p δ P 4) (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) : ℝ →L[ℝ] StripW1p δ Q 4 :=
  ContinuousLinearMap.toSpanSingleton ℝ (physicalPatchedColumn v a α hα b)

/-- The literal column map has exactly the original completed-state norm. -/
theorem norm_physicalPatchedColumnMap (v : StripW1p δ P 4)
    (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    ‖physicalPatchedColumnMap v a α hα b‖ =
      ‖physicalPatchedColumn v a α hα b‖ := by
  simp only [physicalPatchedColumnMap, ContinuousLinearMap.norm_toSpanSingleton]

/-- The column's operator defect is exactly the actual derivative of
the same completed state. Any small-defect estimate must control this value. -/
theorem norm_comp_physicalPatchedColumnMap
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : StripW1p δ Q 4 →L[ℝ] Y) (v : StripW1p δ P 4)
    (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    ‖D.comp (physicalPatchedColumnMap v a α hα b)‖ =
      ‖D (physicalPatchedColumn v a α hα b)‖ := by
  simp only [physicalPatchedColumnMap, ContinuousLinearMap.comp_toSpanSingleton,
    ContinuousLinearMap.norm_toSpanSingleton]

/-- The operator-norm phase-composition error is exactly the scalar
response error of the original rescaled physical phase and supplied column. -/
theorem norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id
    (v : StripW1p δ P 4) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (a α : ℝ) (hα : |α| ≤ δ) (e : E ≃L[ℝ] E)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    ‖(Real.exp (δ * |a|) •
        (K.sourceFunctional hδ a e : StripW1p δ Q 4 →L[ℝ] ℝ)).comp
          (physicalPatchedColumnMap v a α hα b) - ContinuousLinearMap.id ℝ ℝ‖ =
      |Real.exp (δ * |a|) * K.sourceFunctional hδ a e
        (physicalPatchedColumn v a α hα b) - 1| := by
  let L : ℝ →L[ℝ] ℝ :=
    (Real.exp (δ * |a|) •
      (K.sourceFunctional hδ a e : StripW1p δ Q 4 →L[ℝ] ℝ)).comp
        (physicalPatchedColumnMap v a α hα b) - ContinuousLinearMap.id ℝ ℝ
  change ‖L‖ = _
  calc
    ‖L‖ = ‖ContinuousLinearMap.toSpanSingleton ℝ (L 1)‖ := by
      rw [ContinuousLinearMap.toSpanSingleton_apply_map_one]
    _ = ‖L 1‖ := ContinuousLinearMap.norm_toSpanSingleton _
    _ = _ := by
      simp only [L, physicalPatchedColumnMap, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply,
        one_smul, smul_eq_mul, Real.norm_eq_abs]

/-- Negative breaking supplies the original one-phase inverse algebra's
operator error estimate for the actual completed column map. -/
theorem negative_physicalPatchedColumnMap_phase_error
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hPlateau : ∀ z : Point, z + (ℓ, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    ‖(Real.exp (δ * ℓ) •
        (K.sourceFunctional hδ ℓ e : StripW1p δ Q 4 →L[ℝ] ℝ)).comp
          (physicalPatchedColumnMap v ℓ (-δ)
            (by rw [abs_neg, abs_of_nonneg hδ]) b) -
        ContinuousLinearMap.id ℝ ℝ‖ ≤
      (δ / ℓ) * ∫ w, |phaseColumnDensity K ξ w| ∂ν := by
  have hRead := norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id
    v hδ K ℓ (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) e b
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact negative_physicalPatchedColumn_phase_error v ξ hValue hξ hδ K hOne
    hℓ hR hK e b hPlateau

/-- Positive breaking has the same operator error estimate, with the
literal opposite translation and directional multiplier. -/
theorem positive_physicalPatchedColumnMap_phase_error
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hPlateau : ∀ z : Point, z + (-ℓ, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    ‖(Real.exp (δ * ℓ) •
        (K.sourceFunctional hδ (-ℓ) e : StripW1p δ Q 4 →L[ℝ] ℝ)).comp
          (physicalPatchedColumnMap v (-ℓ) δ (by rw [abs_of_nonneg hδ]) b) -
        ContinuousLinearMap.id ℝ ℝ‖ ≤
      (δ / ℓ) * ∫ w, |phaseColumnDensity K ξ w| ∂ν := by
  have hRead := norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id
    v hδ K (-ℓ) δ (by rw [abs_of_nonneg hδ]) e b
  rw [abs_neg, abs_of_pos hℓ] at hRead
  rw [hRead]
  exact positive_physicalPatchedColumn_phase_error v ξ hValue hξ hδ K hOne
    hℓ hR hK e b hPlateau

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
