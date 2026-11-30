module

public import JainFirst.Native.StripAnalysis.StripScalarAngleGauge
import all JainFirst.Native.StripAnalysis.StripScalarAngleGauge
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.StripAnalysis.FibrePartition

/-! Transfer Fredholmness back to the physical moving scalar line at the same weight. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripOpen_ae stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local notation "Point" => (ℝ × ℝ)
local notation "J" => scalarStripComplexStructure
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The angle gauge and its compact CR defect also carry Fredholmness from
the unwound operator back to the original native moving-trace operator. -/
theorem isFredholm_scalarStripAngled_of_operator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ} (hδ : 0 ≤ δ)
    (hleft : ∀ s < -R, q s = left) (hright : ∀ s > R, q s = right)
    (hFred : (scalarStripOperator q δ 4).IsFredholm) :
    (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).IsFredholm := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_angle_deriv_le hq hleft hright
  let P := scalarStripAngledPlanes q
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ scalarStripRealPlanes 4) := Submodule.topologicalClosure.completeSpace _
  let A := forwardGauge q hq B hB
  let C := backwardGauge q hq B hB
  let S := scalarStripPotential q
  have hInv₁ : ∀ᵐ z ∂ν, ∀ v, C.toFun z (A.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).1
  have hInv₂ : ∀ᵐ z ∂ν, ∀ v, A.toFun z (C.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).2
  let e := A.sourceEquiv C hInv₁ hInv₂ δ hδ 4
  let t := A.targetEquiv C hInv₁ hInv₂ 4
  have hJ : ∀ᵐ z ∂ν, ∀ v, J (A.toFun z v) = A.toFun z (J v) := by
    apply ae_of_all
    intro z v
    change J (angleGauge q z v) = angleGauge q z (J v)
    have hj (w : ℂ) : J w = I * w := TauCeti.AlmostComplexStructure.ofComplexModule_apply w
    rw [hj, angleGauge_apply, angleGauge_apply, hj]
    ring
  have he (z : Point) : stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S z =
      fderiv ℝ (angleGauge q) z (1, 0) := angleGauge_CRCorrection_eq q hq z
  have hS : MemLp (stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S) ∞ ν := by
    rw [funext he]
    apply memLp_top_of_bound (((contDiff_angleGauge hq).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable B
    filter_upwards [stripOpen_ae] with z hz
    exact (norm_gauge_s_le hq hz).trans (hB z.1)
  have hD : ∀ᵐ z ∂ν, ‖stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S z‖ ≤
      (B * Real.exp R) * Real.exp (-1 * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    rw [he]
    refine (norm_gauge_s_le hq hz).trans ?_
    by_cases hs : |z.1| ≤ R
    · calc
        _ ≤ B := hB z.1
        _ ≤ (B * Real.exp R) * Real.exp (-1 * |z.1|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right hB0 (Real.one_le_exp_iff.mpr (by linarith))
    · rw [angle_deriv_tail hleft hright (lt_of_not_ge hs), norm_zero]
      positivity
  have hM : ∀ᵐ z ∂ν, ∀ u : ℂ × ℂ × ℂ,
      scalarStripPrincipalSymbol z u = u.2.1 + J u.2.2 + (0 : Point → ℂ →L[ℝ] ℂ) z u.1 := by
    simpa only [Pi.zero_apply, zero_apply, add_zero] using scalarStripPrincipalSymbol_ae
  have hM' : ∀ᵐ z ∂ν, ∀ u : ℂ × ℂ × ℂ,
      (exists_scalarStripCoefficient q).choose z u = u.2.1 + J u.2.2 + S z u.1 :=
    (exists_scalarStripCoefficient q).choose_spec
  let D := stripJetOperator δ P 4 scalarStripPrincipalSymbol
  let D' := scalarStripOperator q δ 4
  let U := D'.comp e.toContinuousLinearMap
  let T := t.toContinuousLinearMap.comp D
  have hK :=
    isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay δ hδ P scalarStripRealPlanes
      (p := (4 : ℝ≥0)) (by norm_num) A.toFun A.smooth A.jetBound A.valueBound A.mapsPlanes
      (fun _ ↦ J) (fun _ ↦ J) 0 S scalarStripPrincipalSymbol (exists_scalarStripCoefficient q).choose
      hM hM' hJ hS (by positivity) (by norm_num) hD
  change IsCompactOperator (U - T : StripW1p δ P 4 →L[ℝ] StripLp (E := ℂ) 4) at hK
  have hNeg : IsCompactOperator (-(U - T) : StripW1p δ P 4 →L[ℝ] StripLp (E := ℂ) 4) := by
    simpa only [FunLike.coe_neg] using hK.neg
  have hU : U.IsFredholm := hFred.comp e.isFredholm
  have hT : T.IsFredholm := by
    have h := hU.add_of_isCompactOperator hNeg
    rwa [show U + -(U - T) = T by abel] at h
  rw [stripConstantPrincipal_scalar_eq_jetOperator]
  exact ContinuousLinearMap.isFredholm_equiv_comp.mp hT

end JainFirst.Native.StripAnalysis

