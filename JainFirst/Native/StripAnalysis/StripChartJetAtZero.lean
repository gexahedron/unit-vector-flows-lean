module

public import JainFirst.Analysis.SpatialChartCRDifferential
public import JainFirst.Native.StripAnalysis.CRCoefficient
public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! Differentiation of the pointwise geometric residual identity at an
actual zero carries all three original jet slots, including the two
derivatives of the vertical frame. -/

public noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "Endomorphism" => (V →L[ℝ] V)

/-- Convert the transverse polygon convention to the longitudinal strip
convention and differentiate the exact trial-map identity. The derivative
of the output-frame factor vanishes at the zero of the residual. -/
theorem stripCRJetCoefficient_transport_pushed_residual_at_zero
    {Φ : Point × V → V} {A j : V → Endomorphism} {R : V → V} {q : Point} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (q,x))
    (hA : DifferentiableAt ℝ A (Φ (q,x)))
    (hj : DifferentiableAt ℝ j x) (hR : DifferentiableAt ℝ R x)
    (hzero : R x = 0)
    (hCovariance : spatialChartCRResidual Φ A ds dt q =ᶠ[𝓝 x]
      fun y ↦ chartFibreFDeriv Φ q y (j y (R y)))
    (hSq : ∀ u, j x (j x u) = -u)
    (hJ : ∀ u, A (Φ (q,x)) (chartFibreFDeriv Φ q x u) =
      chartFibreFDeriv Φ q x (j x u))
    (v : V × V × V) :
    let U := fun z : Point ↦ chartFibreFDeriv Φ z x
    let C := (fderiv ℝ A (Φ (q,x))).flip (chartBaseFDeriv Φ q x dt)
    stripCRJetCoefficient (A (Φ (q,x))) C (stripFibreJetField U q v) =
      U q (j x (v.2.2 - j x v.2.1 + fderiv ℝ R x v.1)) := by
  dsimp only
  let U := fun z : Point ↦ chartFibreFDeriv Φ z x
  let C := (fderiv ℝ A (Φ (q,x))).flip (chartBaseFDeriv Φ q x dt)
  change stripCRJetCoefficient (A (Φ (q,x))) C (stripFibreJetField U q v) =
    U q (j x (v.2.2 - j x v.2.1 + fderiv ℝ R x v.1))
  have hFrame : DifferentiableAt ℝ (fun y ↦ chartFibreFDeriv Φ q y) x := by
    have hf : ContDiffAt ℝ 2 (fun y : V ↦ Φ (q,y)) x :=
      hΦ.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hZeroΦ : spatialChartCRResidual Φ A ds dt q x = 0 := by
    rw [hCovariance.self_of_nhds]
    change chartFibreFDeriv Φ q x (j x (R x)) = 0
    rw [hzero,map_zero,map_zero]
  have hD := (hFrame.hasFDerivAt.clm_apply
    (hj.hasFDerivAt.clm_apply hR.hasFDerivAt)).fderiv
  have hDeriv : fderiv ℝ (spatialChartCRResidual Φ A ds dt q) x v.1 =
      U q (j x (fderiv ℝ R x v.1)) := by
    rw [hCovariance.fderiv_eq,hD]
    simp only [ContinuousLinearMap.comp_apply,hzero,map_zero,add_zero,U]
  have hMix := fderiv_spatialChartCRResidual_in_frame
    (H := fun _ ↦ ContinuousLinearMap.id ℝ V) hΦ hA
    (differentiableAt_const _) ds dt hZeroΦ v.1
  have hZeroth : C (U q v.1) + fderiv ℝ U q ds v.1 +
      A (Φ (q,x)) (fderiv ℝ U q dt v.1) = U q (j x (fderiv ℝ R x v.1)) := by
    refine Eq.trans ?_ hDeriv
    simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,C,U] using hMix.symm
  rw [stripCRJetCoefficient_apply,stripFibreJetField_apply]
  change U q v.2.1 + fderiv ℝ U q ds v.1 +
      A (Φ (q,x)) (U q v.2.2 + fderiv ℝ U q dt v.1) + C (U q v.1) = _
  have hJeq : A (Φ (q,x)) (U q v.2.2) = U q (j x v.2.2) := hJ v.2.2
  rw [map_add,hJeq]
  simp only [map_add,map_sub,hSq,sub_neg_eq_add]
  rw [← hZeroth]
  abel

end JainFirst.Native.StripAnalysis
