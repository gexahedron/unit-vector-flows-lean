module

public import JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! Exact stationary values of the actual finite-model CR coefficients,
including the derivative of the residual at zero displacement. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "Endo" => (V →L[ℝ] V)

private theorem mixedCR_frame_of_constant_zero_jet (P : Point × V → V) (J : V → Endo)
    (w : Point) (hP : ContDiffAt ℝ ∞ P (w,0)) (hJ : DifferentiableAt ℝ J (P (w,0)))
    (hzero : (fun z : Point ↦ P (z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hframe : (fun z ↦ chartFibreFDeriv P z 0) =ᶠ[𝓝 w] fun _ ↦ ContinuousLinearMap.id ℝ V) :
    fderiv ℝ (fun x ↦ (chartFibreFDeriv P w x).inverse (spatialChartCRResidual P J ds dt w x)) 0 = 0 := by
  have hBase : chartBaseFDeriv P w 0 = 0 := by
    rw [chartBaseFDeriv,hzero.fderiv_eq,fderiv_const_apply]
  have hFrame : fderiv ℝ (fun z ↦ chartFibreFDeriv P z 0) w = 0 := by
    rw [hframe.fderiv_eq,fderiv_const_apply]
  have hFibre : ContDiffAt ℝ 1 (fun x ↦ chartFibreFDeriv P w x) 0 := by
    have h := hP.comp (0 : V) (contDiffAt_const.prodMk contDiffAt_id)
    exact h.fderiv_right (m := 1) (by simp)
  have hDiff : DifferentiableAt ℝ (fun x ↦ (chartFibreFDeriv P w x).inverse) 0 :=
    (hFibre.differentiableAt one_ne_zero).clm_inverse_of_completeSpace
      (by
        rw [show chartFibreFDeriv P w 0 = ContinuousLinearMap.id ℝ V from hframe.self_of_nhds]
        exact ⟨ContinuousLinearEquiv.refl ℝ V,rfl⟩)
  apply ContinuousLinearMap.ext
  intro x
  rw [fderiv_spatialChartCRResidual_in_frame_at_preglue
    (H := fun p ↦ (chartFibreFDeriv P p.1 p.2).inverse) (hP.of_le (by simp)) hJ hDiff ds dt x]
  simp [hBase,hFrame,spatialChartCRResidual]

/-- If the ideal clipped background is constant at the stationary
centre to first order in the fibre, the model has the exact stationary
symbol. Its cutoff may still have a nonzero longitudinal derivative. -/
theorem compactSpliceCoefficients_eq_stationary
    (Φ : Z × V → V) (J : V → Endo) (q : Point → Z) (w : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q w,0)) (hJ : DifferentiableAt ℝ J 0)
    (hq : ContDiffAt ℝ ∞ q w)
    (hzero : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hframe : (fun z : Point ↦ fiberDerivative Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ ContinuousLinearMap.id ℝ V) :
    compactSplicePrincipal Φ J ((q w,fderiv ℝ q w),(0 : V)) = J 0 ∧
      fderiv ℝ (fun x ↦ compactSpliceLowerOrder Φ J ((q w,fderiv ℝ q w),x)) 0 = 0 := by
  let P (p : Point × V) := Φ (q p.1,p.2)
  have hP : ContDiffAt ℝ ∞ P (w,0) :=
    hΦ.comp (w,0) ((hq.comp (w,0) contDiffAt_fst).prodMk contDiffAt_snd)
  have hv : Φ (q w,0) = 0 := hzero.self_of_nhds
  have hf : fiberDerivative Φ (q w,0) = ContinuousLinearMap.id ℝ V := hframe.self_of_nhds
  refine ⟨?_,?_⟩
  · change (fiberDerivative Φ (q w,0)).inverse.comp ((J (Φ (q w,0))).comp
      (fiberDerivative Φ (q w,0))) = J 0
    rw [hv,hf]
    simp
  have hChart : ∀ᶠ z in 𝓝 w, chartFibreFDeriv P z 0 = fiberDerivative Φ (q z,0) := by
    have hs : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 1 Φ (q z,0) := by
      have hN := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (q w,0)).eventually (by simp)
      exact ((hq.continuousAt.prodMk continuousAt_const).tendsto.eventually hN)
    filter_upwards [hs,((hq.of_le (by simp)) : ContDiffAt ℝ 1 q w).eventually (by simp)] with z hz hqz
    exact chartFibre_comp_baseJet Φ q (hz.differentiableAt one_ne_zero) (hqz.differentiableAt one_ne_zero)
  have hFrame : (fun z ↦ chartFibreFDeriv P z 0) =ᶠ[𝓝 w] fun _ ↦ ContinuousLinearMap.id ℝ V := by
    filter_upwards [hChart,hframe] with z h₀ h₁
    exact h₀.trans h₁
  have hLower : (fun x ↦ compactSpliceLowerOrder Φ J ((q w,fderiv ℝ q w),x)) =ᶠ[𝓝 (0 : V)]
      fun x ↦ (chartFibreFDeriv P w x).inverse (spatialChartCRResidual P J ds dt w x) := by
    have hN := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (q w,0)).eventually (by simp)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hN]
      with x hx
    exact (compactSpliceCoefficients_eq_actual Φ J q
      (hx.differentiableAt one_ne_zero) (hq.differentiableAt (by simp))).2
  rw [hLower.fderiv_eq]
  exact mixedCR_frame_of_constant_zero_jet P J w hP (by simpa only [P,hv] using hJ) hzero hFrame

end JainFirst.Floer.V4
