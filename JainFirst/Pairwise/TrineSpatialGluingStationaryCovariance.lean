module

public import JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
import all JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
import all JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-!
# Stationary covariance in the actual moving splice frame

At a stationary background the fibre derivative of the physical chart
need not be constant. The derivative of its inverse cancels the lower
order term of the chart equation. The resulting comparison defects
vanish exactly, and are continuous functions of the finite feature jet.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "Endo" => (V →L[ℝ] V)
local notation "FeatureJet" => (Z × (Point →L[ℝ] Z))

private theorem mixedCR_frame_of_stationary_zero
    (P : Point × V → V) (J : V → Endo) (w : Point)
    (hP : ContDiffAt ℝ ∞ P (w,0)) (hJ : DifferentiableAt ℝ J 0)
    (hzero : (fun z : Point ↦ P (z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hInv : (chartFibreFDeriv P w 0).IsInvertible) :
    fderiv ℝ (fun x ↦ (chartFibreFDeriv P w x).inverse
      (spatialChartCRResidual P J ds dt w x)) 0 =
      (chartFibreFDeriv P w 0).inverse.comp
        (fderiv ℝ (fun z ↦ chartFibreFDeriv P z 0) w ds +
          (J 0).comp (fderiv ℝ (fun z ↦ chartFibreFDeriv P z 0) w dt)) := by
  have hBase : chartBaseFDeriv P w 0 = 0 := by
    rw [chartBaseFDeriv,hzero.fderiv_eq,fderiv_const_apply]
  have hv : P (w,0) = 0 := hzero.self_of_nhds
  have hFibre : ContDiffAt ℝ 1 (fun x ↦ chartFibreFDeriv P w x) 0 := by
    have h := hP.comp (0 : V) (contDiffAt_const.prodMk contDiffAt_id)
    exact h.fderiv_right (m := 1) (by simp)
  have hDiff : DifferentiableAt ℝ (fun x ↦ (chartFibreFDeriv P w x).inverse) 0 :=
    (hFibre.differentiableAt one_ne_zero).clm_inverse_of_completeSpace hInv
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_spatialChartCRResidual_in_frame_at_preglue
    (H := fun p ↦ (chartFibreFDeriv P p.1 p.2).inverse)
    (hP.of_le (by simp)) (by simpa only [hv] using hJ) hDiff ds dt v]
  simp [hBase,hv,spatialChartCRResidual]

/-- The stationary lower order coefficient contains the derivatives of
the physical fibre frame. This identity retains both base directions. -/
theorem compactSpliceCoefficients_eq_stationaryFrame
    (Φ : Z × V → V) (J : V → Endo) (q : Point → Z) (w : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q w,0)) (hJ : DifferentiableAt ℝ J 0)
    (hq : ContDiffAt ℝ ∞ q w)
    (hzero : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hInv : (fiberDerivative Φ (q w,0)).IsInvertible) :
    let F := fun z : Point ↦ fiberDerivative Φ (q z,0)
    compactSplicePrincipal Φ J ((q w,fderiv ℝ q w),(0 : V)) =
        (F w).inverse.comp ((J 0).comp (F w)) ∧
      fderiv ℝ (fun x ↦ compactSpliceLowerOrder Φ J ((q w,fderiv ℝ q w),x)) 0 =
        (F w).inverse.comp (fderiv ℝ F w ds + (J 0).comp (fderiv ℝ F w dt)) := by
  dsimp only
  let P (p : Point × V) := Φ (q p.1,p.2)
  have hP : ContDiffAt ℝ ∞ P (w,0) :=
    hΦ.comp (w,0) ((hq.comp (w,0) contDiffAt_fst).prodMk contDiffAt_snd)
  have hv : Φ (q w,0) = 0 := hzero.self_of_nhds
  refine ⟨?_,?_⟩
  · simp only [compactSplicePrincipal,hv]
  have hChart : (fun z ↦ chartFibreFDeriv P z 0) =ᶠ[𝓝 w]
      fun z ↦ fiberDerivative Φ (q z,0) := by
    have hs : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 1 Φ (q z,0) := by
      have hN := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (q w,0)).eventually (by simp)
      exact (hq.continuousAt.prodMk continuousAt_const).tendsto.eventually hN
    filter_upwards [hs,((hq.of_le (by simp)) : ContDiffAt ℝ 1 q w).eventually (by simp)] with z hz hqz
    exact chartFibre_comp_baseJet Φ q (hz.differentiableAt one_ne_zero)
      (hqz.differentiableAt one_ne_zero)
  have hLower : (fun x ↦ compactSpliceLowerOrder Φ J ((q w,fderiv ℝ q w),x)) =ᶠ[𝓝 (0 : V)]
      fun x ↦ (chartFibreFDeriv P w x).inverse (spatialChartCRResidual P J ds dt w x) := by
    have hN := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (q w,0)).eventually (by simp)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hN]
      with x hx
    exact (compactSpliceCoefficients_eq_actual Φ J q
      (hx.differentiableAt one_ne_zero) (hq.differentiableAt (by simp))).2
  rw [hLower.fderiv_eq]
  have hChart0 : chartFibreFDeriv P w 0 = fiberDerivative Φ (q w,0) := hChart.self_of_nhds
  have hPInv : (chartFibreFDeriv P w 0).IsInvertible := by
    rw [hChart0]
    exact hInv
  rw [mixedCR_frame_of_stationary_zero P J w hP hJ hzero
    hPInv,hChart0,hChart.fderiv_eq]

/-- The two comparison defects for the genuine inverse middle frame.
The first is the zero order defect and the second is the transverse
principal defect. -/
@[expose] def compactSpliceStationaryDefect (Φ : Z × V → V) (J : V → Endo)
    (b : FeatureJet) : Endo × Endo :=
  let C := compactSpliceCentreModel Φ J b
  (C.2.2.2 ds + C.1.comp (C.2.2.2 dt) + C.2.1.comp C.2.2.1,
    C.1.comp C.2.2.1 - C.2.2.1.comp (J 0))

/-- The actual comparison defects are smooth functions of the finite
features wherever the physical fibre derivative is invertible. -/
theorem contDiffAt_compactSpliceStationaryDefect
    (Φ : Z × V → V) (J : V → Endo) {b : FeatureJet}
    (hΦ : ContDiffAt ℝ ∞ Φ (b.1,0))
    (hJ : ContDiffAt ℝ ∞ J (Φ (b.1,0)))
    (hInv : (fiberDerivative Φ (b.1,0)).IsInvertible) :
    ContDiffAt ℝ ∞ (compactSpliceStationaryDefect Φ J) b := by
  have hC := contDiffAt_compactSpliceCentreModel Φ J hΦ hJ hInv
  exact (((hC.snd.snd.snd.clm_apply contDiffAt_const).add
    (hC.fst.clm_comp (hC.snd.snd.snd.clm_apply contDiffAt_const))).add
    (hC.snd.fst.clm_comp hC.snd.snd.fst)).prodMk
      ((hC.fst.clm_comp hC.snd.snd.fst).sub
        (hC.snd.snd.fst.clm_comp contDiffAt_const))

/-- The complete stationary comparison defect vanishes in an arbitrary
smooth invertible physical frame. No constant-frame premise is required. -/
theorem compactSpliceStationaryDefect_eq_zero
    (Φ : Z × V → V) (J : V → Endo) (q : Point → Z) (w : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q w,0)) (hJ : ContDiffAt ℝ ∞ J 0)
    (hq : ContDiffAt ℝ ∞ q w)
    (hzero : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hInv : (fiberDerivative Φ (q w,0)).IsInvertible) :
    compactSpliceStationaryDefect Φ J (q w,fderiv ℝ q w) = 0 := by
  let F (z : Point) : Endo := fiberDerivative Φ (q z,0)
  have hF : ContDiffAt ℝ ∞ F w :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp w (hq.prodMk contDiffAt_const)).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z V))
  have hB := (contDiffAt_compactSpliceCentreFrame Φ hΦ hInv).differentiableAt (by simp)
  have hChain : (fderiv ℝ (compactSpliceCentreFrame Φ) (q w)).comp (fderiv ℝ q w) =
      fderiv ℝ (fun z ↦ (F z).inverse) w :=
    (fderiv_comp w hB (hq.differentiableAt (by simp))).symm
  have hInverse (a : Point) : fderiv ℝ (fun z ↦ (F z).inverse) w a =
      -((F w).inverse.comp ((fderiv ℝ F w a).comp (F w).inverse)) :=
    (hF.differentiableAt (by simp)).fderiv_clm_inverse hInv a
  have hS := compactSpliceCoefficients_eq_stationaryFrame Φ J q w hΦ
    (hJ.differentiableAt (by simp)) hq hzero hInv
  have hv : Φ (q w,0) = 0 := hzero.self_of_nhds
  have hD : ContDiffAt ℝ ∞ (compactSpliceLowerOrder Φ J) ((q w,fderiv ℝ q w),(0 : V)) :=
    (contDiffAt_compactSpliceCoefficients Φ J hΦ
      (show ContDiffAt ℝ ∞ J (Φ (q w,0)) from hv.symm ▸ hJ) hInv).2
  have hK := (hasFDerivAt_fiberDerivative (compactSpliceLowerOrder Φ J)
    (hD.differentiableAt (by simp))).fderiv
  change (F w).IsInvertible at hInv
  unfold compactSpliceStationaryDefect compactSpliceCentreModel
  dsimp only
  rw [hS.1,← hK,hS.2,hChain,hInverse ds,hInverse dt]
  change (-((F w).inverse.comp ((fderiv ℝ F w ds).comp (F w).inverse)) +
      ((F w).inverse.comp ((J 0).comp (F w))).comp
        (-((F w).inverse.comp ((fderiv ℝ F w dt).comp (F w).inverse))) +
      ((F w).inverse.comp (fderiv ℝ F w ds + (J 0).comp (fderiv ℝ F w dt))).comp
        (F w).inverse,
    ((F w).inverse.comp ((J 0).comp (F w))).comp (F w).inverse -
      (F w).inverse.comp (J 0)) = 0
  change _ = ((0 : Endo),(0 : Endo))
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply,neg_apply,
      ContinuousLinearMap.comp_apply,zero_apply,map_neg,map_add,
      hInv.self_apply_inverse]
    abel
  · apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      zero_apply,hInv.self_apply_inverse,sub_self]

end JainFirst.Floer.V4
