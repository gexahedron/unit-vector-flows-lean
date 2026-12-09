module

public import JainFirst.Floer.V4.PairExistence.SpatialPreglueFrameDifferential
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Analysis.SpatialChartMixedDifferential
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Compact feature coefficients of the genuine central chart equation.
The base first jet is part of the parameter and is used in both derivatives. -/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "BaseJet" => (Z × (Point →L[ℝ] Z))
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

variable (Φ : Z × V → V) (J : V → V →L[ℝ] V)

/-- The physical transverse principal coefficient in the actual
displacement frame of the finite chart. -/
@[expose] def compactSplicePrincipal (b : BaseJet × V) : V →L[ℝ] V :=
  let z := (b.1.1,b.2)
  let D := fiberDerivative Φ z
  D.inverse.comp ((J (Φ z)).comp D)

/-- The actual displaced centre residual, including both geometric base
derivatives of the time-dependent finite chart. -/
@[expose] def compactSpliceLowerOrder (b : BaseJet × V) : V :=
  (fiberDerivative Φ (b.1.1,b.2)).inverse
    (spatialChartCRResidual Φ J (b.1.2 ds) (b.1.2 dt) b.1.1 b.2)

theorem contDiffAt_compactSpliceCoefficients {b : BaseJet × V}
    (hΦ : ContDiffAt ℝ ∞ Φ (b.1.1,b.2))
    (hJ : ContDiffAt ℝ ∞ J (Φ (b.1.1,b.2)))
    (hInv : (fiberDerivative Φ (b.1.1,b.2)).IsInvertible) :
    ContDiffAt ℝ ∞ (compactSplicePrincipal Φ J) b ∧
      ContDiffAt ℝ ∞ (compactSpliceLowerOrder Φ J) b := by
  let p (r : BaseJet × V) : Z × V := (r.1.1,r.2)
  have hp : ContDiff ℝ ∞ p := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hFr : ContDiffAt ℝ ∞ (fun r : BaseJet × V ↦ fiberDerivative Φ (p r)) b :=
    (((hΦ.fderiv_right (m := ∞) (by simp)).comp b hp.contDiffAt).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z V)))
  have hIn := hFr.clm_inverse hInv
  have hComp := hJ.comp b (hΦ.comp b hp.contDiffAt)
  have hPart₀ : ContDiffAt ℝ ∞ (fun r : BaseJet × V ↦ (fderiv ℝ Φ (p r)).comp (ContinuousLinearMap.inl ℝ Z V)) b :=
    (((hΦ.fderiv_right (m := ∞) (by simp)).comp b hp.contDiffAt).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inl ℝ Z V)))
  have hPart : ContDiffAt ℝ ∞ (fun r : BaseJet × V ↦ chartBaseFDeriv Φ (p r).1 (p r).2) b := by
    refine hPart₀.congr_of_eventuallyEq ?_
    have h := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (p b)).eventually (by simp)
    filter_upwards [hp.continuous.continuousAt.tendsto.eventually h] with r hr
    exact chartBaseFDeriv_eq_comp_inl (hr.differentiableAt one_ne_zero)
  have hJet (v : Point) : ContDiff ℝ ∞ (fun r : BaseJet × V ↦ r.1.2 v) :=
    (contDiff_snd.comp contDiff_fst).clm_apply contDiff_const
  refine ⟨hIn.clm_comp (hComp.clm_comp hFr),?_⟩
  exact hIn.clm_apply ((hPart.clm_apply (hJet ds).contDiffAt).add
    (hComp.clm_apply (hPart.clm_apply (hJet dt).contDiffAt)))

omit [CompleteSpace V] in
private theorem chartFibre_comp_baseJet (q : Point → Z) {w : Point} {x : V}
    (hΦ : DifferentiableAt ℝ Φ (q w,x)) (hq : DifferentiableAt ℝ q w) :
    chartFibreFDeriv (fun y : Point × V ↦ Φ (q y.1,y.2)) w x =
      fiberDerivative Φ (q w,x) := by
  have hD : HasFDerivAt (fun y : Point × V ↦ Φ (q y.1,y.2))
       ((fderiv ℝ Φ (q w,x)).comp
       ((fderiv ℝ q w).comp (ContinuousLinearMap.fst ℝ Point V) |>.prod
         (ContinuousLinearMap.snd ℝ Point V))) (w,x) :=
    (hΦ.hasFDerivAt.comp (w,x)
      ((hq.hasFDerivAt.comp (w,x) (ContinuousLinearMap.fst ℝ Point V).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ Point V).hasFDerivAt))
  rw [chartFibreFDeriv_eq_comp_inr hD.differentiableAt,hD.fderiv,fiberDerivative]
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ Φ (q w,x)) ((fderiv ℝ q w) (0 : Point),v) = (fderiv ℝ Φ (q w,x)) (0,v)
  rw [map_zero]

omit [CompleteSpace V] in
private theorem chartBase_comp_baseJet (q : Point → Z) {w : Point} {x : V}
    (hΦ : DifferentiableAt ℝ Φ (q w,x)) (hq : DifferentiableAt ℝ q w) (u : Point) :
    chartBaseFDeriv (fun y : Point × V ↦ Φ (q y.1,y.2)) w x u =
      chartBaseFDeriv Φ (q w) x (fderiv ℝ q w u) := by
  have hD : HasFDerivAt (fun y : Point × V ↦ Φ (q y.1,y.2))
      ((fderiv ℝ Φ (q w,x)).comp
       ((fderiv ℝ q w).comp (ContinuousLinearMap.fst ℝ Point V) |>.prod
         (ContinuousLinearMap.snd ℝ Point V))) (w,x) :=
    (hΦ.hasFDerivAt.comp (w,x)
      ((hq.hasFDerivAt.comp (w,x) (ContinuousLinearMap.fst ℝ Point V).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ Point V).hasFDerivAt))
  rw [chartBaseFDeriv_eq_comp_inl hD.differentiableAt,chartBaseFDeriv_eq_comp_inl hΦ,hD.fderiv]
  rfl

omit [CompleteSpace V] in
/-- The feature model is literally the physical chart expression when
the supplied feature jets are the derivatives of the actual shifted paths. -/
theorem compactSpliceCoefficients_eq_actual
    (q : Point → Z) {w : Point} {x : V}
    (hΦ : DifferentiableAt ℝ Φ (q w,x)) (hq : DifferentiableAt ℝ q w) :
    let F := fun y : Point × V ↦ Φ (q y.1,y.2)
    let A := chartFibreFDeriv F w x
    compactSplicePrincipal Φ J ((q w,fderiv ℝ q w),x) =
      A.inverse.comp ((J (F (w,x))).comp A) ∧
    compactSpliceLowerOrder Φ J ((q w,fderiv ℝ q w),x) =
      A.inverse (spatialChartCRResidual F J ds dt w x) := by
  dsimp only
  rw [chartFibre_comp_baseJet Φ q hΦ hq]
  refine ⟨rfl,?_⟩
  unfold compactSpliceLowerOrder spatialChartCRResidual
  rw [chartBase_comp_baseJet Φ q hΦ hq ds,chartBase_comp_baseJet Φ q hΦ hq dt]

end JainFirst.Floer.V4
