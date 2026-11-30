module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Mixed derivatives of an actual spatial chart

The base and fibre derivatives are the ordinary derivatives of the two
slices of the uncurried chart. Their mixed derivatives agree by symmetry of
the second Fréchet derivative on the full product.
-/

public noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative in the fibre variable of an uncurried spatial chart. -/
@[expose] def chartFibreFDeriv (Φ : Z × V → W) (z : Z) (x : V) : V →L[ℝ] W :=
  fderiv ℝ (fun v ↦ Φ (z, v)) x

/-- The derivative in the base variable of an uncurried spatial chart. -/
@[expose] def chartBaseFDeriv (Φ : Z × V → W) (z : Z) (x : V) : Z →L[ℝ] W :=
  fderiv ℝ (fun w ↦ Φ (w, x)) z

private theorem hasFDerivAt_insertFibre (z : Z) (x : V) :
    HasFDerivAt (fun v : V ↦ (z, v)) (ContinuousLinearMap.inr ℝ Z V) x :=
  (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)

private theorem hasFDerivAt_insertBase (z : Z) (x : V) :
    HasFDerivAt (fun w : Z ↦ (w, x)) (ContinuousLinearMap.inl ℝ Z V) z :=
  (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)

/-- The fibre derivative is the fibre restriction of the full chart derivative. -/
theorem chartFibreFDeriv_eq_comp_inr {Φ : Z × V → W} {z : Z} {x : V}
    (hΦ : DifferentiableAt ℝ Φ (z, x)) :
    chartFibreFDeriv Φ z x = (fderiv ℝ Φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z V) :=
  (hΦ.hasFDerivAt.comp x (hasFDerivAt_insertFibre z x)).fderiv

/-- The base derivative is the base restriction of the full chart derivative. -/
theorem chartBaseFDeriv_eq_comp_inl {Φ : Z × V → W} {z : Z} {x : V}
    (hΦ : DifferentiableAt ℝ Φ (z, x)) :
    chartBaseFDeriv Φ z x = (fderiv ℝ Φ (z, x)).comp (ContinuousLinearMap.inl ℝ Z V) :=
  (hΦ.hasFDerivAt.comp z (hasFDerivAt_insertBase z x)).fderiv

private theorem hasFDerivAt_chartFibreFDeriv_base {Φ : Z × V → W} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) :
    HasFDerivAt (fun w ↦ chartFibreFDeriv Φ w x)
      (((ContinuousLinearMap.compL ℝ V (Z × V) W).flip (ContinuousLinearMap.inr ℝ Z V)).comp
        ((fderiv ℝ (fderiv ℝ Φ) (z, x)).comp (ContinuousLinearMap.inl ℝ Z V))) z := by
  let L := (ContinuousLinearMap.compL ℝ V (Z × V) W).flip (ContinuousLinearMap.inr ℝ Z V)
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) (z, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hZ := hasFDerivAt_insertBase z x
  have hL := L.hasFDerivAt (x := fderiv ℝ Φ (z, x))
  have hcomp := hL.comp z (hd.hasFDerivAt.comp z hZ)
  apply hcomp.congr_of_eventuallyEq
  have hNear := (hΦ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  filter_upwards [hZ.continuousAt.tendsto.eventually hNear] with y hy
  exact chartFibreFDeriv_eq_comp_inr hy

private theorem hasFDerivAt_chartBaseFDeriv_fibre {Φ : Z × V → W} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) :
    HasFDerivAt (fun v ↦ chartBaseFDeriv Φ z v)
      (((ContinuousLinearMap.compL ℝ Z (Z × V) W).flip (ContinuousLinearMap.inl ℝ Z V)).comp
        ((fderiv ℝ (fderiv ℝ Φ) (z, x)).comp (ContinuousLinearMap.inr ℝ Z V))) x := by
  let L := (ContinuousLinearMap.compL ℝ Z (Z × V) W).flip (ContinuousLinearMap.inl ℝ Z V)
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) (z, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hV := hasFDerivAt_insertFibre z x
  have hL := L.hasFDerivAt (x := fderiv ℝ Φ (z, x))
  have hcomp := hL.comp x (hd.hasFDerivAt.comp x hV)
  apply hcomp.congr_of_eventuallyEq
  have hNear := (hΦ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  filter_upwards [hV.continuousAt.tendsto.eventually hNear] with y hy
  exact chartBaseFDeriv_eq_comp_inl hy

/-- The base derivative of the fibre Jacobian is the fibre derivative of the
base Jacobian in the corresponding base direction. -/
theorem chart_mixed_fderiv_eq {Φ : Z × V → W} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (a : Z) (v : V) :
    fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z a v =
      fderiv ℝ (fun y ↦ chartBaseFDeriv Φ z y) x v a := by
  rw [(hasFDerivAt_chartFibreFDeriv_base hΦ).fderiv, (hasFDerivAt_chartBaseFDeriv_fibre hΦ).fderiv]
  change fderiv ℝ (fderiv ℝ Φ) (z, x) (a, 0) (0, v) =
    fderiv ℝ (fderiv ℝ Φ) (z, x) (0, v) (a, 0)
  exact hΦ.isSymmSndFDerivAt (by simp) (a, 0) (0, v)

end JainFirst.Analysis
