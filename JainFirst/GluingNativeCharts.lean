module

public import JainFirst.StripGluingEquation
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.StripGluingEquation

/-!
# Moving nonlinear charts for strip gluing

The source dependence of a nonlinear chart contributes two lower order terms to the
strip equation. This file constructs the resulting coefficients and proves the exact
equation, including these terms. The frame is the actual fibre differential: its
existence for a partial diffeomorphism is proved below. No equation or residual identity
is stored as a field of a chart structure.

This is a local transport theorem. A uniformly controlled family of charts covering an
entire preglued strip is a separate construction.
-/

public noncomputable section

open Function Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology ENNReal

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of a moving chart in its source variables, with its fibre fixed. -/
def movingChartSourceDerivative (Φ : ℝ × ℝ → V → W) (z : ℝ × ℝ) (y : V) :
    ℝ × ℝ →L[ℝ] W :=
  (fderiv ℝ (uncurry Φ) (z, y)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) V)

/-- The fibre derivative of a moving chart, read from its joint differential. -/
def movingChartFiberDerivative (Φ : ℝ × ℝ → V → W) (z : ℝ × ℝ) (y : V) :
    V →L[ℝ] W :=
  (fderiv ℝ (uncurry Φ) (z, y)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) V)

/-- The joint fibre derivative agrees with the ordinary derivative of the fibre map. -/
theorem movingChartFiberDerivative_eq {Φ : ℝ × ℝ → V → W} {z : ℝ × ℝ} {y : V}
    (hΦ : DifferentiableAt ℝ (uncurry Φ) (z, y)) :
    movingChartFiberDerivative Φ z y = fderiv ℝ (Φ z) y := by
  exact ((hΦ.hasFDerivAt.comp y
    ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y))).fderiv).symm

/-- The chain rule split into the source and fibre derivatives of a moving chart. -/
theorem fderiv_movingChart {Φ : ℝ × ℝ → V → W} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ (uncurry Φ) (z, u z))
    (hu : DifferentiableAt ℝ u z) (v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ Φ q (u q)) z v =
      movingChartSourceDerivative Φ z (u z) v +
        movingChartFiberDerivative Φ z (u z) (fderiv ℝ u z v) := by
  have hd : fderiv ℝ (fun q ↦ Φ q (u q)) z =
      (fderiv ℝ (uncurry Φ) (z, u z)).comp
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ u z)) :=
    by simpa only [comp_def, uncurry_def, id_eq] using
      (hΦ.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hu.hasFDerivAt)).fderiv
  rw [hd]
  change fderiv ℝ (uncurry Φ) (z, u z) (v, fderiv ℝ u z v) = _
  have hv : (v, fderiv ℝ u z v) =
      (v, (0 : V)) + ((0 : ℝ × ℝ), fderiv ℝ u z v) := by simp
  rw [hv, map_add]
  rfl

/-- Pull the principal coefficient back by the actual differential frame. -/
def movingChartA (Φ : ℝ × ℝ → V → W) (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (z : ℝ × ℝ) (y : V) : V →L[ℝ] V :=
  (e z y).symm.toContinuousLinearMap.comp
    ((A z (Φ z y)).comp (e z y).toContinuousLinearMap)

/-- The lower order term in a moving nonlinear chart. Both source derivatives occur. -/
def movingChartG (Φ : ℝ × ℝ → V → W) (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (G : ℝ × ℝ → W → W)
    (z : ℝ × ℝ) (y : V) : V :=
  (e z y).symm (movingChartSourceDerivative Φ z y (1, 0) +
    A z (Φ z y) (movingChartSourceDerivative Φ z y (0, 1)) + G z (Φ z y))

/-- Exact transport of the nonlinear strip equation through a moving chart.
The frame premise identifies it with a differential, rather than with an arbitrary
bounded operator. Local partial diffeomorphisms supply such frames below. -/
theorem coordinateOperator_movingChart
    {Φ : ℝ × ℝ → V → W} (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (G : ℝ × ℝ → W → W)
    {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ (uncurry Φ) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (he : movingChartFiberDerivative Φ z (u z) = (e z (u z)).toContinuousLinearMap) :
    coordinateOperator A G (fun q ↦ Φ q (u q)) z =
      e z (u z) (coordinateOperator (movingChartA Φ e A) (movingChartG Φ e A G) u z) := by
  simp only [coordinateOperator, fderiv_movingChart hΦ hu, he, movingChartA,
    movingChartG, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_add, ContinuousLinearEquiv.apply_symm_apply]
  abel

/-- Zeros of the pulled-back equation are exactly zeros of the geometric coordinate
equation, with no loss caused by the residual frame. -/
theorem coordinateOperator_movingChart_zero_iff
    {Φ : ℝ × ℝ → V → W} (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (G : ℝ × ℝ → W → W)
    {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ (uncurry Φ) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (he : movingChartFiberDerivative Φ z (u z) = (e z (u z)).toContinuousLinearMap) :
    coordinateOperator A G (fun q ↦ Φ q (u q)) z = 0 ↔
      coordinateOperator (movingChartA Φ e A) (movingChartG Φ e A G) u z = 0 := by
  rw [coordinateOperator_movingChart e A G hΦ hu he]
  exact (e z (u z)).map_eq_zero_iff

/-- The principal coefficient in the pulled-back equation squares to minus the identity
whenever the geometric principal coefficient does. -/
theorem movingChartA_apply_apply
    (Φ : ℝ × ℝ → V → W) (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (z : ℝ × ℝ) (y v : V)
    (hA : ∀ w, A z (Φ z y) (A z (Φ z y) w) = -w) :
    movingChartA Φ e A z y (movingChartA Φ e A z y v) = -v := by
  simp only [movingChartA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hA, map_neg,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A genuine partial diffeomorphism supplies its continuous invertible differential.
Thus invertibility of the frame is a consequence of the local chart. -/
theorem exists_movingChart_frame
    (φ : ℝ × ℝ → PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, W) V W ∞)
    {z : ℝ × ℝ} {y : V} (hy : y ∈ (φ z).source)
    (hφ : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × V ↦ φ q.1 q.2) (z, y)) :
    ∃ e : V ≃L[ℝ] W,
      movingChartFiberDerivative (fun q v ↦ φ q v) z y = e.toContinuousLinearMap := by
  let e := ((φ z).isLocalDiffeomorphAt _ _ _ hy).mfderivToContinuousLinearEquiv
    (by simp)
  refine ⟨e, ?_⟩
  rw [movingChartFiberDerivative_eq hφ]
  change fderiv ℝ (φ z) y = _
  exact mfderiv_eq_fderiv.symm

/-- The operator norm of a pulled-back coefficient is controlled by both actual frames. -/
theorem norm_movingChartA_le
    (Φ : ℝ × ℝ → V → W) (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (z : ℝ × ℝ) (y : V) :
    ‖movingChartA Φ e A z y‖ ≤
      ‖(e z y).symm.toContinuousLinearMap‖ * ‖A z (Φ z y)‖ *
        ‖(e z y).toContinuousLinearMap‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- The exact frame identity yields a residual bound in the pulled-back equation. -/
theorem norm_coordinateOperator_pullback_le
    {Φ : ℝ × ℝ → V → W} (e : ℝ × ℝ → V → V ≃L[ℝ] W)
    (A : ℝ × ℝ → W → W →L[ℝ] W) (G : ℝ × ℝ → W → W)
    {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ (uncurry Φ) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (he : movingChartFiberDerivative Φ z (u z) = (e z (u z)).toContinuousLinearMap) :
    ‖coordinateOperator (movingChartA Φ e A) (movingChartG Φ e A G) u z‖ ≤
      ‖(e z (u z)).symm.toContinuousLinearMap‖ *
        ‖coordinateOperator A G (fun q ↦ Φ q (u q)) z‖ := by
  rw [coordinateOperator_movingChart e A G hΦ hu he]
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    ((e z (u z)).symm.toContinuousLinearMap.le_opNorm
      (e z (u z) (coordinateOperator (movingChartA Φ e A) (movingChartG Φ e A G) u z)))

/-- Jointly smooth chart maps have jointly smooth source differentials. -/
theorem contDiff_movingChartSourceDerivative {Φ : ℝ × ℝ → V → W}
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) :
    ContDiff ℝ ∞ (uncurry (movingChartSourceDerivative Φ)) := by
  exact (contDiff_infty_iff_fderiv.mp hΦ).2.clm_comp contDiff_const

/-- Jointly smooth charts have jointly smooth fibre differentials. -/
theorem contDiff_movingChartFiberDerivative {Φ : ℝ × ℝ → V → W}
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) :
    ContDiff ℝ ∞ (uncurry (movingChartFiberDerivative Φ)) := by
  exact (contDiff_infty_iff_fderiv.mp hΦ).2.clm_comp contDiff_const

/-- Smooth frame and chart fields give a smooth principal coefficient. -/
theorem contDiff_movingChartA
    {Φ : ℝ × ℝ → V → W} {e : ℝ × ℝ → V → V ≃L[ℝ] W}
    {A : ℝ × ℝ → W → W →L[ℝ] W}
    (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (he : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × V ↦ (e q.1 q.2).toContinuousLinearMap))
    (hi : ContDiff ℝ ∞
      (fun q : (ℝ × ℝ) × V ↦ (e q.1 q.2).symm.toContinuousLinearMap))
    (hA : ContDiff ℝ ∞ (uncurry A)) :
    ContDiff ℝ ∞ (uncurry (movingChartA Φ e A)) := by
  exact hi.clm_comp ((hA.comp (contDiff_fst.prodMk hΦ)).clm_comp he)

/-- Smooth chart and inverse-frame fields give a smooth lower order coefficient,
including the derivatives of the chart in the source directions. -/
theorem contDiff_movingChartG
    {Φ : ℝ × ℝ → V → W} {e : ℝ × ℝ → V → V ≃L[ℝ] W}
    {A : ℝ × ℝ → W → W →L[ℝ] W} {G : ℝ × ℝ → W → W}
    (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hi : ContDiff ℝ ∞
      (fun q : (ℝ × ℝ) × V ↦ (e q.1 q.2).symm.toContinuousLinearMap))
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G)) :
    ContDiff ℝ ∞ (uncurry (movingChartG Φ e A G)) := by
  have hd := contDiff_movingChartSourceDerivative hΦ
  exact hi.clm_apply (((hd.clm_apply contDiff_const).add
    ((hA.comp (contDiff_fst.prodMk hΦ)).clm_apply
      (hd.clm_apply contDiff_const))).add (hG.comp (contDiff_fst.prodMk hΦ)))

omit [NormedSpace ℝ V] in
/-- A compact set of base values has a uniform radius within an open chart target.
This also applies when the source strip itself is not compact. -/
theorem exists_uniform_chart_radius {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ > 0, ∀ y ∈ K, ∀ v : V, ‖v‖ ≤ ρ → y + v ∈ U := by
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨ρ, hρ, fun y hy v hv ↦ hsub ?_⟩
  apply Metric.mem_cthickening_of_dist_le (y + v) y ρ K hy
  simpa only [dist_eq_norm, add_sub_cancel_left] using hv

section CompletedCharts

variable [CompleteSpace V] (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- All sufficiently small completed corrections stay in the genuine open chart
target, uniformly over any base family with values in one compact subset. -/
theorem exists_completed_chart_radius {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r > 0, ∀ (w : ℝ × ℝ → V), (∀ z, w z ∈ K) →
      ∀ x : Sobolev.W1p F₀ F₁ p, ‖x‖ ≤ r →
        ∀ z, w z + planeRepresentativeL F₀ F₁ p x z ∈ U := by
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_chart_radius hK hU hKU
  let e := planeRepresentativeL F₀ F₁ p
  refine ⟨ρ / (‖e‖ + 1), by positivity, fun w hw x hx z ↦ hball _ (hw z) _ ?_⟩
  have hev : ‖e x z‖ ≤ ‖e‖ * ‖x‖ :=
    ((e x).norm_coe_le_norm z).trans (e.le_opNorm x)
  have hs : ‖e‖ * ‖x‖ ≤ ρ := by
    have hx' := (le_div_iff₀ (by positivity : 0 < ‖e‖ + 1)).mp hx
    nlinarith [norm_nonneg x]
  exact hev.trans hs

end CompletedCharts

end JainFirst.StripGluing
