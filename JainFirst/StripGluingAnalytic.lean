module

public import JainFirst.StripGluingCoefficients
public import JainFirst.StripGluingQuadratic
public import JainFirst.StripGluingEquation
public import JainFirst.StripGluingInverse
public import JainFirst.PolygonFredholmCapping
import Mathlib.Topology.MetricSpace.UniformConvergence
import all JainFirst.StripGluingEquation
import all JainFirst.StripGluingNewton

/-!
# Correction of the coordinate strip equation using Fredholm capping

FRD's capping theorem and surjectivity supply the component right inverses. The concrete
strip cut and patch, coefficient comparisons, and the nonlinear coefficient derivatives
then give unique small zeros of the actual coordinate `Lᵖ` equation. The quadratic
estimate, coefficient realization, principal bound, splice inverse, and small radius are
proved here from those inputs, rather than added as hypotheses.

This is an analytic assembly theorem. The capping comparisons, uniform geometric
coefficient bounds and comparisons, and exponential equation residual remain explicit
inputs. It does not identify this coordinate family with arbitrary geometric broken
pairs, and is not an unconditional geometric gluing theorem.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem remainder_const_add_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (D : E →L[ℝ] F) (c : F) (x y : E) :
    remainder (fun v ↦ c + f v) D x - remainder (fun v ↦ c + f v) D y =
      remainder f D x - remainder f D y := by
  simp only [remainder]
  abel

/-- Analytic existence and uniqueness for the actual coordinate strip equation from
FRD capping and explicit uniform coefficient estimates. The two component indices are
also computed by FRD. Uniqueness is on the displayed right-inverse slice and ball.
Every premise still requiring a geometric construction is visible in this signature. -/
theorem eventually_exists_unique_stripEquation_zero_of_capping
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (F₀ F₁ : Submodule ℝ V)
    (U W : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (Cu Cw : PolygonFredholm.CappingData hp 0
      (Sobolev.W1p F₀ F₁ p) (StripEquationLp (V := V) p))
    (hCu : Cu.CompactComparison) (hCw : Cw.CompactComparison)
    (hDu : Cu.RealizesLinearization (stripJetOperator p F₀ F₁ U))
    (hDw : Cw.RealizesLinearization (stripJetOperator p F₀ F₁ W))
    (hontoU : Surjective (stripJetOperator p F₀ F₁ U))
    (hontoW : Surjective (stripJetOperator p F₀ F₁ W))
    (A : ℝ → ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ → ℝ × ℝ → V → V)
    (A' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V)
    (G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V) (w b : ℝ → ℝ × ℝ → V)
    (residual : ℝ → StripEquationLp (V := V) p)
    {B C a δ : ℝ} {K L N : ℝ≥0} (hδ : 0 < δ)
    (hAc : ∀ R, Continuous (uncurry (A R))) (hGc : ∀ R, Continuous (uncurry (G R)))
    (hA'c : ∀ R, Continuous (uncurry (A' R))) (hG'c : ∀ R, Continuous (uncurry (G' R)))
    (hw : ∀ R, AEStronglyMeasurable (w R) stripMeasure)
    (hb : ∀ R, AEStronglyMeasurable (b R) stripMeasure)
    (hB : ∀ R z, ‖b R z‖ ≤ B) (hC : ∀ R z y, ‖A R z y‖ ≤ C)
    (hA : ∀ R z y, HasFDerivAt (A R z) (A' R z y) y)
    (hK : ∀ R z y, ‖A' R z y‖ ≤ K)
    (hG : ∀ R z y, HasFDerivAt (G R z) (G' R z y) y)
    (hL : ∀ R z y, ‖G' R z y‖ ≤ L)
    (hNA : ∀ R z, LipschitzWith N (A' R z))
    (hNG : ∀ R z, LipschitzWith N (G' R z))
    (ε₀ ε₁ : ℝ → ℝ) (hε₀ : ∀ᶠ R in atTop, 0 ≤ ε₀ R)
    (hε₁ : ∀ᶠ R in atTop, 0 ≤ ε₁ R) (ht₀ : Tendsto ε₀ atTop (𝓝 0))
    (ht₁ : Tendsto ε₁ atTop (𝓝 0))
    (hU : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, |neckCutoff R z.1| *
      ‖quasilinearJetCoefficient (A R z (w R z)) (A' R z (w R z))
          (G' R z (w R z)) (b R z) - U (z + (R, 0))‖ ≤ ε₀ R)
    (hW : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, |1 - neckCutoff R z.1| *
      ‖quasilinearJetCoefficient (A R z (w R z)) (A' R z (w R z))
          (G' R z (w R z)) (b R z) - W (z + (-R, 0))‖ ≤ ε₁ R)
    (hresidual : ∀ᶠ R in atTop, ‖residual R‖ ≤ a * Real.exp (-(δ * R))) :
    (stripJetOperator p F₀ F₁ U).index = Cu.viterboIndex ∧
      (stripJetOperator p F₀ F₁ W).index = Cw.viterboIndex ∧
      ∃ r > 0, ∃ H ≥ 0, ∀ᶠ R in atTop,
        ∃ (Q : StripEquationLp (V := V) p →L[ℝ] Sobolev.W1p F₀ F₁ p)
          (x : Sobolev.W1p F₀ F₁ p),
          HasStrictFDerivAt (stripEquation (F₀ := F₀) (F₁ := F₁)
            (A R) (G R) (w R) (b R) (residual R))
            (Nonlinear.quasilinearLinearization (planeRepresentativeL F₀ F₁ p)
              (A R) (A' R) (G' R) (w R) (b R) 0) 0 ∧
          (Nonlinear.quasilinearLinearization (planeRepresentativeL F₀ F₁ p)
            (A R) (A' R) (G' R) (w R) (b R) 0).comp Q =
              ContinuousLinearMap.id ℝ (StripEquationLp (V := V) p) ∧
          ‖Q‖ ≤ H ∧ x ∈ closedBall 0 r ∧ x ∈ Q.range ∧
          stripEquation (A R) (G R) (w R) (b R) (residual R) x = 0 ∧
          ‖x‖ ≤ 2 * H * a * Real.exp (-(δ * R)) ∧
          (∀ y ∈ closedBall 0 r, y ∈ Q.range →
            stripEquation (A R) (G R) (w R) (b R) (residual R) y = 0 → y = x) := by
  obtain ⟨hFu, hiu⟩ := Cu.isFredholm_index _ hCu hDu
  obtain ⟨hFw, hiw⟩ := Cw.isFredholm_index _ hCw hDw
  refine ⟨by simpa using hiu, by simpa using hiw, ?_⟩
  let e := planeRepresentativeL F₀ F₁ (p : ℝ≥0∞)
  let D R := Nonlinear.quasilinearLinearization e (A R) (A' R) (G' R) (w R) (b R) 0
  let f R := stripEquation (F₀ := F₀) (F₁ := F₁) (A R) (G R) (w R) (b R) (residual R)
  obtain ⟨Qu, Qw, _, _, hQ⟩ := exists_broken_rightInverse
    (stripJetOperator p F₀ F₁ U) (stripJetOperator p F₀ F₁ W) hFu hFw hontoU hontoW
  choose M hM hDM using fun R ↦ exists_quasilinearJetCoefficient_realization F₀ F₁ e
    (hAc R) (hA'c R) (hG'c R) (hw R) (hb R) (hB R) (hC R) (hK R) (hL R)
  have hMU : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure,
      |neckCutoff R z.1| * ‖M R z - U (z + (R, 0))‖ ≤ ε₀ R := by
    filter_upwards [hU] with R hR
    filter_upwards [hR, hM R] with z hz hm
    rwa [hm]
  have hMW : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure,
      |1 - neckCutoff R z.1| * ‖M R z - W (z + (-R, 0))‖ ≤ ε₁ R := by
    filter_upwards [hW] with R hR
    filter_upwards [hR, hM R] with z hz hm
    rwa [hm]
  have hprincipal : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, ∀ v : V,
      ‖M R z (0, v, 0)‖ ≤ 1 * ‖v‖ := by
    apply Eventually.of_forall
    intro R
    filter_upwards [hM R] with z hm v
    rw [hm, quasilinearJetCoefficient_apply]
    simp
  have herr := tendsto_strip_splice_error_of_coefficients p F₀ F₁ M U W ε₀ ε₁
    zero_le_one hε₀ hε₁ ht₀ ht₁ hMU hMW hprincipal
  have herr' : Tendsto (fun R ↦ ‖(D R).comp (stripPatch p F₀ F₁ R) -
      (stripMerge p R).comp
        ((stripJetOperator p F₀ F₁ U).prodMap (stripJetOperator p F₀ F₁ W))‖)
      atTop (𝓝 0) := by
    simpa only [D, hDM] using herr
  let H := 2 * (2 * (1 + cutoffDerivativeBound) * ‖Qu.prodMap Qw‖ * 1)
  have hcut : 0 ≤ cutoffDerivativeBound := cutoffDerivativeBound_nonneg
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hinv : ∀ᶠ R in atTop, ∃ Q : StripEquationLp (V := V) p →L[ℝ]
      Sobolev.W1p F₀ F₁ p, (D R).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ H :=
    eventually_exists_uniform_rightInverse_of_splice D _ (Qu.prodMap Qw) (stripCut p)
      (stripPatch p F₀ F₁) (stripMerge p) (by positivity) hQ
      (Eventually.of_forall (norm_stripCut_le p)) (eventually_norm_stripPatch_le p F₀ F₁)
      (Eventually.of_forall (stripMerge_comp_stripCut p)) herr'
  let Cq : ℝ := K * ‖e‖ + N * ‖e‖ * (B + 1 + ‖e‖ * 1)
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  obtain ⟨r₀, hr₀, hsmall₀⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) (4 * H * Cq)
  let r := min 1 r₀
  have hr : 0 < r := lt_min zero_lt_one hr₀
  have hr1 : r ≤ 1 := min_le_left _ _
  have hsmall : 4 * H * Cq * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hsmall₀.le
  have hquad : ∀ R, ∀ x ∈ closedBall (0 : Sobolev.W1p F₀ F₁ p) r,
      ∀ y ∈ closedBall (0 : Sobolev.W1p F₀ F₁ p) r,
      ‖remainder (f R) (D R) x - remainder (f R) (D R) y‖ ≤
        Cq * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro R x hx y hy
    have hq := Nonlinear.quadratic_estimate_quasilinearSection
      (planeRepresentativeL_ae F₀ F₁ p (by exact_mod_cast hp) ENNReal.coe_ne_top)
      (hAc R) (hGc R) (hA'c R) (hG'c R) (hw R) (hb R) (hB R) (hC R)
      (hA R) (hK R) (hG R) (hL R) (hNA R) (hNG R)
      ((closedBall_subset_closedBall hr1) hx) ((closedBall_subset_closedBall hr1) hy)
    have hf : f R = fun v ↦ residual R +
        Nonlinear.quasilinearSection e (A R) (G R) (w R) (b R) v := by
      funext v
      rfl
    rw [hf, remainder_const_add_sub]
    exact hq
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsize : ∀ᶠ R in atTop, H * (a * Real.exp (-(δ * R))) ≤ r / 2 := by
    have ht : Tendsto (fun R : ℝ ↦ H * (a * Real.exp (-(δ * R)))) atTop (𝓝 0) := by
      simpa using (hexp.const_mul a).const_mul H
    exact (ht.eventually_lt_const (by positivity : (0 : ℝ) < r / 2)).mono fun _ h ↦ h.le
  refine ⟨r, hr, H, hH, ?_⟩
  filter_upwards [hinv, hresidual, hsize] with R hR hres hs
  obtain ⟨Q, hDQ, hnorm⟩ := hR
  have hstrict : HasStrictFDerivAt (f R) (D R) 0 := by
    have h := Nonlinear.hasStrictFDerivAt_quasilinearSection
      (planeRepresentativeL_ae F₀ F₁ p (by exact_mod_cast hp) ENNReal.coe_ne_top)
      (hAc R) (hGc R) (hA'c R) (hG'c R) (hw R) (hb R) (hB R) (hC R)
      (hA R) (hK R) (LipschitzWith.uniformEquicontinuous (A' R) N (hNA R))
      (hG R) (hL R) (LipschitzWith.uniformEquicontinuous (G' R) N (hNG R))
      (0 : Sobolev.W1p F₀ F₁ p)
    exact h.const_add (residual R)
  have hdefect : H * ‖f R 0‖ ≤ r / 2 := by
    simpa only [f, stripEquation_zero] using
      (mul_le_mul_of_nonneg_left hres hH).trans hs
  obtain ⟨x, hx, hslice, hzero, hxnorm, huniq, _⟩ :=
    exists_unique_zero_in_slice (f R) (D R) Q hH hCq hr.le hDQ hnorm (hquad R) hsmall hdefect
  refine ⟨Q, x, hstrict, hDQ, hnorm, hx, hslice, hzero, ?_, huniq⟩
  have hn : ‖x‖ ≤ 2 * H * ‖residual R‖ := by
    simpa only [f, stripEquation_zero] using hxnorm
  exact hn.trans ((mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq (by ring))

end JainFirst.StripGluing
