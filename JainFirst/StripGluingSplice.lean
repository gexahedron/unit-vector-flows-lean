module

public import JainFirst.StripGluingSobolev
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Concrete bounded strip splice maps

The equation cut is the pair of opposite translations. Its merge uses complementary long
cutoffs and satisfies `merge ∘ cut = id` exactly. The Sobolev patch uses the same cutoffs,
with their derivative terms, and is uniformly bounded for large neck length. The cutoff
derivative has the explicit bound `B / |R|`.

All maps act on the actual strip `Lᵖ` space or the completed boundary test-section domain.
This file proves no Fredholm property or comparison of geometric operator coefficients.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.Floer TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A fixed nonnegative bound for the derivative of the pregluing transition. -/
def cutoffDerivativeBound : ℝ := max exists_abs_deriv_pregluingCutoff_le.choose 0

/-- The fixed derivative bound is nonnegative. -/
theorem cutoffDerivativeBound_nonneg : 0 ≤ cutoffDerivativeBound := le_max_right _ _

private theorem abs_deriv_cutoff_le (s : ℝ) :
    |deriv pregluingCutoff s| ≤ cutoffDerivativeBound :=
  (exists_abs_deriv_pregluingCutoff_le.choose_spec s).trans (le_max_left _ _)

/-- The long transition used in the strip linear splice. -/
def neckCutoff (R s : ℝ) : ℝ := pregluingCutoff (s / R)

private theorem contDiff_neckCutoff (R : ℝ) : ContDiff ℝ 2 (neckCutoff R) :=
  contDiff_pregluingCutoff.comp (contDiff_id.div_const R)

private theorem abs_neckCutoff_le (R s : ℝ) : |neckCutoff R s| ≤ 1 := by
  change |pregluingCutoff (s / R)| ≤ 1
  rw [abs_of_nonneg (pregluingCutoff_nonneg _)]
  exact pregluingCutoff_le_one _

private theorem abs_one_sub_neckCutoff_le (R s : ℝ) : |1 - neckCutoff R s| ≤ 1 := by
  change |1 - pregluingCutoff (s / R)| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr (pregluingCutoff_le_one _))]
  linarith [pregluingCutoff_nonneg (s / R)]

/-- The derivative of the long cutoff is bounded by the fixed transition bound divided by
neck length. The total definition also covers `R = 0`, where the cutoff is constant. -/
theorem abs_deriv_neckCutoff_le (R s : ℝ) :
    |deriv (neckCutoff R) s| ≤ cutoffDerivativeBound / |R| := by
  have hd : HasDerivAt (neckCutoff R) _ s :=
    ((contDiff_pregluingCutoff (n := 1)).differentiable one_ne_zero
      (s / R)).hasDerivAt.comp s ((hasDerivAt_id s).div_const R)
  have heq : deriv (neckCutoff R) s = deriv pregluingCutoff (s / R) / R := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using hd.deriv
  rw [heq, abs_div]
  exact div_le_div_of_nonneg_right (abs_deriv_cutoff_le _) (abs_nonneg R)

private theorem deriv_complement (R s : ℝ) :
    deriv (fun x ↦ 1 - neckCutoff R x) s = -deriv (neckCutoff R) s := by
  have hd : HasDerivAt (fun x ↦ 1 - neckCutoff R x) (0 - deriv (neckCutoff R) s) s :=
    (hasDerivAt_const s (1 : ℝ)).sub
      ((contDiff_neckCutoff R).differentiable (by norm_num) s).hasDerivAt
  simpa only [zero_sub] using hd.deriv

private theorem cutoff_bound (R s : ℝ) :
    |neckCutoff R s| + |deriv (neckCutoff R) s| ≤
      1 + cutoffDerivativeBound / |R| :=
  add_le_add (abs_neckCutoff_le R s) (abs_deriv_neckCutoff_le R s)

private theorem complement_bound (R s : ℝ) :
    |1 - neckCutoff R s| + |deriv (fun x ↦ 1 - neckCutoff R x) s| ≤
      1 + cutoffDerivativeBound / |R| := by
  rw [deriv_complement, abs_neg]
  exact add_le_add (abs_one_sub_neckCutoff_le R s) (abs_deriv_neckCutoff_le R s)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The equation space for a trivialized strip, with its translation invariant `Lᵖ` norm. -/
abbrev StripEquationLp := Lp V p stripMeasure

/-- Cut an equation term into the two component coordinate systems by opposite translations.
The product uses the maximum norm, so this map has norm at most one. -/
def stripCut (R : ℝ) :
    StripEquationLp (V := V) p →L[ℝ] StripEquationLp (V := V) p × StripEquationLp (V := V) p :=
  (translateLp (-R)).toLinearIsometry.toContinuousLinearMap.prod
    (translateLp R).toLinearIsometry.toContinuousLinearMap

/-- Merge component equation terms with complementary long cutoffs after translating back. -/
def stripMerge (R : ℝ) :
    StripEquationLp (V := V) p × StripEquationLp (V := V) p →L[ℝ] StripEquationLp (V := V) p :=
  ((Sobolev.scalarMultiply p (neckCutoff R) (contDiff_neckCutoff R).continuous
    1 (abs_neckCutoff_le R)).comp (translateLp R).toLinearIsometry.toContinuousLinearMap).coprod
      ((Sobolev.scalarMultiply p (fun s ↦ 1 - neckCutoff R s)
        (continuous_const.sub (contDiff_neckCutoff R).continuous)
        1 (abs_one_sub_neckCutoff_le R)).comp
          (translateLp (-R)).toLinearIsometry.toContinuousLinearMap)

/-- Cutting has norm at most one, uniformly in the neck length. -/
theorem norm_stripCut_le (R : ℝ) : ‖stripCut (V := V) p R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change max ‖translateLp (-R) x‖ ‖translateLp R x‖ ≤ 1 * ‖x‖
  simp only [LinearIsometryEquiv.norm_map, max_self, one_mul, le_refl]

/-- Merging has norm at most two, uniformly in the neck length. -/
theorem norm_stripMerge_le (R : ℝ) : ‖stripMerge (V := V) p R‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have h₀ := (Sobolev.scalarMultiply p (neckCutoff R) (contDiff_neckCutoff R).continuous
    1 (abs_neckCutoff_le R)).le_of_opNorm_le
      (Sobolev.norm_scalarMultiply_le _ _ _ _ _) (translateLp R x.1)
  have h₁ := (Sobolev.scalarMultiply p (fun s ↦ 1 - neckCutoff R s)
    (continuous_const.sub (contDiff_neckCutoff R).continuous)
    1 (abs_one_sub_neckCutoff_le R)).le_of_opNorm_le
      (Sobolev.norm_scalarMultiply_le _ _ _ _ _) (translateLp (-R) x.2)
  simp only [LinearIsometryEquiv.norm_map, one_mul] at h₀ h₁
  change ‖Sobolev.scalarMultiply p (neckCutoff R) _ 1 _ (translateLp R x.1) +
    Sobolev.scalarMultiply p (fun s ↦ 1 - neckCutoff R s) _ 1 _
      (translateLp (-R) x.2)‖ ≤ 2 * ‖x‖
  refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  linarith [norm_fst_le x, norm_snd_le x]

/-- The concrete equation cut and merge satisfy the exact right-inverse identity required
by GLU1. No approximation or geometric operator hypothesis enters this identity. -/
theorem stripMerge_comp_stripCut (R : ℝ) :
    (stripMerge (V := V) p R).comp (stripCut p R) =
      ContinuousLinearMap.id ℝ (StripEquationLp (V := V) p) := by
  apply ContinuousLinearMap.ext
  intro x
  change Sobolev.scalarMultiply p (neckCutoff R) _ 1 _
      (translateLp R (translateLp (-R) x)) +
    Sobolev.scalarMultiply p (fun s ↦ 1 - neckCutoff R s) _ 1 _
      (translateLp (-R) (translateLp R x)) = x
  simp only [translateLp_translateLp, add_neg_cancel, neg_add_cancel, translateLp_zero]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
    (Sobolev.scalarMultiply p (neckCutoff R) _ 1 _ x)
    (Sobolev.scalarMultiply p (fun s ↦ 1 - neckCutoff R s) _ 1 _ x),
    Sobolev.scalarMultiply_ae p (neckCutoff R) _ 1 (abs_neckCutoff_le R) x,
    Sobolev.scalarMultiply_ae p (fun s ↦ 1 - neckCutoff R s) _ 1
      (abs_one_sub_neckCutoff_le R) x] with z hsum h₀ h₁
  rw [hsum, Pi.add_apply, h₀, h₁, sub_smul, one_smul]
  abel

variable (F₀ F₁ : Submodule ℝ V)

/-- Patch the component strip Sobolev fields using the same complementary long cutoffs as
the equation merge. The product rule in `Sobolev.multiply` includes the cutoff derivative. -/
def stripPatch (R : ℝ) :
    Sobolev.W1p F₀ F₁ p × Sobolev.W1p F₀ F₁ p →L[ℝ] Sobolev.W1p F₀ F₁ p :=
  ((Sobolev.multiply F₀ F₁ p (neckCutoff R) (contDiff_neckCutoff R)
    (1 + cutoffDerivativeBound / |R|) (cutoff_bound R)).comp
      (Sobolev.translate F₀ F₁ p R).toLinearIsometry.toContinuousLinearMap).coprod
    ((Sobolev.multiply F₀ F₁ p (fun s ↦ 1 - neckCutoff R s)
      (contDiff_const.sub (contDiff_neckCutoff R))
      (1 + cutoffDerivativeBound / |R|) (complement_bound R)).comp
        (Sobolev.translate F₀ F₁ p (-R)).toLinearIsometry.toContinuousLinearMap)

/-- The patch bound records the cutoff derivative's exact decay with neck length. -/
theorem norm_stripPatch_le (R : ℝ) :
    ‖stripPatch p F₀ F₁ R‖ ≤ 2 * (1 + cutoffDerivativeBound / |R|) := by
  have hK : 0 ≤ 1 + cutoffDerivativeBound / |R| :=
    add_nonneg zero_le_one (div_nonneg cutoffDerivativeBound_nonneg (abs_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h₀ := (Sobolev.multiply F₀ F₁ p (neckCutoff R) (contDiff_neckCutoff R)
    _ (cutoff_bound R)).le_of_opNorm_le (Sobolev.norm_multiply_le _ _ _ _ _ _ _)
      (Sobolev.translate F₀ F₁ p R x.1)
  have h₁ := (Sobolev.multiply F₀ F₁ p (fun s ↦ 1 - neckCutoff R s)
    (contDiff_const.sub (contDiff_neckCutoff R)) _ (complement_bound R)).le_of_opNorm_le
      (Sobolev.norm_multiply_le _ _ _ _ _ _ _) (Sobolev.translate F₀ F₁ p (-R) x.2)
  simp only [LinearIsometryEquiv.norm_map] at h₀ h₁
  change ‖Sobolev.multiply F₀ F₁ p (neckCutoff R) _ _ _
      (Sobolev.translate F₀ F₁ p R x.1) +
    Sobolev.multiply F₀ F₁ p (fun s ↦ 1 - neckCutoff R s) _ _ _
      (Sobolev.translate F₀ F₁ p (-R) x.2)‖ ≤
        2 * (1 + cutoffDerivativeBound / |R|) * ‖x‖
  refine (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  have ha := mul_le_mul_of_nonneg_left (norm_fst_le x) hK
  have hb := mul_le_mul_of_nonneg_left (norm_snd_le x) hK
  linarith

/-- The Sobolev patch maps have a uniform operator bound for all sufficiently large necks. -/
theorem eventually_norm_stripPatch_le :
    ∀ᶠ R : ℝ in atTop, ‖stripPatch p F₀ F₁ R‖ ≤ 2 * (1 + cutoffDerivativeBound) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  refine (norm_stripPatch_le p F₀ F₁ R).trans ?_
  have habs : |R| = R := abs_of_nonneg (by linarith)
  have hdiv : cutoffDerivativeBound / |R| ≤ cutoffDerivativeBound := by
    rw [habs]
    apply (div_le_iff₀ (by linarith : 0 < R)).mpr
    nlinarith [cutoffDerivativeBound_nonneg]
  linarith

end JainFirst.StripGluing
