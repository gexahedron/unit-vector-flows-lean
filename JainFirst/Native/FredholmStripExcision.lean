module

public import JainFirst.Native.FredholmWeightedCutoffs
public import JainFirst.StripGluingSplice
import all JainFirst.StripGluingSplice

/-!
# A two-sided bounded strip excision transition

For any real weight and `1 ≤ p ≤ ∞`, the existing weighted strip domain admits
an explicit bounded transition on two copies, with a bounded inverse. The equation
space has the corresponding bounded transition and inverse. For finite-dimensional
fibres and `p > 2`, the commutator with the two-copy constant-principal CR operator
is compact. Neither inverse identities nor compactness are assumptions.

The transition is the product of three elementary shears. With scalar parameter
`b`, its matrix is `[[1-b², b³-2b], [b, 1-b²]]`. It is the identity at `b=0`
and exchanges the two factors with sign at `b=1`. The parameter is the existing
longitudinal cutoff. Source derivatives are included by `weightedMultiply`.
The source and inverse bounds are `(2 + B/|R|)³`; both target bounds are `8`.

This constructs the local transition for two strips with the same fixed boundary
planes, weight and principal coefficient. Global polygon restriction/insertion,
half-cap identifications and transverse asymptotic inverses are separate obligations.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.Floer TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JainFirst.Floer.V5.Native JainFirst.StripGluing

section Shears

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def lowerShear (M : X →L[ℝ] X) : (X × X) ≃L[ℝ] (X × X) :=
  (ContinuousLinearEquiv.refl ℝ X).skewProd (ContinuousLinearEquiv.refl ℝ X) M

private def upperShear (M : X →L[ℝ] X) : (X × X) ≃L[ℝ] (X × X) :=
  (ContinuousLinearEquiv.prodComm ℝ X X).trans
    ((lowerShear M).trans (ContinuousLinearEquiv.prodComm ℝ X X))

private def excisionTransition (M : X →L[ℝ] X) : (X × X) ≃L[ℝ] (X × X) :=
  (upperShear (-M)).trans ((lowerShear M).trans (upperShear (-M)))

private theorem norm_lowerShear_apply_le (M : X →L[ℝ] X) (x : X × X) :
    ‖lowerShear M x‖ ≤ (1 + ‖M‖) * ‖x‖ := by
  have hM := (M.le_opNorm x.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg M))
  change max ‖x.1‖ ‖x.2 + M x.1‖ ≤ _
  refine max_le ?_ ((norm_add_le _ _).trans ?_)
  · nlinarith [norm_fst_le x, norm_nonneg M, norm_nonneg x]
  · nlinarith [norm_snd_le x]

private theorem norm_lowerShear_symm_apply_le (M : X →L[ℝ] X) (x : X × X) :
    ‖(lowerShear M).symm x‖ ≤ (1 + ‖M‖) * ‖x‖ := by
  have hM := (M.le_opNorm x.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg M))
  change max ‖x.1‖ ‖x.2 - M x.1‖ ≤ _
  refine max_le ?_ ((norm_sub_le _ _).trans ?_)
  · nlinarith [norm_fst_le x, norm_nonneg M, norm_nonneg x]
  · nlinarith [norm_snd_le x]

private theorem norm_upperShear_apply_le (M : X →L[ℝ] X) (x : X × X) :
    ‖upperShear M x‖ ≤ (1 + ‖M‖) * ‖x‖ := by
  simpa [upperShear, Prod.norm_def, Prod.swap, max_comm] using
    norm_lowerShear_apply_le M (x.2, x.1)

private theorem norm_upperShear_symm_apply_le (M : X →L[ℝ] X) (x : X × X) :
    ‖(upperShear M).symm x‖ ≤ (1 + ‖M‖) * ‖x‖ := by
  simpa [upperShear, Prod.norm_def, Prod.swap, max_comm] using
    norm_lowerShear_symm_apply_le M (x.2, x.1)

private theorem norm_excisionTransition_le (M : X →L[ℝ] X) :
    ‖(excisionTransition M).toContinuousLinearMap‖ ≤ (1 + ‖M‖) ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖upperShear (-M) (lowerShear M (upperShear (-M) x))‖ ≤ _
  have h₁ := norm_upperShear_apply_le (-M) x
  have h₂ := norm_lowerShear_apply_le M (upperShear (-M) x)
  have h₃ := norm_upperShear_apply_le (-M) (lowerShear M (upperShear (-M) x))
  simp only [norm_neg] at h₁ h₃
  calc
    _ ≤ (1 + ‖M‖) * ‖lowerShear M (upperShear (-M) x)‖ := h₃
    _ ≤ (1 + ‖M‖) * ((1 + ‖M‖) * ‖upperShear (-M) x‖) := by gcongr
    _ ≤ (1 + ‖M‖) * ((1 + ‖M‖) * ((1 + ‖M‖) * ‖x‖)) := by gcongr
    _ = _ := by ring

private theorem norm_excisionTransition_symm_le (M : X →L[ℝ] X) :
    ‖(excisionTransition M).symm.toContinuousLinearMap‖ ≤ (1 + ‖M‖) ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(upperShear (-M)).symm ((lowerShear M).symm
    ((upperShear (-M)).symm x))‖ ≤ _
  have h₁ := norm_upperShear_symm_apply_le (-M) x
  have h₂ := norm_lowerShear_symm_apply_le M ((upperShear (-M)).symm x)
  have h₃ := norm_upperShear_symm_apply_le (-M)
    ((lowerShear M).symm ((upperShear (-M)).symm x))
  simp only [norm_neg] at h₁ h₃
  calc
    _ ≤ (1 + ‖M‖) * ‖(lowerShear M).symm ((upperShear (-M)).symm x)‖ := h₃
    _ ≤ (1 + ‖M‖) * ((1 + ‖M‖) * ‖(upperShear (-M)).symm x‖) := by gcongr
    _ ≤ (1 + ‖M‖) * ((1 + ‖M‖) * ((1 + ‖M‖) * ‖x‖)) := by gcongr
    _ = _ := by ring

private theorem compact_lowerShear (D : X →L[ℝ] Y) (M : X →L[ℝ] X)
    (N : Y →L[ℝ] Y) (h : IsCompactOperator (D.comp M - N.comp D)) :
    IsCompactOperator ((D.prodMap D).comp (lowerShear M).toContinuousLinearMap -
      (lowerShear N).toContinuousLinearMap.comp (D.prodMap D)) := by
  have heq : (D.prodMap D).comp (lowerShear M).toContinuousLinearMap -
      (lowerShear N).toContinuousLinearMap.comp (D.prodMap D) =
      (ContinuousLinearMap.inr ℝ Y Y).comp
        ((D.comp M - N.comp D).comp (ContinuousLinearMap.fst ℝ X X)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [lowerShear, map_add, Prod.sub_def]
  rw [heq]
  exact (h.comp_clm (ContinuousLinearMap.fst ℝ X X)).clm_comp
    (ContinuousLinearMap.inr ℝ Y Y)

private theorem compact_upperShear (D : X →L[ℝ] Y) (M : X →L[ℝ] X)
    (N : Y →L[ℝ] Y) (h : IsCompactOperator (D.comp M - N.comp D)) :
    IsCompactOperator ((D.prodMap D).comp (upperShear M).toContinuousLinearMap -
      (upperShear N).toContinuousLinearMap.comp (D.prodMap D)) := by
  have heq : (D.prodMap D).comp (upperShear M).toContinuousLinearMap -
      (upperShear N).toContinuousLinearMap.comp (D.prodMap D) =
      (ContinuousLinearMap.inl ℝ Y Y).comp
        ((D.comp M - N.comp D).comp (ContinuousLinearMap.snd ℝ X X)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [upperShear, lowerShear, map_add, Prod.sub_def]
  rw [heq]
  exact (h.comp_clm (ContinuousLinearMap.snd ℝ X X)).clm_comp
    (ContinuousLinearMap.inl ℝ Y Y)

private theorem compact_transitions (D : X →L[ℝ] Y) (e₁ e₂ : X ≃L[ℝ] X)
    (f₁ f₂ : Y ≃L[ℝ] Y)
    (h₁ : IsCompactOperator (D.comp e₁.toContinuousLinearMap - f₁.toContinuousLinearMap.comp D))
    (h₂ : IsCompactOperator (D.comp e₂.toContinuousLinearMap - f₂.toContinuousLinearMap.comp D)) :
    IsCompactOperator (D.comp (e₁.trans e₂).toContinuousLinearMap -
      (f₁.trans f₂).toContinuousLinearMap.comp D) := by
  have heq : D.comp (e₁.trans e₂).toContinuousLinearMap -
      (f₁.trans f₂).toContinuousLinearMap.comp D =
      (D.comp e₂.toContinuousLinearMap - f₂.toContinuousLinearMap.comp D).comp
        e₁.toContinuousLinearMap +
      f₂.toContinuousLinearMap.comp
        (D.comp e₁.toContinuousLinearMap - f₁.toContinuousLinearMap.comp D) := by
    ext1 x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, map_sub]
    abel
  rw [heq]
  exact (h₂.comp_clm e₁.toContinuousLinearMap).add (h₁.clm_comp f₂.toContinuousLinearMap)

private theorem compact_excisionTransition (D : X →L[ℝ] Y) (M : X →L[ℝ] X)
    (N : Y →L[ℝ] Y) (h : IsCompactOperator (D.comp M - N.comp D)) :
    IsCompactOperator ((D.prodMap D).comp (excisionTransition M).toContinuousLinearMap -
      (excisionTransition N).toContinuousLinearMap.comp (D.prodMap D)) := by
  have hneg : IsCompactOperator (D.comp (-M) - (-N).comp D) := by
    have heq : D.comp (-M) - (-N).comp D = -(D.comp M - N.comp D) := by
      ext x
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact h.neg
  exact compact_transitions _ _ _ _ _ (compact_upperShear D (-M) (-N) hneg)
    (compact_transitions _ _ _ _ _ (compact_lowerShear D M N h)
      (compact_upperShear D (-M) (-N) hneg))

end Shears

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The actual bounded strip-domain excision transition, with its two-sided inverse. -/
def stripExcisionSource (R : ℝ) :
    (weightedStrip δ F₀ F₁ p × weightedStrip δ F₀ F₁ p) ≃L[ℝ]
      (weightedStrip δ F₀ F₁ p × weightedStrip δ F₀ F₁ p) :=
  excisionTransition (weightedMultiply δ F₀ F₁ p (neckCutoff R) (contDiff_neckCutoff R)
    (1 + cutoffDerivativeBound / |R|) (cutoff_bound R))

/-- The corresponding actual bounded excision transition of the equation spaces. -/
def stripExcisionTarget (R : ℝ) :
    (Lp V p stripMeasure × Lp V p stripMeasure) ≃L[ℝ]
      (Lp V p stripMeasure × Lp V p stripMeasure) :=
  excisionTransition (StripGluing.Sobolev.scalarMultiply p (neckCutoff R)
    (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R))

/-- Both inverse identities hold on the existing weighted source completion. -/
theorem stripExcisionSource_inverse (R : ℝ) :
    (stripExcisionSource δ F₀ F₁ p R).symm.toContinuousLinearMap.comp
        (stripExcisionSource δ F₀ F₁ p R).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ ∧
    (stripExcisionSource δ F₀ F₁ p R).toContinuousLinearMap.comp
        (stripExcisionSource δ F₀ F₁ p R).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro x <;> simp

/-- Both inverse identities hold on the existing equation spaces. -/
theorem stripExcisionTarget_inverse (R : ℝ) :
    (stripExcisionTarget (V := V) p R).symm.toContinuousLinearMap.comp
        (stripExcisionTarget (V := V) p R).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ ∧
    (stripExcisionTarget (V := V) p R).toContinuousLinearMap.comp
        (stripExcisionTarget (V := V) p R).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro x <;> simp

/-- The weighted source transition has an explicit bound independent of the weight. -/
theorem norm_stripExcisionSource_le (R : ℝ) :
    ‖(stripExcisionSource δ F₀ F₁ p R).toContinuousLinearMap‖ ≤
      (2 + cutoffDerivativeBound / |R|) ^ 3 := by
  refine (norm_excisionTransition_le _).trans ?_
  have h := norm_weightedMultiply_le δ F₀ F₁ p (neckCutoff R)
    (contDiff_neckCutoff R) (1 + cutoffDerivativeBound / |R|) (cutoff_bound R)
  gcongr 1
  linarith

/-- The inverse has the same explicit weight-independent bound. -/
theorem norm_stripExcisionSource_symm_le (R : ℝ) :
    ‖(stripExcisionSource δ F₀ F₁ p R).symm.toContinuousLinearMap‖ ≤
      (2 + cutoffDerivativeBound / |R|) ^ 3 := by
  refine (norm_excisionTransition_symm_le _).trans ?_
  have h := norm_weightedMultiply_le δ F₀ F₁ p (neckCutoff R)
    (contDiff_neckCutoff R) (1 + cutoffDerivativeBound / |R|) (cutoff_bound R)
  gcongr 1
  linarith

/-- The equation transition is bounded uniformly in neck length. -/
theorem norm_stripExcisionTarget_le (R : ℝ) :
    ‖(stripExcisionTarget (V := V) p R).toContinuousLinearMap‖ ≤ 8 := by
  refine (norm_excisionTransition_le _).trans ?_
  have h := StripGluing.Sobolev.norm_scalarMultiply_le (V := V) p (neckCutoff R)
    (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R)
  calc
    _ ≤ (1 + (1 : ℝ)) ^ 3 := by gcongr
    _ = 8 := by norm_num

/-- The inverse equation transition has the same uniform bound. -/
theorem norm_stripExcisionTarget_symm_le (R : ℝ) :
    ‖(stripExcisionTarget (V := V) p R).symm.toContinuousLinearMap‖ ≤ 8 := by
  refine (norm_excisionTransition_symm_le _).trans ?_
  have h := StripGluing.Sobolev.norm_scalarMultiply_le (V := V) p (neckCutoff R)
    (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R)
  calc
    _ ≤ (1 + (1 : ℝ)) ^ 3 := by gcongr
    _ = 8 := by norm_num

private theorem deriv_neckCutoff_eq_zero (R s : ℝ) (hs : |R| < |s|) :
    deriv (neckCutoff R) s = 0 := by
  by_cases hR : R = 0
  · subst R
    have heq : neckCutoff 0 = fun _ : ℝ ↦ pregluingCutoff 0 := by
      funext t
      rw [neckCutoff, div_zero]
    rw [heq]
    exact deriv_const _ _
  have hquot : 1 < |s / R| := by
    rw [abs_div, lt_div_iff₀ (abs_pos.2 hR)]
    simpa only [one_mul] using hs
  have hd : HasDerivAt (neckCutoff R) _ s :=
    ((contDiff_pregluingCutoff (n := 1)).differentiable one_ne_zero
      (s / R)).hasDerivAt.comp s ((hasDerivAt_id s).div_const R)
  simpa only [deriv_pregluingCutoff_of_one_lt_abs hquot, zero_mul] using hd.deriv

/-- The explicit two-sided strip excision maps intertwine the doubled weighted CR
operator modulo a proved compact operator. All analytic conclusions are unconditional. -/
theorem isCompactOperator_stripExcision_commutator [FiniteDimensional ℝ V]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (J : V →L[ℝ] V) (R : ℝ) :
    IsCompactOperator
      (((weightedStripDbar δ F₀ F₁ q J).prodMap (weightedStripDbar δ F₀ F₁ q J)).comp
        (stripExcisionSource δ F₀ F₁ q R).toContinuousLinearMap -
      (stripExcisionTarget (V := V) q R).toContinuousLinearMap.comp
        ((weightedStripDbar δ F₀ F₁ q J).prodMap (weightedStripDbar δ F₀ F₁ q J))) := by
  apply compact_excisionTransition
  have h := isCompactOperator_weightedStripDbar_commutator δ F₀ F₁ hq J
    (neckCutoff R) (contDiff_neckCutoff R)
    (1 + cutoffDerivativeBound / |R|) (cutoff_bound R) (deriv_neckCutoff_eq_zero R)
  have heq : StripGluing.Sobolev.scalarMultiply q (neckCutoff R)
      (contDiff_neckCutoff R).continuous (1 + cutoffDerivativeBound / |R|)
      (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (cutoff_bound R s)) =
      StripGluing.Sobolev.scalarMultiply (V := V) q (neckCutoff R)
        (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R) := by
    ext1 x
    apply Lp.ext
    exact (StripGluing.Sobolev.scalarMultiply_ae q (neckCutoff R)
      (contDiff_neckCutoff R).continuous (1 + cutoffDerivativeBound / |R|) _ x).trans
      (StripGluing.Sobolev.scalarMultiply_ae q (neckCutoff R)
        (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R) x).symm
  rwa [heq] at h

end JainFirst.Native
