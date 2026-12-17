module

public import JainFirst.StripGluingSplice
import all JainFirst.StripGluingSplice
import all JainFirst.StripGluingSobolev

/-!
# Strip splice commutators in the completed jet norm

An essentially bounded field of first-order coefficients acts on GLU2's actual completed
boundary jet space. The cutoff commutator is estimated in operator norm, including the
longitudinal derivative of the cutoff. The coefficient comparison is weighted by the cutoff:
no comparison is required on the unused half of a component.

These results concern the translation invariant norms of `StripGluingSobolev`. Identifying
geometric weighted realizations with these operators is a separate obligation.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F₀ F₁ : Submodule ℝ V)

/-- Realization of an essentially bounded first-order coefficient on the completed strip
boundary jet space. Its coefficient acts on `(value, longitudinal derivative, time derivative)`.
-/
def stripJetOperator (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) :
    Sobolev.W1p F₀ F₁ p →L[ℝ] StripEquationLp (V := V) p :=
  (Lp.operatorMultiplication p M).comp (Sobolev.W1p F₀ F₁ p).subtypeL

/-- The completed first-order realization has the expected almost everywhere action. -/
theorem stripJetOperator_ae (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (x : Sobolev.W1p F₀ F₁ p) :
    stripJetOperator p F₀ F₁ M x =ᵐ[stripMeasure] fun z ↦ M z (x.1 z) :=
  Lp.operatorMultiplication_ae M x.1

/-- The coefficient's essential supremum bounds the norm of its strip realization. -/
theorem norm_stripJetOperator_le (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) :
    ‖stripJetOperator p F₀ F₁ M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  exact Lp.norm_operatorMultiplication_apply_le M x.1

private theorem cutoff_jet_decomposition (β d : ℝ) (v : V × V × V) :
    (β • v.1, β • v.2.1 + d • v.1, β • v.2.2) =
      β • v + d • (0, v.1, 0) := by
  ext <;> simp

/-- Quantitative cutoff commutator for two first-order strip operators. `hcoeff` compares
the coefficients only after multiplication by the cutoff, and `hprincipal` bounds the
longitudinal principal coefficient. The remaining error is exactly the cutoff derivative.
-/
theorem norm_cutoff_operator_error_le
    (M N : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K)
    (B : ℝ) (hB : ∀ s, |β s| ≤ B) (a : ℝ) {ε k b : ℝ}
    (hε : 0 ≤ ε) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hderiv : ∀ s, |deriv β s| ≤ b)
    (hcoeff : ∀ᵐ z ∂stripMeasure, |β z.1| * ‖M z - N (z + (a, 0))‖ ≤ ε)
    (hprincipal : ∀ᵐ z ∂stripMeasure, ∀ v : V, ‖M z (0, v, 0)‖ ≤ k * ‖v‖) :
    ‖(stripJetOperator p F₀ F₁ M).comp
        ((Sobolev.multiply F₀ F₁ p β hβ K hK).comp
          (Sobolev.translate F₀ F₁ p a).toLinearIsometry.toContinuousLinearMap) -
      ((Sobolev.scalarMultiply p β hβ.continuous B hB).comp
        (translateLp a).toLinearIsometry.toContinuousLinearMap).comp
          (stripJetOperator p F₀ F₁ N)‖ ≤ ε + k * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let y := Sobolev.translate F₀ F₁ p a x
  have hy : ‖(y.1 : Lp (V × V × V) p stripMeasure)‖ = ‖x‖ :=
    (Sobolev.translate F₀ F₁ p a).norm_map x
  rw [← hy]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hcoeff, hprincipal,
    stripJetOperator_ae p F₀ F₁ M (Sobolev.multiply F₀ F₁ p β hβ K hK y),
    Sobolev.multiply_ae F₀ F₁ p β hβ K hK y,
    Sobolev.scalarMultiply_ae p β hβ.continuous B hB
      (translateLp a (stripJetOperator p F₀ F₁ N x)),
    coeFn_translateLp a (stripJetOperator p F₀ F₁ N x),
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp
      (stripJetOperator_ae p F₀ F₁ N x),
    coeFn_translateLp a x.1,
    Lp.coeFn_sub
      (stripJetOperator p F₀ F₁ M (Sobolev.multiply F₀ F₁ p β hβ K hK y))
      (Sobolev.scalarMultiply p β hβ.continuous B hB
        (translateLp a (stripJetOperator p F₀ F₁ N x)))]
    with z hc hp hM hm hs ht hN hx hsub
  change ‖(stripJetOperator p F₀ F₁ M
      (Sobolev.multiply F₀ F₁ p β hβ K hK y) -
    Sobolev.scalarMultiply p β hβ.continuous B hB
      (translateLp a (stripJetOperator p F₀ F₁ N x))) z‖ ≤
        (ε + k * b) * ‖y.1 z‖
  have hx' : y.1 z = x.1 (z + (a, 0)) := hx
  simp only [Function.comp_apply] at hN
  rw [hsub, Pi.sub_apply, hM, hm, hs, ht, hN, ← hx',
    cutoff_jet_decomposition, map_add, map_smul, map_smul]
  have heq : β z.1 • M z (y.1 z) + deriv β z.1 • M z (0, (y.1 z).1, 0) -
      β z.1 • N (z + (a, 0)) (y.1 z) =
      β z.1 • (M z - N (z + (a, 0))) (y.1 z) +
        deriv β z.1 • M z (0, (y.1 z).1, 0) := by
    simp only [sub_apply, smul_sub]
    abel
  rw [heq]
  calc
    ‖β z.1 • (M z - N (z + (a, 0))) (y.1 z) +
        deriv β z.1 • M z (0, (y.1 z).1, 0)‖ ≤
        |β z.1| * (‖M z - N (z + (a, 0))‖ * ‖y.1 z‖) +
          |deriv β z.1| * (k * ‖(y.1 z).1‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
    _ ≤ ε * ‖y.1 z‖ + b * (k * ‖y.1 z‖) := by
      apply add_le_add
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      · gcongr
        · exact hderiv z.1
        · exact norm_fst_le (y.1 z)
    _ = (ε + k * b) * ‖y.1 z‖ := by ring

/-- Operator-norm comparison for GLU2's concrete patch and merge. The two weighted
coefficient errors and the cutoff derivative account for the entire splice error. -/
theorem norm_strip_splice_error_le
    (M U W : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) (R : ℝ) {ε₀ ε₁ k : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hk : 0 ≤ k)
    (hU : ∀ᵐ z ∂stripMeasure,
      |neckCutoff R z.1| * ‖M z - U (z + (R, 0))‖ ≤ ε₀)
    (hW : ∀ᵐ z ∂stripMeasure,
      |1 - neckCutoff R z.1| * ‖M z - W (z + (-R, 0))‖ ≤ ε₁)
    (hprincipal : ∀ᵐ z ∂stripMeasure, ∀ v : V, ‖M z (0, v, 0)‖ ≤ k * ‖v‖) :
    ‖(stripJetOperator p F₀ F₁ M).comp (stripPatch p F₀ F₁ R) -
      (stripMerge p R).comp
        ((stripJetOperator p F₀ F₁ U).prodMap (stripJetOperator p F₀ F₁ W))‖ ≤
      ε₀ + ε₁ + 2 * k * cutoffDerivativeBound / |R| := by
  let P₀ := (Sobolev.multiply F₀ F₁ p (neckCutoff R) (contDiff_neckCutoff R)
    _ (cutoff_bound R)).comp
      (Sobolev.translate F₀ F₁ p R).toLinearIsometry.toContinuousLinearMap
  let P₁ := (Sobolev.multiply F₀ F₁ p (fun s ↦ 1 - neckCutoff R s)
    (contDiff_const.sub (contDiff_neckCutoff R)) _ (complement_bound R)).comp
      (Sobolev.translate F₀ F₁ p (-R)).toLinearIsometry.toContinuousLinearMap
  let T₀ := (Sobolev.scalarMultiply (V := V) p (neckCutoff R)
    (contDiff_neckCutoff R).continuous
    1 (abs_neckCutoff_le R)).comp (translateLp R).toLinearIsometry.toContinuousLinearMap
  let T₁ := (Sobolev.scalarMultiply (V := V) p (fun s ↦ 1 - neckCutoff R s)
    (continuous_const.sub (contDiff_neckCutoff R).continuous)
    1 (abs_one_sub_neckCutoff_le R)).comp
      (translateLp (-R)).toLinearIsometry.toContinuousLinearMap
  let E₀ := (stripJetOperator p F₀ F₁ M).comp P₀ -
    T₀.comp (stripJetOperator p F₀ F₁ U)
  let E₁ := (stripJetOperator p F₀ F₁ M).comp P₁ -
    T₁.comp (stripJetOperator p F₀ F₁ W)
  have h₀ : ‖E₀‖ ≤ ε₀ + k * (cutoffDerivativeBound / |R|) :=
    norm_cutoff_operator_error_le p F₀ F₁ M U _ _ _ (cutoff_bound R) _
      (abs_neckCutoff_le R) R hε₀ hk
      (div_nonneg cutoffDerivativeBound_nonneg (abs_nonneg _))
      (abs_deriv_neckCutoff_le R) hU hprincipal
  have h₁ : ‖E₁‖ ≤ ε₁ + k * (cutoffDerivativeBound / |R|) := by
    apply norm_cutoff_operator_error_le p F₀ F₁ M W _ _ _ (complement_bound R) _
      (abs_one_sub_neckCutoff_le R) (-R) hε₁ hk
      (div_nonneg cutoffDerivativeBound_nonneg (abs_nonneg _)) _ hW hprincipal
    intro s
    rw [deriv_complement, abs_neg]
    exact abs_deriv_neckCutoff_le R s
  have heq : (stripJetOperator p F₀ F₁ M).comp (stripPatch p F₀ F₁ R) -
      (stripMerge p R).comp
        ((stripJetOperator p F₀ F₁ U).prodMap (stripJetOperator p F₀ F₁ W)) =
        E₀.coprod E₁ := by
    apply ContinuousLinearMap.ext
    intro x
    change stripJetOperator p F₀ F₁ M (P₀ x.1 + P₁ x.2) -
      (T₀ (stripJetOperator p F₀ F₁ U x.1) + T₁ (stripJetOperator p F₀ F₁ W x.2)) =
      (stripJetOperator p F₀ F₁ M (P₀ x.1) - T₀ (stripJetOperator p F₀ F₁ U x.1)) +
        (stripJetOperator p F₀ F₁ M (P₁ x.2) - T₁ (stripJetOperator p F₀ F₁ W x.2))
    rw [map_add]
    abel
  rw [heq]
  have hd : 0 ≤ cutoffDerivativeBound / |R| :=
    div_nonneg cutoffDerivativeBound_nonneg (abs_nonneg _)
  have h₀n : 0 ≤ ε₀ + k * (cutoffDerivativeBound / |R|) := by positivity
  have h₁n : 0 ≤ ε₁ + k * (cutoffDerivativeBound / |R|) := by positivity
  have htotal : 0 ≤ ε₀ + ε₁ + 2 * k * cutoffDerivativeBound / |R| := by
    exact add_nonneg (add_nonneg hε₀ hε₁)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) cutoffDerivativeBound_nonneg)
        (abs_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ htotal fun x ↦ ?_
  calc
    ‖E₀ x.1 + E₁ x.2‖ ≤ ‖E₀‖ * ‖x.1‖ + ‖E₁‖ * ‖x.2‖ :=
      (norm_add_le _ _).trans (add_le_add (E₀.le_opNorm _) (E₁.le_opNorm _))
    _ ≤ (ε₀ + k * (cutoffDerivativeBound / |R|)) * ‖x‖ +
        (ε₁ + k * (cutoffDerivativeBound / |R|)) * ‖x‖ := by
      exact add_le_add (mul_le_mul h₀ (norm_fst_le x) (norm_nonneg _) h₀n)
        (mul_le_mul h₁ (norm_snd_le x) (norm_nonneg _) h₁n)
    _ = (ε₀ + ε₁ + 2 * k * cutoffDerivativeBound / |R|) * ‖x‖ := by ring

/-- Vanishing weighted coefficient comparisons imply convergence of the concrete strip
splice in operator norm. This is an analytic estimate, independent of Fredholmness. -/
theorem tendsto_strip_splice_error_of_coefficients
    (M : ℝ → Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (U W : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) (ε₀ ε₁ : ℝ → ℝ) {k : ℝ}
    (hk : 0 ≤ k) (hε₀ : ∀ᶠ R in atTop, 0 ≤ ε₀ R)
    (hε₁ : ∀ᶠ R in atTop, 0 ≤ ε₁ R)
    (ht₀ : Tendsto ε₀ atTop (𝓝 0)) (ht₁ : Tendsto ε₁ atTop (𝓝 0))
    (hU : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure,
      |neckCutoff R z.1| * ‖M R z - U (z + (R, 0))‖ ≤ ε₀ R)
    (hW : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure,
      |1 - neckCutoff R z.1| * ‖M R z - W (z + (-R, 0))‖ ≤ ε₁ R)
    (hprincipal : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, ∀ v : V,
      ‖M R z (0, v, 0)‖ ≤ k * ‖v‖) :
    Tendsto (fun R ↦ ‖(stripJetOperator p F₀ F₁ (M R)).comp (stripPatch p F₀ F₁ R) -
      (stripMerge p R).comp
        ((stripJetOperator p F₀ F₁ U).prodMap (stripJetOperator p F₀ F₁ W))‖)
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun R : ℝ ↦ 2 * k * cutoffDerivativeBound / |R|) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop)
  have herr : ∀ᶠ R in atTop,
      ‖(stripJetOperator p F₀ F₁ (M R)).comp (stripPatch p F₀ F₁ R) -
        (stripMerge p R).comp
          ((stripJetOperator p F₀ F₁ U).prodMap (stripJetOperator p F₀ F₁ W))‖ ≤
        ε₀ R + ε₁ R + 2 * k * cutoffDerivativeBound / |R| := by
    filter_upwards [hε₀, hε₁, hU, hW, hprincipal] with R h₀ h₁ hu hw hp
    exact norm_strip_splice_error_le p F₀ F₁ (M R) U W R h₀ h₁ hk hu hw hp
  exact squeeze_zero' (Eventually.of_forall fun R ↦ ContinuousLinearMap.opNorm_nonneg _) herr
    (by simpa only [zero_add] using (ht₀.add ht₁).add hdiv)

end JainFirst.StripGluing
