module

public import JainFirst.StripGluingOperator
public import JainFirst.StripGluingQuasilinear
public import JainFirst.StripComplexRealization
import all JainFirst.StripGluingQuasilinear
import all JainFirst.StripComplexRealization

/-!
# First-order coefficients of the nonlinear strip derivative

We construct the bounded first-order jet coefficient of the quasilinear derivative at
the origin and identify its completed realization with GLU3's actual derivative. A
pointwise operator-norm comparison separates the value, time-derivative, and coefficient
errors. Thus the splice comparison can be reduced to estimates on actual coefficient
functions, without assuming equality of two unrelated linear operators.

Uniform bounds and comparisons in geometric frames remain separate obligations.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first-order coefficient of `ξ_s + a ξ_t + da(ξ) b + dg(ξ)`. -/
def quasilinearJetCoefficient (a : V →L[ℝ] V) (da : V →L[ℝ] V →L[ℝ] V)
    (dg : V →L[ℝ] V) (b : V) : V × V × V →L[ℝ] V :=
  UREG.stripCRJetCoeff a (((ContinuousLinearMap.apply ℝ V b).comp da) + dg)

/-- The jet coefficient has the expected action on all three components. -/
theorem quasilinearJetCoefficient_apply (a : V →L[ℝ] V)
    (da : V →L[ℝ] V →L[ℝ] V) (dg : V →L[ℝ] V) (b : V) (q : V × V × V) :
    quasilinearJetCoefficient a da dg b q = q.2.1 + a q.2.2 + da q.1 b + dg q.1 := by
  simp only [quasilinearJetCoefficient, UREG.stripCRJetCoeff_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  abel

/-- A pointwise bound on the complete first-order coefficient, including the base
time derivative multiplying the derivative of the principal coefficient. -/
theorem norm_quasilinearJetCoefficient_le (a : V →L[ℝ] V)
    (da : V →L[ℝ] V →L[ℝ] V) (dg : V →L[ℝ] V) (b : V) :
    ‖quasilinearJetCoefficient a da dg b‖ ≤ 1 + ‖a‖ + ‖da‖ * ‖b‖ + ‖dg‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  rw [quasilinearJetCoefficient_apply]
  have h0 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hs : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have ht : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  have ha : ‖a q.2.2‖ ≤ ‖a‖ * ‖q‖ := (a.le_opNorm _).trans (by gcongr)
  have hda : ‖da q.1‖ ≤ ‖da‖ * ‖q‖ := (da.le_opNorm _).trans (by gcongr)
  have hd : ‖da q.1 b‖ ≤ ‖da‖ * ‖q‖ * ‖b‖ :=
    ((da q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hda (norm_nonneg _))
  have hg : ‖dg q.1‖ ≤ ‖dg‖ * ‖q‖ := (dg.le_opNorm _).trans (by gcongr)
  calc
    _ ≤ ‖q.2.1‖ + ‖a q.2.2‖ + ‖da q.1 b‖ + ‖dg q.1‖ := norm_add₄_le
    _ ≤ ‖q‖ + ‖a‖ * ‖q‖ + ‖da‖ * ‖q‖ * ‖b‖ + ‖dg‖ * ‖q‖ := by gcongr
    _ = _ := by ring

/-- Comparison of two actual jet coefficients. This estimate assumes no comparison
of the resulting completed operators. -/
theorem norm_quasilinearJetCoefficient_sub_le (a c : V →L[ℝ] V)
    (da dc : V →L[ℝ] V →L[ℝ] V) (dg dh : V →L[ℝ] V) (b d : V) :
    ‖quasilinearJetCoefficient a da dg b - quasilinearJetCoefficient c dc dh d‖ ≤
      ‖a - c‖ + ‖da - dc‖ * ‖b‖ + ‖dc‖ * ‖b - d‖ + ‖dg - dh‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  have heq : (quasilinearJetCoefficient a da dg b -
      quasilinearJetCoefficient c dc dh d) q =
      (a - c) q.2.2 + (da - dc) q.1 b + dc q.1 (b - d) + (dg - dh) q.1 := by
    simp only [sub_apply, quasilinearJetCoefficient_apply, map_sub]
    abel
  rw [heq]
  have h0 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have ht : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  have h1 : ‖(a - c) q.2.2‖ ≤ ‖a - c‖ * ‖q‖ :=
    ((a - c).le_opNorm _).trans (by gcongr)
  have hda : ‖(da - dc) q.1‖ ≤ ‖da - dc‖ * ‖q‖ :=
    ((da - dc).le_opNorm _).trans (by gcongr)
  have hdc : ‖dc q.1‖ ≤ ‖dc‖ * ‖q‖ := (dc.le_opNorm _).trans (by gcongr)
  have h2 : ‖(da - dc) q.1 b‖ ≤ ‖da - dc‖ * ‖q‖ * ‖b‖ :=
    (((da - dc) q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hda (norm_nonneg _))
  have h3 : ‖dc q.1 (b - d)‖ ≤ ‖dc‖ * ‖q‖ * ‖b - d‖ :=
    ((dc q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hdc (norm_nonneg _))
  have h4 : ‖(dg - dh) q.1‖ ≤ ‖dg - dh‖ * ‖q‖ :=
    ((dg - dh).le_opNorm _).trans (by gcongr)
  calc
    _ ≤ ‖(a - c) q.2.2‖ + ‖(da - dc) q.1 b‖ + ‖dc q.1 (b - d)‖ +
        ‖(dg - dh) q.1‖ := norm_add₄_le
    _ ≤ ‖a - c‖ * ‖q‖ + ‖da - dc‖ * ‖q‖ * ‖b‖ +
        ‖dc‖ * ‖q‖ * ‖b - d‖ + ‖dg - dh‖ * ‖q‖ := by gcongr
    _ = _ := by ring

private theorem continuous_quasilinearJetCoefficient :
    Continuous (fun q : (V →L[ℝ] V) × (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) × V ↦
      quasilinearJetCoefficient q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold quasilinearJetCoefficient UREG.stripCRJetCoeff
  fun_prop

/-- Uniform coefficient derivative bounds reduce splice coefficient comparisons to
the `C¹` comparison of the base maps. The time-derivative bound is needed only at the
first map in the comparison. -/
theorem norm_quasilinearJetCoefficient_sub_le_of_lipschitz
    {A : V → V →L[ℝ] V} {A' : V → V →L[ℝ] V →L[ℝ] V}
    {G' : V → V →L[ℝ] V} {K M : ℝ≥0} {B : ℝ}
    (hA : LipschitzWith K A) (hA' : LipschitzWith M A')
    (hG' : LipschitzWith M G') (hK : ∀ y, ‖A' y‖ ≤ K)
    {y z b d : V} (hb : ‖b‖ ≤ B) :
    ‖quasilinearJetCoefficient (A y) (A' y) (G' y) b -
        quasilinearJetCoefficient (A z) (A' z) (G' z) d‖ ≤
      (K + M * (B + 1)) * (‖y - z‖ + ‖b - d‖) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  calc
    _ ≤ ‖A y - A z‖ + ‖A' y - A' z‖ * ‖b‖ +
        ‖A' z‖ * ‖b - d‖ + ‖G' y - G' z‖ :=
      norm_quasilinearJetCoefficient_sub_le _ _ _ _ _ _ _ _
    _ ≤ K * ‖y - z‖ + M * ‖y - z‖ * B + K * ‖b - d‖ + M * ‖y - z‖ := by
      exact add_le_add (add_le_add (add_le_add (hA.norm_sub_le _ _)
        (mul_le_mul (hA'.norm_sub_le _ _) hb (norm_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _))) (hG'.norm_sub_le _ _)
    _ ≤ _ := by nlinarith [mul_nonneg (M.coe_nonneg) (norm_nonneg (b - d))]

private theorem memLp_quasilinearJetCoefficient
    {A : ℝ × ℝ → V → V →L[ℝ] V}
    {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {w b : ℝ × ℝ → V} {B C K L : ℝ}
    (hAc : Continuous (uncurry A)) (hA'c : Continuous (uncurry A'))
    (hG'c : Continuous (uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    (hb : AEStronglyMeasurable b stripMeasure) (hB : ∀ z, ‖b z‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hK : ∀ z y, ‖A' z y‖ ≤ K)
    (hL : ∀ z y, ‖G' z y‖ ≤ L) :
    MemLp (fun z ↦ quasilinearJetCoefficient (A z (w z)) (A' z (w z))
      (G' z (w z)) (b z)) ∞ stripMeasure := by
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hKn : 0 ≤ K := (norm_nonneg (A' 0 0)).trans (hK 0 0)
  have hq : AEStronglyMeasurable (fun z ↦
      (A z (w z), A' z (w z), G' z (w z), b z)) stripMeasure :=
    (Nonlinear.aestronglyMeasurable_comp_uncurry hAc hw).prodMk
      ((Nonlinear.aestronglyMeasurable_comp_uncurry hA'c hw).prodMk
        ((Nonlinear.aestronglyMeasurable_comp_uncurry hG'c hw).prodMk hb))
  have hmeas : AEStronglyMeasurable (fun z ↦
      quasilinearJetCoefficient (A z (w z)) (A' z (w z)) (G' z (w z)) (b z))
      stripMeasure := continuous_quasilinearJetCoefficient.comp_aestronglyMeasurable hq
  refine memLp_top_of_bound hmeas (1 + C + K * B + L) (ae_of_all _ fun z ↦ ?_)
  have hprod : ‖A' z (w z)‖ * ‖b z‖ ≤ K * B :=
    mul_le_mul (hK z _) (hB z) (norm_nonneg _) hKn
  exact (norm_quasilinearJetCoefficient_le _ _ _ _).trans
    (by linarith [hC z (w z), hL z (w z)])

/-- The linearization of the quasilinear section at the origin is the first-order
operator on the actual completed jet domain with the displayed coefficient. No
representative or derivative agreement is assumed in this algebraic identification. -/
theorem quasilinearLinearization_zero_eq_stripJetOperator
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F₀ F₁ : Submodule ℝ V)
    (e : Sobolev.W1p F₀ F₁ p →L[ℝ] (ℝ × ℝ →ᵇ V))
    {A : ℝ × ℝ → V → V →L[ℝ] V}
    {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {w b : ℝ × ℝ → V} {B C : ℝ} {K L : ℝ≥0}
    (hAc : Continuous (uncurry A)) (hA'c : Continuous (uncurry A'))
    (hG'c : Continuous (uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    (hb : AEStronglyMeasurable b stripMeasure) (hB : ∀ z, ‖b z‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hK : ∀ z y, ‖A' z y‖ ≤ K)
    (hL : ∀ z y, ‖G' z y‖ ≤ L)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (hM : M =ᵐ[stripMeasure] fun z ↦
      quasilinearJetCoefficient (A z (w z)) (A' z (w z)) (G' z (w z)) (b z)) :
    Nonlinear.quasilinearLinearization e A A' G' w b 0 = stripJetOperator p F₀ F₁ M := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [Nonlinear.quasilinearLinearization_apply_ae hAc hA'c hG'c hw hb
    hB hC hK hL (0 : Sobolev.W1p F₀ F₁ p) x,
    stripJetOperator_ae p F₀ F₁ M x, hM,
    Lp.coeFn_zero (V × V × V) p stripMeasure] with z hl hs hm hz
  rw [hl, hs, hm, quasilinearJetCoefficient_apply]
  simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero,
    Submodule.coe_zero, hz, Prod.snd_zero, map_zero, add_zero]

/-- Bounded measurable base readings and coefficient bounds construct the essentially
bounded first-order field and identify it with the completed nonlinear derivative. -/
theorem exists_quasilinearJetCoefficient_realization
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F₀ F₁ : Submodule ℝ V)
    (e : Sobolev.W1p F₀ F₁ p →L[ℝ] (ℝ × ℝ →ᵇ V))
    {A : ℝ × ℝ → V → V →L[ℝ] V}
    {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {w b : ℝ × ℝ → V} {B C : ℝ} {K L : ℝ≥0}
    (hAc : Continuous (uncurry A)) (hA'c : Continuous (uncurry A'))
    (hG'c : Continuous (uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    (hb : AEStronglyMeasurable b stripMeasure) (hB : ∀ z, ‖b z‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hK : ∀ z y, ‖A' z y‖ ≤ K)
    (hL : ∀ z y, ‖G' z y‖ ≤ L) :
    ∃ M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure,
      M =ᵐ[stripMeasure] (fun z ↦
        quasilinearJetCoefficient (A z (w z)) (A' z (w z)) (G' z (w z)) (b z)) ∧
      Nonlinear.quasilinearLinearization e A A' G' w b 0 = stripJetOperator p F₀ F₁ M := by
  have hm := memLp_quasilinearJetCoefficient hAc hA'c hG'c hw hb hB hC hK hL
  exact ⟨hm.toLp _, hm.coeFn_toLp,
    quasilinearLinearization_zero_eq_stripJetOperator F₀ F₁ e
      hAc hA'c hG'c hw hb hB hC hK hL _ hm.coeFn_toLp⟩

end JainFirst.StripGluing
