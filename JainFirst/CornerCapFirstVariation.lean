module

public import JainFirst.PolygonFredholmStripRellich
public import JainFirst.PolygonFredholmWeightedErrors
public import JainFirst.StripGluingCoefficients
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# First variations and compact zeroth-order corner errors

For the unperturbed equation the first variation is
`ξ_s + J(u) ξ_t + (dJ(u) ξ) u_t`. The principal term is kept explicitly.
A varying frame produces the exact zeroth-order commutator `Q_s + J Q_t`
when it intertwines the two principal complex structures.

The derivative-of-`J` coefficient is constructed as an actual `L∞` field and acts
compactly on the existing strip completion when the base time derivative decays
exponentially. A weighted-jet corollary obtains this decay from the existing Morrey
theorem. These are local corner formulas, independent of a Hamiltonian term.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unperturbed coordinate Cauchy--Riemann expression. -/
def linearCR (J : ℝ × ℝ → V →L[ℝ] V) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1))

/-- Exponential conjugation produces the constant shift in the asymptotic model.
The sign of the weight is arbitrary, so both ends are covered. -/
theorem linearCR_exp_weight (J : ℝ × ℝ → V →L[ℝ] V)
    {ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ z) (δ : ℝ) :
    linearCR J (fun w ↦ Real.exp (δ * w.1) • ξ w) z =
      Real.exp (δ * z.1) • (linearCR J ξ z + δ • ξ z) := by
  have hc : HasFDerivAt (fun w : ℝ × ℝ ↦ δ * w.1)
      (δ • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_smul δ
  have hw : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp (δ * w.1))
      (Real.exp (δ * z.1) • δ • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (δ * z.1)).comp_hasFDerivAt z hc
  simp only [linearCR, fderiv_fun_smul hw.differentiableAt hξ, hw.fderiv,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    smul_zero, zero_smul, add_zero, map_smul]
  simp only [smul_add, smul_smul, smul_eq_mul, mul_one]
  have he : Real.exp (δ * z.1) * δ = δ * Real.exp (δ * z.1) := mul_comm _ _
  rw [he]
  abel

/-- The classical first variation at a corner, including the derivative of the
principal coefficient and the time derivative of the base map. -/
theorem hasDerivAt_unperturbedCR
    {u ξ : ℝ × ℝ → V} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z)
    {dJ : V →L[ℝ] V →L[ℝ] V} (hJ : HasFDerivAt (J z) dJ (u z)) :
    HasDerivAt (fun t : ℝ ↦
      linearCR (fun w ↦ J w (u w + t • ξ w)) (fun w ↦ u w + t • ξ w) z)
      (fderiv ℝ ξ z (1, 0) + J z (u z) (fderiv ℝ ξ z (0, 1)) +
        dJ (ξ z) (fderiv ℝ u z (0, 1))) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ u z + t • ξ z) (ξ z) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add (u z)
  have hcoeff : HasDerivAt (fun t : ℝ ↦ J z (u z + t • ξ z)) (dJ (ξ z)) 0 := by
    have hJ₀ : HasFDerivAt (J z) dJ (u z + (0 : ℝ) • ξ z) := by
      simpa only [zero_smul, add_zero] using hJ
    exact hJ₀.comp_hasDerivAt 0 hline
  have hs : HasDerivAt (fun t : ℝ ↦
      fderiv ℝ u z (1, 0) + t • fderiv ℝ ξ z (1, 0)) (fderiv ℝ ξ z (1, 0)) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ z (1, 0))).const_add
        (fderiv ℝ u z (1, 0))
  have ht : HasDerivAt (fun t : ℝ ↦
      fderiv ℝ u z (0, 1) + t • fderiv ℝ ξ z (0, 1)) (fderiv ℝ ξ z (0, 1)) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ z (0, 1))).const_add
        (fderiv ℝ u z (0, 1))
  convert hs.add (hcoeff.clm_apply ht) using 1
  · funext t
    have hdt : HasFDerivAt (fun w ↦ u w + t • ξ w)
        (fderiv ℝ u z + t • fderiv ℝ ξ z) z := by
      simpa only [Pi.add_def, Pi.smul_def] using
        hu.hasFDerivAt.add (hξ.hasFDerivAt.const_smul t)
    simp only [linearCR, hdt.fderiv, add_apply, smul_apply, Pi.add_apply]
  · simp only [zero_smul, add_zero]
    abel

/-- The frame derivative term in a principal-symbol intertwining formula. -/
def gaugeError (J : V →L[ℝ] V) (dQ : (ℝ × ℝ) →L[ℝ] V →L[ℝ] V) : V →L[ℝ] V :=
  dQ (1, 0) + J.comp (dQ (0, 1))

/-- Exact frame commutator. All first-order terms cancel by the stated intertwining
identity; none of them is declared compact. -/
theorem linearCR_gauge
    {Q : ℝ × ℝ → V →L[ℝ] V} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hQ : DifferentiableAt ℝ Q z) (hξ : DifferentiableAt ℝ ξ z)
    (J K : ℝ × ℝ → V →L[ℝ] V)
    (hintertwine : (J z).comp (Q z) = (Q z).comp (K z)) :
    linearCR J (fun w ↦ Q w (ξ w)) z =
      Q z (linearCR K ξ z) + gaugeError (J z) (fderiv ℝ Q z) (ξ z) := by
  have h := congrArg (fun T : V →L[ℝ] V ↦ T (fderiv ℝ ξ z (0, 1))) hintertwine
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [linearCR, fderiv_clm_apply hQ hξ, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    gaugeError, map_add]
  rw [h]
  abel

/-- Norm control of the frame commutator from its two directional derivatives. -/
theorem norm_gaugeError_le (J : V →L[ℝ] V)
    (dQ : (ℝ × ℝ) →L[ℝ] V →L[ℝ] V) :
    ‖gaugeError J dQ‖ ≤ ‖dQ (1, 0)‖ + ‖J‖ * ‖dQ (0, 1)‖ := by
  exact (norm_add_le (dQ (1, 0)) (J.comp (dQ (0, 1)))).trans
    (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le J (dQ (0, 1))))

/-- The zeroth-order part of the derivative of a varying complex structure. -/
def variationCoefficient (B : V →L[ℝ] V →L[ℝ] V) (b : V) : V →L[ℝ] V := B.flip b

/-- This coefficient acts by `(dJ ξ) u_t`, with the two fibre arguments in that order. -/
@[simp]
theorem variationCoefficient_apply (B : V →L[ℝ] V →L[ℝ] V) (b v : V) :
    variationCoefficient B b v = B v b := by simp [variationCoefficient]

/-- The base time derivative controls the zeroth-order coefficient norm. -/
theorem norm_variationCoefficient_le (B : V →L[ℝ] V →L[ℝ] V) (b : V) :
    ‖variationCoefficient B b‖ ≤ ‖B‖ * ‖b‖ := by
  simpa only [variationCoefficient, ContinuousLinearMap.opNorm_flip] using B.flip.le_opNorm b

/-- Bounded `dJ` and an exponentially decaying base derivative construct the `L∞`
coefficient and its compact action, without assuming a compactness theorem for it. -/
theorem exists_compact_variationCoefficient [FiniteDimensional ℝ V]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {B : ℝ × ℝ → V →L[ℝ] V →L[ℝ] V} {b : ℝ × ℝ → V}
    (hB : Continuous B) (hb : Continuous b) {K C κ : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbound : ∀ᵐ z ∂stripMeasure, ‖B z‖ ≤ K)
    (hdecay : ∀ᵐ z ∂stripMeasure, ‖b z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ a : Lp (V →L[ℝ] V) ∞ stripMeasure,
      a =ᵐ[stripMeasure] (fun z ↦ variationCoefficient (B z) (b z)) ∧
        IsCompactOperator ((Lp.operatorMultiplication p a).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  have hc : Continuous (fun z ↦ variationCoefficient (B z) (b z)) :=
    (((ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp hB).clm_apply hb)
  have hdec : ∀ᵐ z ∂stripMeasure,
      ‖variationCoefficient (B z) (b z)‖ ≤ K * C * Real.exp (-κ * |z.1|) := by
    filter_upwards [hbound, hdecay] with z hzB hzb
    calc
      _ ≤ ‖B z‖ * ‖b z‖ := norm_variationCoefficient_le _ _
      _ ≤ K * (C * Real.exp (-κ * |z.1|)) :=
        mul_le_mul hzB hzb (norm_nonneg _) hK
      _ = _ := by ring
  have hm : MemLp (fun z ↦ variationCoefficient (B z) (b z)) ∞ stripMeasure := by
    apply memLp_top_of_bound hc.aestronglyMeasurable (K * C)
    filter_upwards [hdec] with z hz
    exact hz.trans (mul_le_of_le_one_right (mul_nonneg hK hC)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z.1])))
  let a := hm.toLp (fun z ↦ variationCoefficient (B z) (b z))
  refine ⟨a, hm.coeFn_toLp, ?_⟩
  have hcompact := PolygonFredholm.isCompactOperator_coefficient_of_strip_sobolev
    F₀ F₁ hp (ContinuousLinearMap.id ℝ _) a (mul_nonneg hK hC) hκ (by
      filter_upwards [hm.coeFn_toLp, hdec] with z ha hz
      rwa [ha])
  simpa only [ContinuousLinearMap.comp_id] using hcompact

/-- Weighted classical jets of the base time derivative imply compactness of the
actual derivative-of-`J` coefficient on the completed strip domain. -/
theorem exists_compact_variationCoefficient_of_weighted_jets [FiniteDimensional ℝ V]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {B : ℝ × ℝ → V →L[ℝ] V →L[ℝ] V} {b : ℝ × ℝ → V}
    (hB : Continuous B) (hb : ContDiff ℝ 1 b) {K κ : ℝ}
    (hK : 0 ≤ K) (hκ : 0 < κ) (hbound : ∀ᵐ z ∂stripMeasure, ‖B z‖ ≤ K)
    (hplus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (κ * z.1) • b z)) p stripMeasure)
    (hminus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-κ * z.1) • b z)) p stripMeasure) :
    ∃ a : Lp (V →L[ℝ] V) ∞ stripMeasure,
      a =ᵐ[stripMeasure] (fun z ↦ variationCoefficient (B z) (b z)) ∧
        IsCompactOperator ((Lp.operatorMultiplication p a).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  obtain ⟨C, hC, hdec⟩ := PolygonFredholm.exists_abs_exp_bound_of_weighted_jets
    hp κ hb.contDiffOn hb.continuous.continuousOn hplus hminus
  apply exists_compact_variationCoefficient F₀ F₁ hp hB hb.continuous hK hC hκ hbound
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact hdec z hz

end JainFirst.CornerCap
