module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndCutoff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous averaging of the physical longitudinal estimate

Integrate the exact translated windows in their longitudinal centre.
Cauchy--Schwarz in each window and Fubini remove the localization at
exponent four, without any lattice subdivision of the physical strip.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
set_option quotPrecheck false in
local notation "νₛ" => ((volume : Measure Point).restrict S)

private theorem fixedBoundary_subLeft_measurePreserving (s : ℝ) :
    MeasurePreserving (fun c : ℝ ↦ s - c) volume volume := by
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_left (volume : Measure ℝ) s).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem fixedBoundary_subLeft_measurableEmbedding (s : ℝ) :
    MeasurableEmbedding (fun c : ℝ ↦ s - c) := by
  exact (Homeomorph.subLeft s).toMeasurableEquiv.measurableEmbedding

/-- Integrating all translates of one actual longitudinal window returns
its scalar mass times the original integral. -/
theorem cobordismFixedBoundary_timeEnd_translateIntegral
    (μ : Measure Point) [SFinite μ] {k : ℝ → ℝ} {a : Point → ℝ}
    (hkM : Measurable k) (hkI : Integrable k) (hk : ∀ s, 0 ≤ k s)
    (haM : Measurable a) (haI : Integrable a μ) (ha : ∀ z, 0 ≤ a z) :
    Integrable (fun c : ℝ ↦ ∫ z, k (z.1 - c) * a z ∂μ) ∧
      (∫ c : ℝ, ∫ z, k (z.1 - c) * a z ∂μ) = (∫ s : ℝ, k s) * ∫ z, a z ∂μ := by
  let f (z : ℝ × Point) := k (z.2.1 - z.1) * a z.2
  have hfM : Measurable f :=
    (hkM.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)).mul (haM.comp measurable_snd)
  have hf₀ (z : ℝ × Point) : 0 ≤ f z := mul_nonneg (hk _) (ha _)
  have hInt (z : Point) : (∫ c : ℝ, f (c, z)) = (∫ s : ℝ, k s) * a z := by
    change (∫ c : ℝ, k (z.1 - c) * a z) = _
    rw [integral_mul_const]
    exact congrArg (fun q : ℝ ↦ q * a z) ((fixedBoundary_subLeft_measurePreserving z.1).integral_comp
      (fixedBoundary_subLeft_measurableEmbedding z.1) k)
  have hf : Integrable f ((volume : Measure ℝ).prod μ) := by
    apply (integrable_prod_iff' (μ := (volume : Measure ℝ)) (ν := μ) hfM.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun z ↦ ?_), ?_⟩
    · exact ((fixedBoundary_subLeft_measurePreserving z.1).integrable_comp_of_integrable hkI).mul_const (a z)
    · have hEq : (fun z ↦ ∫ c : ℝ, ‖f (c, z)‖) = fun z ↦ (∫ s : ℝ, k s) * a z := by
        funext z
        rw [← hInt z]
        exact integral_congr_ae (Eventually.of_forall (fun c ↦ Real.norm_of_nonneg (hf₀ (c, z))))
      rw [hEq]
      exact haI.const_mul _
  have hIntegrable := hf.integral_norm_prod_left
  have hEq : (fun c : ℝ ↦ ∫ z, ‖f (c, z)‖ ∂μ) = (fun c ↦ ∫ z, f (c, z) ∂μ) := by
    funext c
    exact integral_congr_ae (Eventually.of_forall (fun z ↦ Real.norm_of_nonneg (hf₀ (c, z))))
  rw [hEq] at hIntegrable
  refine ⟨hIntegrable, ?_⟩
  have H := integral_integral_swap (μ := (volume : Measure ℝ)) (ν := μ)
    (f := fun c z ↦ f (c, z)) hf
  change (∫ c : ℝ, ∫ z, f (c, z) ∂μ) = _
  rw [H]
  simp_rw [hInt, integral_const_mul]

private theorem fixedBoundary_timeEnd_normalizedWindow_sq (θ : ℝ → ℝ)
    (hθ : Integrable (fun s ↦ θ s ^ 2)) (c : ℝ) :
    Integrable (fun z : Point ↦ θ (z.1 - c) ^ 2) νₛ ∧
      (∫ z, θ (z.1 - c) ^ 2 ∂νₛ) = ∫ s : ℝ, θ s ^ 2 := by
  have hn : νₛ = (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict Width) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hShift : MeasurePreserving (fun s : ℝ ↦ s - c) volume volume := by
    simpa only [sub_eq_add_neg, add_comm] using measurePreserving_add_left (volume : Measure ℝ) (-c)
  have hsI : Integrable (fun s : ℝ ↦ θ (s - c) ^ 2) :=
    hShift.integrable_comp_of_integrable hθ
  have hOne : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ((volume : Measure ℝ).restrict Width) :=
    integrableOn_const (by simp : volume Width ≠ ⊤)
  rw [hn]
  refine ⟨by simpa only [mul_one] using hsI.mul_prod hOne, ?_⟩
  have hp := integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ).restrict Width) (fun s ↦ θ (s - c) ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one] at hp
  rw [hp, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, mul_one]
  have hEmb : MeasurableEmbedding (fun s : ℝ ↦ s - c) := by
    change MeasurableEmbedding (fun s : ℝ ↦ s + -c)
    exact (Homeomorph.addRight (-c)).toMeasurableEquiv.measurableEmbedding
  exact hShift.integral_comp hEmb (fun s : ℝ ↦ θ s ^ 2)

/-- If every translated window has a squared L²-to-L⁴ estimate, averaging
all centres gives the global L⁴ estimate with an explicit finite constant. -/
theorem cobordismFixedBoundary_timeEnd_globalFour_of_localized
    {θ : ℝ → ℝ} (hθM : Measurable θ) (hθ₂ : Integrable (fun s ↦ θ s ^ 2))
    (hθ₄ : Integrable (fun s ↦ θ s ^ 4)) (hθ₄pos : 0 < ∫ s : ℝ, θ s ^ 4)
    (hθ : ∀ s, θ s ^ 2 ≤ 1) (hθ₀ : ∀ s, 0 ≤ θ s) {C : ℝ} (hC : 0 ≤ C)
    {a b : Point → ℝ} (haM : Measurable a) (haI : Integrable a νₛ) (ha : ∀ z, 0 ≤ a z)
    (hbM : Measurable b) (hb₂ : Integrable (fun z ↦ b z ^ 2) νₛ) (hb₀ : ∀ z, 0 ≤ b z)
    (h : ∀ c : ℝ, (∫ z, θ (z.1 - c) ^ 4 * a z ∂νₛ) ≤
      C * (∫ z, θ (z.1 - c) ^ 2 * b z ∂νₛ) ^ 2) :
    ∫ z, a z ∂νₛ ≤ (C * (∫ s : ℝ, θ s ^ 2) ^ 2 / (∫ s : ℝ, θ s ^ 4)) *
      ∫ z, b z ^ 2 ∂νₛ := by
  let A (c : ℝ) := ∫ z, θ (z.1 - c) ^ 4 * a z ∂νₛ
  let F (c : ℝ) := ∫ z, θ (z.1 - c) ^ 2 * b z ^ 2 ∂νₛ
  let k₂ := ∫ s : ℝ, θ s ^ 2
  let k₄ := ∫ s : ℝ, θ s ^ 4
  have h₂ : 0 ≤ k₂ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hPoint (c : ℝ) : A c ≤ (C * k₂) * F c := by
    let T (z : Point) := θ (z.1 - c)
    have hMeas : Measurable T := hθM.comp (measurable_fst.sub measurable_const)
    obtain ⟨hT, hTm⟩ := fixedBoundary_timeEnd_normalizedWindow_sq θ hθ₂ c
    have hMeasTb : Measurable (fun z : Point ↦ T z * b z) := hMeas.mul hbM
    have hTb : Integrable (fun z : Point ↦ (T z * b z) ^ 2) νₛ := by
      apply hb₂.mono' (hMeasTb.pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun z ↦ by
        change ‖(T z * b z) ^ 2‖ ≤ b z ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hθ _)
    have hT₀ (z : Point) : 0 ≤ T z := hθ₀ _
    have hTb₀ (z : Point) : 0 ≤ T z * b z := mul_nonneg (hT₀ z) (hb₀ z)
    have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall hT₀) (Eventually.of_forall hTb₀)
      (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hT)
      (by simpa only [ENNReal.ofReal_ofNat] using
        (memLp_two_iff_integrable_sq hMeasTb.aestronglyMeasurable).2 hTb)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hHolder
    have hCS := pow_le_pow_left₀ (integral_nonneg (fun z ↦ mul_nonneg (hT₀ z) (hTb₀ z))) hHolder 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun z ↦ sq_nonneg (T z))),
      Real.sq_sqrt (integral_nonneg (fun z ↦ sq_nonneg (T z * b z)))] at hCS
    simp_rw [← mul_assoc, ← pow_two] at hCS
    change (∫ z, T z ^ 2 * b z ∂νₛ) ^ 2 ≤ (∫ z, T z ^ 2 ∂νₛ) * ∫ z, (T z * b z) ^ 2 ∂νₛ at hCS
    rw [hTm] at hCS
    simp_rw [mul_pow] at hCS
    exact ((h c).trans (mul_le_mul_of_nonneg_left hCS hC)).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨hAi, hAe⟩ := cobordismFixedBoundary_timeEnd_translateIntegral νₛ
    (hθM.pow_const 4) hθ₄ (fun s ↦ by positivity) haM haI ha
  obtain ⟨hFi, hFe⟩ := cobordismFixedBoundary_timeEnd_translateIntegral νₛ
    (hθM.pow_const 2) hθ₂ (fun s ↦ sq_nonneg _) (hbM.pow_const 2) hb₂ (fun z ↦ sq_nonneg _)
  have hA := integral_mono hAi (hFi.const_mul (C * k₂)) hPoint
  simp only [integral_const_mul] at hA
  rw [hAe, hFe] at hA
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ₄pos, mul_comm _ (∫ s : ℝ, θ s ^ 4)]
  exact hA.trans_eq (by dsimp only [k₂]; ring)

end JainFirst.Pairwise
