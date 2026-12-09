module

public import JainFirst.Unconditional.Extraction.EnergyArea.EndStokes
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A longitudinal cutoff band converges to the Hamiltonian action of its end. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "T" => Ioo (0 : ℝ) 1
local notation "ν" => volume.restrict T

/-- Bounded continuous end data are integrable against the translated derivative
of the transition function on the whole open strip. -/
theorem integrable_endFluxWeight {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B) {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ deriv Real.smoothTransition (c * q.1 - R) * h q)
      (volume.prod ν) := by
  have hβ : Integrable (fun s : ℝ ↦ deriv Real.smoothTransition (c * s - R)) :=
    (Real.smoothTransition.integrable_deriv.comp_sub_right R).comp_mul_left' hc
  have hbt : Integrable (fun _ : ℝ ↦ B) ν := integrableOn_const (by simp)
  apply (hβ.mul_prod hbt).mono'
    (show AEStronglyMeasurable (fun q : ℝ × ℝ ↦ deriv Real.smoothTransition (c * q.1 - R) * h q)
      (volume.prod ν) from
      ((Real.smoothTransition.differentiable_deriv.continuous.comp
        (continuous_const.mul continuous_fst |>.sub continuous_const)).mul hh).aestronglyMeasurable)
  apply Eventually.of_forall
  intro q
  rw [norm_mul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
  exact mul_le_mul_of_nonneg_left (hB q) Real.smoothTransition.monotone.deriv_nonneg

/-- Fubini writes the two-dimensional cutoff flux as an average of slice actions. -/
theorem integral_endFluxWeight {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B) {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    (∫ q in openStrip, c * deriv Real.smoothTransition (c * q.1 - R) * h q) =
      c * ∫ s : ℝ, deriv Real.smoothTransition (c * s - R) * ∫ t in T, h (s, t) := by
  have hi := integrable_endFluxWeight hh hB hc R
  have hstrip : openStrip = (univ : Set ℝ) ×ˢ T := by ext q; simp only [openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [hstrip]
  simp_rw [mul_assoc]
  rw [integral_const_mul, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [integral_const_mul]

/-- The exact signed Hamiltonian end contribution is recovered by the cutoff
bands. Both signs of the end coordinate are allowed. -/
theorem tendsto_integral_endFlux {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B) {c : ℝ} (hc : c ≠ 0)
    {b : ℝ → ℝ}
    (hlim : ∀ t ∈ T, Tendsto (fun s : ℝ ↦ h (c⁻¹ * s, t)) atTop (𝓝 (b t))) :
    Tendsto (fun R : ℝ ↦ ∫ q in openStrip,
      c * deriv Real.smoothTransition (c * q.1 - R) * h q) atTop
      (𝓝 (c * |c|⁻¹ * ∫ t in T, b t)) := by
  let a (s : ℝ) := ∫ t in T, h (s, t)
  have ha : Tendsto (fun s : ℝ ↦ a (c⁻¹ * s)) atTop (𝓝 (∫ t in T, b t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ B)
      (Eventually.of_forall fun s ↦
        (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ hB (c⁻¹ * s, t))
      (integrableOn_const (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hlim t ht
  have hi (R : ℝ) : Integrable (fun s : ℝ ↦ deriv Real.smoothTransition (c * s - R) * a s) := by
    have h := (integrable_endFluxWeight hh hB hc R).integral_prod_left
    simpa only [a, integral_const_mul] using h
  have h := Real.smoothTransition.tendsto_integral_deriv_mul_sub_mul ha (Eventually.of_forall hi)
  have h' := h.const_mul c
  simp only [← mul_assoc] at h'
  exact h'.congr (fun R ↦ (integral_endFluxWeight hh hB hc R).symm)

end JainFirst.Unconditional.Extraction.EnergyArea
