module

public import JainFirst.GluingSpliceWeights
public import JainFirst.StripGluingWeightedEnergy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import all JainFirst.Floer.V4.PinnedEnds

/-!
# Decaying chord errors belong to the pinned weighted spaces

A first-order exponential estimate at rate `κ` implies membership in every strip
`Lᵖ` space with the prescribed growing weight at every smaller rate `δ`. The proof
uses the actual jet of the error from a moving chord, including its time derivative.
It constructs the tail region; weighted membership is not another hypothesis.

Deriving the first-order decay estimate from native finite geometric energy for a
time-dependent Hamiltonian strip remains an open input.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open JainFirst.Floer.V4
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exponential decay at a larger rate implies actual pinned weighted `Lᵖ` membership
on any part of the strip. This includes infinite-volume observation regions. -/
theorem memLp_pinned_weight_of_exp_bound {δ κ C : ℝ} (hδκ : δ < κ)
    (p : ℝ≥0∞) {S : Set (ℝ × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {f : ℝ × ℝ → V} (hf : AEStronglyMeasurable f (volume.restrict S))
    (hbound : ∀ᵐ z ∂volume.restrict S, ‖f z‖ ≤ C * Real.exp (-(κ * |z.1|))) :
    MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) p (volume.restrict S) := by
  have hmajor := (memLp_inverse_pinnedEndMultiplier (sub_pos.mpr hδκ) p).mono_measure
    (Measure.restrict_mono hS le_rfl)
  have hw : Continuous (fun z : ℝ × ℝ ↦ sobolevEndMultiplier δ z) := by
    unfold sobolevEndMultiplier
    fun_prop
  have hmeas : AEStronglyMeasurable (fun z ↦ sobolevEndMultiplier δ z • f z)
      (volume.restrict S) := by
    simpa only [Pi.smul_def'] using hw.aestronglyMeasurable.smul hf
  refine hmajor.of_le_mul (c := C) hmeas ?_
  filter_upwards [hbound] with z hz
  rw [norm_smul, Real.norm_of_nonneg (sobolevEndMultiplier_pos δ z).le]
  calc
    _ ≤ sobolevEndMultiplier δ z * (C * Real.exp (-(κ * |z.1|))) :=
      mul_le_mul_of_nonneg_left hz (sobolevEndMultiplier_pos δ z).le
    _ = C * ‖(sobolevEndMultiplier (κ - δ) z)⁻¹‖ := by
      rw [sobolevEndMultiplier, sobolevEndMultiplier, norm_inv,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_neg]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- Subtracting a moving chord subtracts its time derivative from the classical jet.
This estimates the full jet in the actual product norm. -/
theorem norm_jet_chord_error_le {u : ℝ × ℝ → V} {x : ℝ → V} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z) (hx : DifferentiableAt ℝ x z.2) :
    ‖jet (fun q : ℝ × ℝ ↦ u q - x q.2) z‖ ≤
      ‖u z - x z.2‖ +
        ‖fderiv ℝ u z - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x z.2)‖ := by
  have hd := (hu.hasFDerivAt.sub hx.hasDerivAt.hasFDerivAt_comp_snd).congr_of_eventuallyEq
    (f₁ := fun q : ℝ × ℝ ↦ u q - x q.2)
      (Eventually.of_forall fun q ↦ by simp only [Pi.sub_apply])
  let D := fderiv ℝ u z - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x z.2)
  rw [jet_apply, hd.fderiv, Prod.norm_def, Prod.norm_def]
  refine max_le (le_add_of_nonneg_right (norm_nonneg _)) (max_le ?_ ?_)
  · exact (show ‖D (1, 0)‖ ≤ ‖D‖ by simpa using D.le_opNorm (1, 0)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  · exact (show ‖D (0, 1)‖ ≤ ‖D‖ by simpa using D.le_opNorm (0, 1)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

/-- A positive-end `C¹` chord estimate constructs a tail on which the actual pinned
weighted error jet belongs to every requested `Lᵖ` space at a strictly smaller rate. -/
theorem exists_memLp_pinned_chord_error_jet_atTop
    {u : ℝ × ℝ → V} {x : ℝ → V} (hu : ContDiff ℝ 1 u) (hx : ContDiff ℝ 1 x)
    {C κ δ : ℝ} (hδκ : δ < κ)
    (hdecay : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ +
        ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * Real.exp (-(κ * s))) (p : ℝ≥0∞) :
    ∃ a ≥ 0, MemLp (fun z ↦ sobolevEndMultiplier δ z •
      jet (fun q : ℝ × ℝ ↦ u q - x q.2) z) p
        (volume.restrict (Ici a ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hdecay
  let b := max a 0
  refine ⟨b, le_max_right _ _, ?_⟩
  have hξ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q - x q.2) := by
    simpa only [comp_apply] using hu.sub (hx.comp contDiff_snd)
  apply memLp_pinned_weight_of_exp_bound hδκ p (prod_mono (subset_univ _) Subset.rfl)
    (continuous_jet hξ).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_Ici.prod measurableSet_Icc)] with z hz
  have hz₀ : 0 ≤ z.1 := (le_max_right a 0).trans hz.1
  rw [abs_of_nonneg hz₀]
  exact (norm_jet_chord_error_le (hu.differentiable one_ne_zero z)
    (hx.differentiable one_ne_zero z.2)).trans
      (ha z.1 ((le_max_left _ _).trans hz.1) z.2 hz.2)

/-- The negative-end version uses exactly the same pinned growing weight. Its signed
exponential decay constructs the negative tail and the actual weighted error jet. -/
theorem exists_memLp_pinned_chord_error_jet_atBot
    {u : ℝ × ℝ → V} {x : ℝ → V} (hu : ContDiff ℝ 1 u) (hx : ContDiff ℝ 1 x)
    {C κ δ : ℝ} (hδκ : δ < κ)
    (hdecay : ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ +
        ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * Real.exp (κ * s)) (p : ℝ≥0∞) :
    ∃ a ≤ 0, MemLp (fun z ↦ sobolevEndMultiplier δ z •
      jet (fun q : ℝ × ℝ ↦ u q - x q.2) z) p
        (volume.restrict (Iic a ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp hdecay
  let b := min a 0
  refine ⟨b, min_le_right _ _, ?_⟩
  have hξ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q - x q.2) := by
    simpa only [comp_apply] using hu.sub (hx.comp contDiff_snd)
  apply memLp_pinned_weight_of_exp_bound hδκ p (prod_mono (subset_univ _) Subset.rfl)
    (continuous_jet hξ).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_Iic.prod measurableSet_Icc)] with z hz
  have hz₀ : z.1 ≤ 0 := hz.1.trans (min_le_right a 0)
  rw [abs_of_nonpos hz₀, mul_neg, neg_neg]
  exact (norm_jet_chord_error_le (hu.differentiable one_ne_zero z)
    (hx.differentiable one_ne_zero z.2)).trans
      (ha z.1 (hz.1.trans (min_le_left _ _)) z.2 hz.2)

end JainFirst.StripGluing
