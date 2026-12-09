module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseArcs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.StableExtraction3Automorphisms

/-!
# Exact ghost rescaling for every phase near a collision

The real radius is read from the physical circle. Its Möbius
involution fixes the normalized gauge of the node and reads the
second mark as the specified ghost input.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false

abbrev GhostRadius := Ico (0 : ℝ) 1

private def radiusFromCircle (w : Circle) : ℝ :=
  max 0 (w : ℂ).re / (1 + |(w : ℂ).im|)

private theorem continuous_radiusFromCircle : Continuous radiusFromCircle := by
  have hR : Continuous (fun w : Circle ↦ (w : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have hI : Continuous (fun w : Circle ↦ (w : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  exact (continuous_const.max hR).div (continuous_const.add hI.abs) (fun w ↦ by positivity)

/-- The actual ghost radius determined by an unbroken phase. -/
def phaseGhostRadius (w : MinimumPhase) : GhostRadius :=
  ⟨radiusFromCircle w.val, by
    have hIm := abs_pos.2 (phase_im_ne_zero w)
    have hRe : (w.val : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq w.val.norm_coe
    have hden : 0 < (1 : ℝ) + |(w.val : ℂ).im| := by positivity
    refine ⟨div_nonneg (le_max_left _ _) hden.le, (div_lt_one hden).2 ?_⟩
    exact (max_le zero_le_one hRe).trans_lt (lt_add_of_pos_right _ hIm)⟩

theorem phaseGhostRadius_tendsto (w : ℕ → MinimumPhase)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    Tendsto (fun n ↦ (phaseGhostRadius (w n) : ℝ)) atTop (𝓝 1) := by
  have ht := continuous_radiusFromCircle.continuousAt.tendsto.comp h
  have h_one : radiusFromCircle 1 = 1 := by simp [radiusFromCircle]
  simpa only [phaseGhostRadius, h_one, Function.comp_def] using ht

private theorem ghostRadius_norm (r : GhostRadius) : ‖((r : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.property.1]
  exact r.property.2

/-- The physical disc automorphism at an arbitrary actual ghost radius. -/
def ghostRadiusGauge (r : GhostRadius) : DiscAutomorphism :=
  (StableExtraction.moebiusDisc (r : ℝ) (ghostRadius_norm r)).trans
    (StableExtraction.rotationDisc (-1) (by simp))

theorem ghostRadiusGauge_apply (r : GhostRadius) (z : ℂ) :
    (ghostRadiusGauge r).toFun z = collisionGaugeFormula (r.val, z) := by
  unfold ghostRadiusGauge collisionGaugeFormula
  simp [DiscAutomorphism.trans, StableExtraction.moebiusDisc, StableExtraction.rotationDisc,
    blaschkeFactor_of_norm_lt_one (ghostRadius_norm r), ← neg_div, neg_sub]

theorem ghostRadiusGauge_inv (r : GhostRadius) (z : ℂ) :
    (ghostRadiusGauge r).invFun z = (ghostRadiusGauge r).toFun z := by
  rw [ghostRadiusGauge_apply]
  have hn : ‖-((r : ℝ) : ℂ)‖ < 1 := by simpa only [norm_neg] using ghostRadius_norm r
  unfold ghostRadiusGauge collisionGaugeFormula
  simp [DiscAutomorphism.trans, StableExtraction.moebiusDisc, StableExtraction.rotationDisc,
    blaschkeFactor_of_norm_lt_one hn, sub_eq_add_neg, add_comm]

@[simp] theorem ghostRadiusGauge_neg_one (r : GhostRadius) :
    (ghostRadiusGauge r).toFun (-1) = 1 := by
  rw [ghostRadiusGauge_apply]
  have h : (1 : ℂ) + (r.val : ℂ) ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp at he'
    linarith [r.property.1]
  simpa only [collisionGaugeFormula, sub_neg_eq_add, mul_neg_one, add_comm] using div_self h

private theorem radius_identities (w : MinimumPhase) (hRe : 0 ≤ (w.val : ℂ).re) :
    (phaseGhostRadius w : ℝ) * (1 + |(w.val : ℂ).im|) = (w.val : ℂ).re ∧
    (phaseGhostRadius w : ℝ) * (w.val : ℂ).re = 1 - |(w.val : ℂ).im| := by
  let z := (w.val : ℂ)
  let r := (phaseGhostRadius w : ℝ)
  have hden : (1 : ℝ) + |z.im| ≠ 0 := by positivity
  have h1 : r * (1 + |z.im|) = z.re := by
    change (max 0 z.re / (1 + |z.im|)) * (1 + |z.im|) = z.re
    rw [max_eq_right hRe, div_mul_cancel₀ _ hden]
  have hnorm := Complex.normSq_eq_norm_sq z
  rw [w.val.norm_coe, Complex.normSq_apply] at hnorm
  refine ⟨h1, (mul_left_inj' hden).mp ?_⟩
  calc
    r * z.re * (1 + |z.im|) = r * (1 + |z.im|) * z.re := by ring
    _ = z.re * z.re := by rw [h1]
    _ = (1 - |z.im|) * (1 + |z.im|) := by
      nlinarith only [hnorm, sq_abs z.im]

/-- Every sufficiently near physical phase gives its actual pulled-back
input mark in the fixed ordered ghost chart. -/
theorem phaseGhostRadiusGauge_mark (w : MinimumPhase) (upper : Bool)
    (hRe : 0 ≤ (w.val : ℂ).re) (hSector : phaseSector w = upper) :
    (ghostRadiusGauge (phaseGhostRadius w)).toFun (ghostInputPosition upper) = (w.val : ℂ) := by
  rw [ghostRadiusGauge_apply, collisionGaugeFormula]
  have hden := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (show ‖(ghostInputPosition upper : ℂ)‖ ≤ 1 from (mem_sphere_zero_iff_norm.1
      (ghostInputPosition upper).property).le) (ghostRadius_norm (phaseGhostRadius w))
  rw [Complex.conj_ofReal] at hden
  apply (div_eq_iff hden).2
  obtain ⟨hR, hI⟩ := radius_identities w hRe
  cases upper
  · have him : (w.val : ℂ).im < 0 := by
      have hnot : ¬ 0 < (w.val : ℂ).im := fun h ↦
        Bool.false_ne_true (hSector.symm.trans ((phaseSector_eq_true_iff w).2 h))
      exact lt_of_le_of_ne (le_of_not_gt hnot) (phase_im_ne_zero w)
    rw [abs_of_neg him] at hR hI
    apply Complex.ext <;> simp [ghostInputPosition] <;> nlinarith only [hR, hI]
  · have him : 0 < (w.val : ℂ).im := (phaseSector_eq_true_iff w).1 hSector
    rw [abs_of_pos him] at hR hI
    apply Complex.ext <;> simp [ghostInputPosition] <;> nlinarith only [hR, hI]

/-- A fixed-sector sequence approaching the collision eventually has the
exact canonical ghost input mark after the radius reparametrization. -/
theorem actual_collision_gauge_eventually (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    ∀ᶠ n in atTop,
      (ghostRadiusGauge (phaseGhostRadius (w n))).invFun ((w n).val : ℂ) =
        (ghostInputPosition upper : ℂ) := by
  have hre : Continuous (fun v : Circle ↦ (v : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have hReal : Tendsto (fun n ↦ ((w n).val : ℂ).re) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Circle.coe_one, Complex.one_re] using
      hre.continuousAt.tendsto.comp hlim
  filter_upwards [hsector, hReal.eventually (lt_mem_nhds zero_lt_one)] with n hn hr
  rw [← phaseGhostRadiusGauge_mark (w n) upper hr.le hn]
  exact (ghostRadiusGauge (phaseGhostRadius (w n))).inverse.1
    (sphere_subset_closedBall (ghostInputPosition upper).property)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
