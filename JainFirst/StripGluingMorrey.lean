module

public import JainFirst.StripGluingSobolev
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Prod
import all JainFirst.StripGluingSobolev

/-!
# Morrey control of strip corrections

For `2 < p < ∞`, the completed boundary test-section space embeds continuously in bounded
continuous functions on the closed strip. The estimate is uniform along the entire strip.
The argument is the strip Morrey proof in newer Tau Ceti, using the pinned potential estimate
on translates of a fixed rectangle. No Fredholm or nonlinear-chart hypothesis enters it.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_fderiv_le_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖fderiv ℝ ξ z‖ ≤ 2 * ‖jet ξ z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    ‖fderiv ℝ ξ z w‖ = ‖w.1 • fderiv ℝ ξ z (1, 0) + w.2 • fderiv ℝ ξ z (0, 1)‖ := by
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
    _ ≤ |w.1| * ‖fderiv ℝ ξ z (1, 0)‖ + |w.2| * ‖fderiv ℝ ξ z (0, 1)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        (w.1 • fderiv ℝ ξ z (1, 0)) (w.2 • fderiv ℝ ξ z (0, 1))
    _ ≤ ‖w‖ * ‖jet ξ z‖ + ‖w‖ * ‖jet ξ z‖ := by
      gcongr
      · exact norm_fst_le w
      · exact norm_fderiv_one_zero_le_norm_jet ξ z
      · exact norm_snd_le w
      · exact norm_fderiv_zero_one_le_norm_jet ξ z
    _ = (2 * ‖jet ξ z‖) * ‖w‖ := by ring

/-- Uniform pointwise Morrey control by the strip jet norm, including the boundary lines.
The constant depends on the exponent and fibre, and is independent of longitudinal position.
-/
theorem exists_enorm_le_mul_eLpNorm_jet [CompleteSpace V] {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiffOn ℝ 1 ξ (univ ×ˢ Ioo 0 1) →
      ContinuousOn ξ (univ ×ˢ Icc 0 1) → ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
        ‖ξ z‖ₑ ≤ C * eLpNorm (jet ξ) p stripMeasure := by
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by simpa using hp
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ (ℝ × ℝ) /
    finrank ℝ (ℝ × ℝ)) / 2 *
      ENNReal.ofReal ((finrank ℝ (ℝ × ℝ) * volume.real (ball (0 : ℝ × ℝ) 1) *
        (p - 1) / (p - finrank ℝ (ℝ × ℝ))) ^ (1 - 1 / (p : ℝ)) *
          (2 : ℝ) ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ)))
  let B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(p : ℝ)⁻¹)
  have hfin : A * 2 + B ≠ ∞ := by dsimp [A, B]; finiteness
  refine ⟨(A * 2 + B).toNNReal, fun {ξ} hξ hξc ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  have hint : ∀ z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1,
      ‖ξ z‖ₑ ≤ (A * 2 + B) * eLpNorm (jet ξ) p stripMeasure := by
    intro z hz
    let Ω := Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ioo (0 : ℝ) 1
    have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
    have hzΩ : z ∈ Ω := ⟨⟨by linarith, by linarith⟩, hz.2⟩
    have hΩs : Ω ⊆ univ ×ˢ Ioo 0 1 := prod_mono (subset_univ _) subset_rfl
    have hξΩ : ContDiffOn ℝ 1 ξ Ω := hξ.mono hΩs
    have hΩμ : volume Ω = 2 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      have h : z.1 + 1 - (z.1 - 1) = 2 := by ring
      norm_num [h]
    have hΩb : Ω ⊆ closedBall z 2 := by
      intro w hw
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        abs_le.mpr ⟨by linarith [hw.2.1, hz.2.2], by linarith [hw.2.2, hz.2.1]⟩⟩
    have hpot := enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
      (μ := volume) hΩo hξΩ (((convex_Ioo _ _).prod (convex_Ioo _ _)).starConvex hzΩ)
      hΩb subset_rfl (by rw [hΩμ]; norm_num) hp'
    rw [hΩμ] at hpot
    have havg := enorm_setAverage_le (f := ξ) (mu := volume) (s := Ω) (p := p)
      (by exact_mod_cast (show (1 : ℝ≥0) ≤ p from (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le))
      (by simp)
    rw [hΩμ, ENNReal.coe_toReal] at havg
    have hμ : volume.restrict Ω ≤ stripMeasure :=
      Measure.restrict_mono (hΩs.trans (prod_mono subset_rfl Ioo_subset_Icc_self)) le_rfl
    have hval : eLpNorm ξ p (volume.restrict Ω) ≤ eLpNorm (jet ξ) p stripMeasure :=
      (eLpNorm_mono (hξΩ.continuousOn.aestronglyMeasurable hΩo.measurableSet)
        (norm_le_norm_jet ξ)).trans (eLpNorm_mono_measure _ hμ)
    have hder : eLpNorm (fderiv ℝ ξ) p (volume.restrict Ω) ≤
        2 * eLpNorm (jet ξ) p stripMeasure :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hξΩ.continuousOn_fderiv_of_isOpen hΩo le_rfl).aestronglyMeasurable
          hΩo.measurableSet) (.of_forall (norm_fderiv_le_jet ξ)) p).trans
        (by simpa using mul_le_mul_right (eLpNorm_mono_measure (jet ξ) hμ) 2)
    calc
      ‖ξ z‖ₑ = ‖(ξ z - ⨍ w in Ω, ξ w) + ⨍ w in Ω, ξ w‖ₑ := by
        rw [sub_add_cancel]
      _ ≤ ‖ξ z - ⨍ w in Ω, ξ w‖ₑ + ‖⨍ w in Ω, ξ w‖ₑ := eNorm_add_le _ _
      _ ≤ A * (2 * eLpNorm (jet ξ) p stripMeasure) +
          B * eLpNorm (jet ξ) p stripMeasure :=
        add_le_add (hpot.trans (mul_le_mul_right hder A))
          (havg.trans (mul_le_mul_right hval B))
      _ = (A * 2 + B) * eLpNorm (jet ξ) p stripMeasure := by ring
  intro z hz
  have hcl : z ∈ closure ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    rwa [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
  exact ContinuousWithinAt.closure_le hcl
    ((continuous_eNorm.continuousAt.comp_continuousWithinAt (hξc z hz)).mono
      (prod_mono subset_rfl Ioo_subset_Icc_self)) continuousWithinAt_const hint

end JainFirst.StripGluing.Sobolev
