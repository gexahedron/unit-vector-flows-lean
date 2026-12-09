module

public import JainFirst.StripGluingMorrey
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Integral.Average
import all JainFirst.StripGluingMorrey
import all JainFirst.StripGluingSobolev

/-! Uniform Morrey control at the centre of a translated finite strip
window, with no assumption outside that window. -/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface

open TauCeti.StripSobolev StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The same local constant works at every position of either polygon end,
up to both boundary edges. -/
theorem exists_enorm_le_rectangle_eLpNorm_jet {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ (s : ℝ) {f : ℝ × ℝ → V},
      ContDiffOn ℝ 1 f (Ioo (s - 1) (s + 1) ×ˢ Ioo 0 1) →
      ContinuousOn f (Icc (s - 1) (s + 1) ×ˢ Icc 0 1) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (s, t)‖ₑ ≤ C * eLpNorm (jet f) p
        (volume.restrict (Ioo (s - 1) (s + 1) ×ˢ Ioo (0 : ℝ) 1)) := by
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by simpa using hp
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ (ℝ × ℝ) /
    finrank ℝ (ℝ × ℝ)) / 2 *
      ENNReal.ofReal ((finrank ℝ (ℝ × ℝ) * volume.real (ball (0 : ℝ × ℝ) 1) *
        (p - 1) / (p - finrank ℝ (ℝ × ℝ))) ^ (1 - 1 / (p : ℝ)) *
          (2 : ℝ) ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ)))
  let B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(p : ℝ)⁻¹)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num)) ENNReal.ofReal_ne_top
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)
  have hfin : A * 2 + B ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hA (by norm_num), hB⟩
  refine ⟨(A * 2 + B).toNNReal, fun s {f} hf hfc t ht ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  let Ω : Set (ℝ × ℝ) := Ioo (s - 1) (s + 1) ×ˢ Ioo (0 : ℝ) 1
  let K : Set (ℝ × ℝ) := Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩK : Ω ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hs : s ∈ Ioo (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
  have hΩμ : volume Ω = 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h : s + 1 - (s - 1) = 2 := by ring
    norm_num [h]
  have hint (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
      ‖f (s, t₀)‖ₑ ≤ (A * 2 + B) * eLpNorm (jet f) p (volume.restrict Ω) := by
    have hzΩ : (s, t₀) ∈ Ω := ⟨hs, ht₀⟩
    have hΩb : Ω ⊆ closedBall (s, t₀) 2 := by
      intro w hw
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        abs_le.mpr ⟨by linarith [hw.2.1, ht₀.2], by linarith [hw.2.2, ht₀.1]⟩⟩
    have hpot := enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
      (μ := volume) hΩo hf (((convex_Ioo _ _).prod (convex_Ioo _ _)).starConvex hzΩ)
      hΩb subset_rfl (by rw [hΩμ]; norm_num) hp'
    rw [hΩμ] at hpot
    have havg := enorm_setAverage_le (f := f) (mu := volume) (s := Ω) (p := p)
      (by exact_mod_cast (show (1 : ℝ≥0) ≤ p from (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le))
      ENNReal.coe_ne_top
    rw [hΩμ, ENNReal.coe_toReal] at havg
    have hval : eLpNorm f p (volume.restrict Ω) ≤ eLpNorm (jet f) p (volume.restrict Ω) :=
      eLpNorm_mono (hf.continuousOn.aestronglyMeasurable hΩo.measurableSet) (norm_le_norm_jet f)
    have hder : eLpNorm (fderiv ℝ f) p (volume.restrict Ω) ≤
        2 * eLpNorm (jet f) p (volume.restrict Ω) := by
      simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hf.continuousOn_fderiv_of_isOpen hΩo le_rfl).aestronglyMeasurable hΩo.measurableSet)
        (.of_forall (norm_fderiv_le_jet f)) p
    calc
      ‖f (s, t₀)‖ₑ = ‖(f (s, t₀) - ⨍ w in Ω, f w) + ⨍ w in Ω, f w‖ₑ := by
        rw [sub_add_cancel]
      _ ≤ ‖f (s, t₀) - ⨍ w in Ω, f w‖ₑ + ‖⨍ w in Ω, f w‖ₑ := eNorm_add_le _ _
      _ ≤ A * (2 * eLpNorm (jet f) p (volume.restrict Ω)) +
          B * eLpNorm (jet f) p (volume.restrict Ω) :=
        add_le_add (hpot.trans (mul_le_mul_right hder A))
          (havg.trans (mul_le_mul_right hval B))
      _ = _ := by ring
  have hproj : MapsTo (fun t : ℝ ↦ (s, t)) (Icc 0 1) K :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self hs, h⟩
  have hc : ContinuousOn (fun t : ℝ ↦ f (s, t)) (Icc (0 : ℝ) 1) :=
    hfc.comp ((continuous_const.prodMk continuous_id).continuousOn) hproj
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact ContinuousWithinAt.closure_le hcl
    ((continuous_eNorm.continuousAt.comp_continuousWithinAt (hc t ht)).mono Ioo_subset_Icc_self)
    continuousWithinAt_const hint

end JainFirst.NativeInterface
