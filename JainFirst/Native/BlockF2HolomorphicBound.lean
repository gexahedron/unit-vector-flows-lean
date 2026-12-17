module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform integral control for reflected holomorphic coordinates

The mean-value bound and finite-volume Hölder comparison give a uniform
bound on any subset with one fixed interior ball radius.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- A holomorphic (Lᵖ) representative is uniformly bounded at all points that
admit an interior ball of one fixed positive radius. -/
theorem exists_norm_bound_at_ball_centers_of_holomorphic_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens ℂ} {f : ℂ → F} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hf : DifferentiableOn ℂ f U) (hLp : MemLp f q (volume.restrict (U : Set ℂ)))
    {r : ℝ} (hr : 0 < r) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, closedBall z r ⊆ U → ‖f z‖ ≤ C := by
  let a : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal
  let b : ℝ≥0∞ := volume (ball (0 : ℂ) r) ^ a
  let c : ℝ := (volume.real (ball (0 : ℂ) r))⁻¹
  let d := eLpNorm f q (volume.restrict (U : Set ℂ))
  have ha : 0 ≤ a := by
    have hq' : 1 ≤ q.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hq_top hq
    have hinv : (1 : ℝ) / q.toReal ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by simpa using hq')
    simpa [a] using sub_nonneg.mpr hinv
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha measure_ball_lt_top.ne
  have hd : d ≠ ⊤ := hLp.eLpNorm_ne_top
  have hc : 0 ≤ c := inv_nonneg.2 measureReal_nonneg
  refine ⟨c * (d * b).toReal, mul_nonneg hc ENNReal.toReal_nonneg, fun z hz ↦ ?_⟩
  let ν := volume.restrict (ball z r)
  have hν : ν ≤ volume.restrict (U : Set ℂ) :=
    Measure.restrict_mono_set volume (ball_subset_closedBall.trans hz)
  have hm : AEStronglyMeasurable f ν := hLp.aestronglyMeasurable.mono_measure hν
  have hLpCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) hq hm
  have hMeas : ν univ ^ a = b := by
    simp [ν, b, Measure.addHaar_ball_center]
  change eLpNorm f 1 ν ≤ eLpNorm f q ν * ν univ ^ a at hLpCompare
  rw [hMeas] at hLpCompare
  have hLpBall : eLpNorm f 1 ν ≤ d * b := by
    refine hLpCompare.trans ?_
    have h := eLpNorm_mono_measure (p := q) f hν
    gcongr
  have hInt : ∫ w in ball z r, ‖f w‖ ≤ (d * b).toReal := by
    have he : (∫ w in ball z r, ‖f w‖) = (eLpNorm f 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      exact integral_norm_eq_lintegral_eNorm hm
    rw [he]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hd hb) hLpBall
  exact (TauCeti.HolomorphicFunctions.norm_le_ball_integral hf hr hz).trans
    (mul_le_mul_of_nonneg_left hInt hc)

/-- Schwarz symmetry propagates the finite-exponent norm from the upper half
of an invariant domain to the entire domain. -/
theorem memLp_of_memLp_upper_of_conjSymmetry
    {U : Opens ℂ} {f : ℂ → ℂ} {q : ℝ≥0∞}
    (hU : MapsTo (starRingEnd ℂ) U U)
    (hf : ∀ z ∈ U, f (conj z) = conj (f z))
    (hLp : MemLp f q (volume.restrict ((U : Set ℂ) ∩ {z | 0 ≤ z.im}))) :
    MemLp f q (volume.restrict (U : Set ℂ)) := by
  let ν := volume.restrict (U : Set ℂ)
  let H : Set ℂ := {z | 0 ≤ z.im}
  let Hpos : Set ℂ := {z | 0 < z.im}
  have hH : MeasurableSet H := measurableSet_le measurable_const Complex.measurable_im
  have hpos : Hpos ⊆ H := by
    intro z hz
    change 0 ≤ z.im
    exact (show 0 < z.im from hz).le
  have hpre : (conjLIE : ℂ → ℂ) ⁻¹' (U : Set ℂ) = U := by
    ext z
    change (conjLIE z ∈ (U : Set ℂ)) ↔ z ∈ (U : Set ℂ)
    rw [conjLIE_apply]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hU hz⟩
    have hzz : conj (conj z) ∈ (U : Set ℂ) := hU hz
    simpa only [Complex.conj_conj] using hzz
  have hMP : MeasurePreserving conjLIE ν ν := by
    have h := conjLIE.measurePreserving.restrict_preimage_emb
      conjLIE.toHomeomorph.measurableEmbedding (U : Set ℂ)
    rw [hpre] at h
    exact h
  have hHpre : (conjLIE : ℂ → ℂ) ⁻¹' Hpos = Hᶜ := by
    ext z
    change (0 < (conjLIE z).im) ↔ ¬ 0 ≤ z.im
    simp [conjLIE_apply, not_le]
  have hMPhalf : MeasurePreserving conjLIE (ν.restrict Hᶜ) (ν.restrict Hpos) := by
    have h := hMP.restrict_preimage_emb conjLIE.toHomeomorph.measurableEmbedding Hpos
    rw [hHpre] at h
    exact h
  have hUp : MemLp f q (ν.restrict H) := by
    change MemLp f q ((volume.restrict (U : Set ℂ)).restrict H)
    rw [Measure.restrict_restrict hH, Set.inter_comm]
    exact hLp
  have hComp : MemLp (f ∘ conjLIE) q (ν.restrict Hᶜ) :=
    (hUp.mono_measure (Measure.restrict_mono_set _ hpos)).comp_measurePreserving hMPhalf
  have hReflect := conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hComp
  have hUae : ∀ᵐ z ∂ν.restrict Hᶜ, z ∈ (U : Set ℂ) :=
    (ae_restrict_mem U.isOpen.measurableSet).filter_mono (ae_mono Measure.restrict_le_self)
  have hDown : MemLp f q (ν.restrict Hᶜ) := by
    apply MemLp.ae_eq _ hReflect
    filter_upwards [hUae] with z hz
    change conjLIE (f (conjLIE z)) = f z
    simp [conjLIE_apply, hf z hz]
  change MemLp f q ν
  rw [← Measure.restrict_add_restrict_compl hH (μ := ν)]
  exact hUp.add_measure hDown

end JainFirst.Native.Slice.Block
