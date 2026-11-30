module

public import JainFirst.NativeStripMovingNeck
import all JainFirst.NativeStripMovingNeck
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Neck width and derivatives from uniform local mass

The mass of each fixed-radius window is assumed to vanish uniformly.
The total mass of the expanding neck is unrestricted here.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord D L₀ L₁}

private def centralNeckWindow : Set ℂ := complexStrip ∩ closedBall 0 2

private theorem centralNeckWindow_at_zero :
    affineFootprint (0 : ℂ) 1 centralNeckWindow = centralNeckWindow := by
  have h : (fun z : ℂ ↦ (0 : ℂ) + (1 : ℝ) • z) = id := by funext z; simp
  rw [affineFootprint, h, image_id]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem shifted_mass_tendsto_zero
    (u : ℕ → Strip D input output) {core : ℕ → Set ℝ}
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      (∫ z in affineFootprint (s : ℂ) 1 centralNeckWindow, (u n).complexDensity z) < ε)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ core (ν n)) :
    Tendsto (fun n ↦ ∫ z in centralNeckWindow,
      ((u (ν n)).longitudinalShift (s n)).complexDensity z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hν.eventually (hMass ε hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg
    ((u (ν n)).longitudinalShift (s n)).complexDensity_nonneg)]
  have hK : IsCompact centralNeckWindow := nativeNeck_centralCompact
  rw [(u (ν n)).longitudinalShift_mass (s n) hK.measurableSet]
  exact hn (s n) (hs n)

/-- The original moving neck has uniform slice and within-gradient
control when its local masses tend uniformly to zero. This supplies
confinement data before any vanishing of the total neck energy is known. -/
theorem nativeStrip_locallySmallNeck_controls
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) {core : ℕ → Set ℝ}
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε) :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ core n, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((u n).complexMap ((s : ℂ) + t • Complex.I)) ((u n).complexMap (s : ℂ)) < ε) ∧
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ complexStrip, z.re ∈ core n →
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ B := by
  classical
  have hW (n : ℕ) (s : ℝ) (hs : s ∈ ({0} : Set ℝ)) :
      affineFootprint (s : ℂ) 1 centralNeckWindow ⊆ centralNeckWindow := by
    rw [mem_singleton_iff.1 hs, Complex.ofReal_zero, centralNeckWindow_at_zero]
  refine ⟨?_, ?_⟩
  · intro ε hε
    by_contra! hbad
    have hfreq : ∃ᶠ n in atTop, ∃ s ∈ core n, ∃ t ∈ Icc (0 : ℝ) 1,
        ε ≤ dist ((u n).complexMap ((s : ℂ) + t • Complex.I)) ((u n).complexMap (s : ℂ)) :=
      (not_eventually.1 hbad).mono fun _ hn ↦ not_not.mp hn
    obtain ⟨ν, hν, hh⟩ := extraction_of_frequently_atTop hfreq
    choose s hs t ht hwide using hh
    let v (n : ℕ) := (u (ν n)).longitudinalShift (s n)
    have hE (n : ℕ) : (v n).energy ≤ A :=
      ((u (ν n)).longitudinalShift_energy (s n)).trans_le (hA _)
    have hm := shifted_mass_tendsto_zero u hMass hν.tendsto_atTop hs
    have hsmall := nativeStrip_movingNeck_sliceWidth he he' hω hj₀ hj₁ hL₀ hL₁
      v hH hE hW hm ε hε
    obtain ⟨n, hn⟩ := hsmall.exists
    have H := hn 0 (mem_singleton _) (t n) (ht n)
    apply not_lt_of_ge (hwide n)
    simpa only [v, Strip.longitudinalShift_complexMap, Complex.ofReal_zero, zero_add,
      add_comm (t n • Complex.I) (s n : ℂ)] using H
  · by_contra! hbad
    have hfail (k : ℕ) : ∃ n ≥ k, ∃ z ∈ complexStrip, z.re ∈ core n ∧
        (k : ℝ) < ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ := by
      obtain ⟨n, hn, ht⟩ := frequently_atTop.1 (not_eventually.1 (hbad (k : ℝ))) k
      exact ⟨n, hn, not_not.mp ht⟩
    choose ν hν z hz hzc hlarge using hfail
    let s (n : ℕ) := (z n).re
    let x (n : ℕ) := z n - (s n : ℂ)
    let v (n : ℕ) := (u (ν n)).longitudinalShift (s n)
    have hν' : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
    have hE (n : ℕ) : (v n).energy ≤ A :=
      ((u (ν n)).longitudinalShift_energy (s n)).trans_le (hA _)
    have hm := shifted_mass_tendsto_zero u hMass hν' hzc
    obtain ⟨B, hB⟩ := nativeStrip_movingNeck_gradientBound he he' hω hj₀ hj₁ hL₀ hL₁
      v hH hE hW hm
    have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, hnB⟩ := (hB.and (hcast.eventually (eventually_gt_atTop B))).exists
    have hxS : x n ∈ complexStrip := by
      have h : (z n).im ∈ Icc (0 : ℝ) 1 := hz n
      simpa [x, complexStrip] using h
    have hx₀ : (x n).re ∈ ({0} : Set ℝ) := by simp [x, s]
    have hb := hn (x n) hxS hx₀
    rw [(u (ν n)).longitudinalShift_fderivWithin (he'.contMDiff.of_le (by simp)) (s n) hxS,
      show x n + (s n : ℂ) = z n from sub_add_cancel _ _] at hb
    exact (not_lt_of_ge (hb.trans hnB.le)) (hlarge n)

end JainFirst.Floer
