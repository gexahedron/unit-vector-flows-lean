module

public import JainFirst.NativeStripShiftDerivative
public import JainFirst.NativeStripLocallySmallNeck
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.Concentration
public import JainFirst.Unconditional.CrossBlock.Compactness.CompactMass
import all JainFirst.NativeStripMovingNeck
import all JainFirst.NativeStripLocallySmallNeck
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Confined neck slice and gradient control

Package P7 (first file) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `nativeStrip_movingNeck_sliceWidth` and `nativeStrip_movingNeck_gradientBound`
  (`JainFirst/NativeStripMovingNeck.lean:65` and `:122`),
* `nativeStrip_locallySmallNeck_controls` (`JainFirst/NativeStripLocallySmallNeck.lean:67`)

for zero-Hamiltonian strips with values in a compact set `K` of a target which need not be compact, with closed
labels whose carriers need not be compact.

Changes against the base proofs:

* the small-window collapse and the concentration subsequence are the confined ones of package P5b
  (`exists_nativeStrip_smallWindow_collapse_confined`, `exists_homogeneousStrip_concentration_subseq_confined`);
* their confinement hypothesis for the recentred strips `(u (ν n)).longitudinalShift (s n)` is
  `Strip.range_longitudinalShift_subset` (package P0);
* the base compact window `K` of the gradient bound is renamed `K'`, `K` being the compact target region; the base
  family of mass windows `W` is renamed `Wn`, `W` being the ambient normed space.

The private base helpers `nativeNeck_mass_of_recentered`, `nativeNeck_centralCompact`, `centralNeckWindow`,
`centralNeckWindow_at_zero` and `shifted_mass_tendsto_zero` do not involve the target's compactness and are reused
through `import all`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : Floer.StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {input output : Floer.HamiltonianChord P L₀ L₁}

/-- **Confined moving-neck slice width.** Copy of `nativeStrip_movingNeck_sliceWidth` for strips with values in a
compact set `K` of a target which need not be compact: the actual original strip maps have uniformly small slice
diameter everywhere in the moving neck core. -/
theorem nativeStrip_movingNeck_sliceWidth_confined
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip P input output) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {Wn : ℕ → Set ℂ} {core : ℕ → Set ℝ}
    (hW : ∀ n s, s ∈ core n → affineFootprint (s : ℂ) 1
      (complexStrip ∩ closedBall 0 2) ⊆ Wn n)
    (hMass : Tendsto (fun n ↦ ∫ z in Wn n, (u n).complexDensity z) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ core n, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((u n).complexMap ((s : ℂ) + t • Complex.I)) ((u n).complexMap (s : ℂ)) < ε := by
  classical
  intro ε hε
  by_contra! hbad
  have hfreq : ∃ᶠ n in atTop, ∃ s ∈ core n, ∃ t ∈ Icc (0 : ℝ) 1,
      ε ≤ dist ((u n).complexMap ((s : ℂ) + t • Complex.I)) ((u n).complexMap (s : ℂ)) :=
    (not_eventually.1 hbad).mono fun _ hn ↦ not_not.mp hn
  obtain ⟨ν, hν, hfail⟩ := extraction_of_frequently_atTop hfreq
  choose s hs t ht hwide using hfail
  let v (n : ℕ) := (u (ν n)).longitudinalShift (s n)
  have hMass' := nativeNeck_mass_of_recentered u hMass hν.tendsto_atTop s (fun n ↦ hW _ _ (hs n))
  have hE (n : ℕ) : (v n).energy ≤ A := ((u (ν n)).longitudinalShift_energy (s n)).trans_le (hA _)
  have hvK (n : ℕ) : range (v n).map ⊆ K := Strip.range_longitudinalShift_subset (huK _) _
  obtain ⟨σ, q, _, hq, -⟩ := exists_nativeStrip_smallWindow_collapse_confined he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hK v hH hvK hE (by norm_num : (0 : ℝ) < 2) hMass'
  let c (t : ℝ) : ℂ := t • Complex.I
  let C := c '' Icc (0 : ℝ) 1
  have hC : IsCompact C := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hCV : C ⊆ complexStrip ∩ ball (0 : ℂ) 2 := by
    rintro _ ⟨r, hr, rfl⟩
    have him : (c r).im = r := by simp [c]
    have hnorm : ‖c r‖ = r := by simp [c, Real.norm_eq_abs, abs_of_nonneg hr.1]
    refine ⟨?_, ?_⟩
    · change (c r).im ∈ Icc (0 : ℝ) 1
      rwa [him]
    · rw [mem_ball_zero_iff, hnorm]
      exact hr.2.trans_lt (by norm_num : (1 : ℝ) < 2)
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 (hq.mono hCV)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (half_pos hε)).exists
  have hA' := hn (c (t (σ n))) (mem_image_of_mem _ (ht (σ n)))
  have hB' := hn (c 0) (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
  have hLt : dist ((v (σ n)).complexMap (c (t (σ n)))) ((v (σ n)).complexMap (c 0)) < ε := by
    rw [dist_comm] at hA'
    have h := dist_triangle ((v (σ n)).complexMap (c (t (σ n)))) q ((v (σ n)).complexMap (c 0))
    linarith
  rw [show (v (σ n)).complexMap _ = (u (ν (σ n))).complexMap
    (c (t (σ n)) + (s (σ n) : ℂ)) from (u (ν (σ n))).longitudinalShift_complexMap _ _,
    show (v (σ n)).complexMap (c 0) = (u (ν (σ n))).complexMap
    (c 0 + (s (σ n) : ℂ)) from (u (ν (σ n))).longitudinalShift_complexMap _ _,
    add_comm (c (t (σ n))) (s (σ n) : ℂ)] at hLt
  have hW' := hwide (σ n)
  exact (not_lt_of_ge hW') (by simpa [c] using hLt)

/-- **Confined moving-neck gradient bound.** Copy of `nativeStrip_movingNeck_gradientBound` for strips with values
in a compact set `K` of a target which need not be compact: the full original embedded within gradient is bounded
uniformly over all slices of the growing core, including both closed edges. -/
theorem nativeStrip_movingNeck_gradientBound_confined
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip P input output) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {Wn : ℕ → Set ℂ} {core : ℕ → Set ℝ}
    (hW : ∀ n s, s ∈ core n → affineFootprint (s : ℂ) 1
      (complexStrip ∩ closedBall 0 2) ⊆ Wn n)
    (hMass : Tendsto (fun n ↦ ∫ z in Wn n, (u n).complexDensity z) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ complexStrip, z.re ∈ core n →
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ B := by
  classical
  by_contra! hbad
  have hfail (k : ℕ) : ∃ n ≥ k, ∃ z ∈ complexStrip, z.re ∈ core n ∧
      (k : ℝ) < ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ := by
    obtain ⟨n, hn, hn'⟩ := frequently_atTop.1 (not_eventually.1 (hbad (k : ℝ))) k
    exact ⟨n, hn, not_not.mp hn'⟩
  choose ν hν z hz hzcore hblow using hfail
  have hν' : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  let s (k : ℕ) := (z k).re
  let x (k : ℕ) := z k - (s k : ℂ)
  let v (k : ℕ) := (u (ν k)).longitudinalShift (s k)
  have hm := nativeNeck_mass_of_recentered u hMass hν' s (fun n ↦ hW _ _ (hzcore n))
  have hE (n : ℕ) : (v n).energy ≤ A := ((u (ν n)).longitudinalShift_energy (s n)).trans_le (hA _)
  have hvK (n : ℕ) : range (v n).map ⊆ K := Strip.range_longitudinalShift_subset (huK _) _
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq_confined hω he he' hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hK
  obtain ⟨σ, Z, w, hσ, _, _, hZmass, _, _, _, _, hgrad, -⟩ := hsub v hE hvK
  have hm' := hm.comp hσ.tendsto_atTop
  let K' := complexStrip ∩ closedBall (0 : ℂ) 1
  have hK' : IsCompact K' := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hKS : K' ⊆ complexStrip \ (Z : Set ℂ) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro hpZ
    have hp' : p ∈ ball (0 : ℂ) 2 :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num : (1 : ℝ) < 2))
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball p hp'
    have hmaps : ball p r ∩ complexStrip ⊆ complexStrip ∩ closedBall 0 2 :=
      fun _ h ↦ ⟨h.2, ball_subset_closedBall (hsub h.1)⟩
    obtain ⟨n, hn, hn'⟩ := ((hZmass p hpZ r hr).and (hm'.eventually (gt_mem_nhds hδ))).exists
    have hlt := setIntegral_mono_set (v (σ n)).integrable_complexDensity.integrableOn
      (Eventually.of_forall (v (σ n)).complexDensity_nonneg) (Eventually.of_forall hmaps)
    exact (not_lt_of_ge (hn.trans hlt)) hn'
  obtain ⟨B, hB⟩ := hgrad K' hK' hKS
  have hx (k : ℕ) : x k ∈ K' := by
    have heq : x k = (z k).im • Complex.I := by
      change z k - ((z k).re : ℂ) = _
      rw [sub_eq_iff_eq_add, add_comm]
      simpa only [Complex.real_smul] using (Complex.re_add_im (z k)).symm
    have hz' : (z k).im ∈ Icc (0 : ℝ) 1 := hz k
    rw [heq]
    refine ⟨?_, ?_⟩
    · simpa [complexStrip] using hz'
    · simpa [Real.norm_eq_abs, abs_of_nonneg hz'.1] using hz'.2
  have hCast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := ((hCast.comp hσ.tendsto_atTop).eventually (eventually_gt_atTop B)).exists
  have hBn := hB n (x (σ n)) (hx (σ n))
  rw [(u (ν (σ n))).longitudinalShift_fderivWithin (he'.contMDiff.of_le (by simp))
    (s (σ n)) (hx (σ n)).1, show x (σ n) + (s (σ n) : ℂ) = z (σ n) from sub_add_cancel _ _] at hBn
  exact (not_lt_of_ge (hBn.trans hn.le)) (hblow (σ n))

/-- **Confined locally small neck controls.** Copy of `nativeStrip_locallySmallNeck_controls` for strips with
values in a compact set `K` of a target which need not be compact: when the local masses of a moving neck tend
uniformly to zero, its slices shrink uniformly and its within gradient is uniformly bounded. -/
theorem nativeStrip_locallySmallNeck_controls_confined
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip P input output) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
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
    have hvK (n : ℕ) : range (v n).map ⊆ K := Strip.range_longitudinalShift_subset (huK _) _
    have hm := shifted_mass_tendsto_zero u hMass hν.tendsto_atTop hs
    have hsmall := nativeStrip_movingNeck_sliceWidth_confined he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hK
      v hH hvK hE hW hm ε hε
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
    have hvK (n : ℕ) : range (v n).map ⊆ K := Strip.range_longitudinalShift_subset (huK _) _
    have hm := shifted_mass_tendsto_zero u hMass hν' hzc
    obtain ⟨B, hB⟩ := nativeStrip_movingNeck_gradientBound_confined he he' hω hj₀ hj₁ hL₀ hL₁
      hC₀ hC₁ hK v hH hvK hE hW hm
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

end JainFirst.Unconditional.CrossBlock.Confined
