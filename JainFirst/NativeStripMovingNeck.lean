module

public import JainFirst.NativeStripShiftDerivative
public import JainFirst.NativeStripSmallWindowCollapse
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Whole-neck slice and gradient control from original vanishing area

Every centered fixed-width window lies in the expanded accounting neck.
A sequence of violating centers would give actual translated strips with
vanishing mass on one fixed window. Closed-strip compactness rules out
both persistent slice width and arbitrarily large within gradients.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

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

private theorem nativeNeck_centralCompact :
    IsCompact (complexStrip ∩ closedBall (0 : ℂ) 2) :=
  (isCompact_closedBall _ _).inter_left isClosed_complexStrip

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem nativeNeck_mass_of_recentered
    (u : ℕ → Strip D input output) {W : ℕ → Set ℂ}
    (hMass : Tendsto (fun n ↦ ∫ z in W n, (u n).complexDensity z) atTop (𝓝 0))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) (s : ℕ → ℝ)
    (hW : ∀ n, affineFootprint (s n : ℂ) 1 (complexStrip ∩ closedBall 0 2) ⊆ W (ν n)) :
    Tendsto (fun n ↦ ∫ z in (complexStrip ∩ closedBall 0 2),
      ((u (ν n)).longitudinalShift (s n)).complexDensity z) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hMass.comp hν) (fun n ↦ integral_nonneg ((u (ν n)).longitudinalShift
      (s n)).complexDensity_nonneg) fun n ↦ ?_
  rw [(u (ν n)).longitudinalShift_mass (s n) nativeNeck_centralCompact.measurableSet]
  exact setIntegral_mono_set (u (ν n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (ν n)).complexDensity_nonneg) (Eventually.of_forall (hW n))

/-- The actual original strip maps have uniformly small slice diameter
everywhere in the moving neck core. The core may grow or drift, and the
expanded mass is taken on the actual original geometric source. -/
theorem nativeStrip_movingNeck_sliceWidth
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {W : ℕ → Set ℂ} {core : ℕ → Set ℝ}
    (hW : ∀ n s, s ∈ core n → affineFootprint (s : ℂ) 1
      (complexStrip ∩ closedBall 0 2) ⊆ W n)
    (hMass : Tendsto (fun n ↦ ∫ z in W n, (u n).complexDensity z) atTop (𝓝 0)) :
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
  obtain ⟨σ, q, _, hq⟩ := exists_nativeStrip_smallWindow_collapse he he' hω hj₀ hj₁
    hL₀ hL₁ v hH hE (by norm_num : (0 : ℝ) < 2) hMass'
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

/-- The full original embedded within gradient is bounded uniformly over
all slices of the same growing core, including both actual closed edges. -/
theorem nativeStrip_movingNeck_gradientBound
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {W : ℕ → Set ℂ} {core : ℕ → Set ℝ}
    (hW : ∀ n s, s ∈ core n → affineFootprint (s : ℂ) 1
      (complexStrip ∩ closedBall 0 2) ⊆ W n)
    (hMass : Tendsto (fun n ↦ ∫ z in W n, (u n).complexDensity z) atTop (𝓝 0)) :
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
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq hω he he' hj₀ hj₁ hL₀ hL₁ hH
  obtain ⟨σ, Z, w, hσ, _, _, hZmass, _, _, _, _, hgrad⟩ := hsub v hE
  have hm' := hm.comp hσ.tendsto_atTop
  let K := complexStrip ∩ closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hKS : K ⊆ complexStrip \ (Z : Set ℂ) := by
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
  obtain ⟨B, hB⟩ := hgrad K hK hKS
  have hx (k : ℕ) : x k ∈ K := by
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

end JainFirst.Floer
