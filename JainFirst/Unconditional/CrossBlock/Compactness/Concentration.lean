module

public import JainFirst.StripNativeConcentration
public import JainFirst.CompactnessG3dSubsequence
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps
public import JainFirst.Unconditional.CrossBlock.Compactness.LocalSphere
public import JainFirst.Unconditional.CrossBlock.Compactness.LocalDisc
import all JainFirst.StripNativeConcentration
import Mathlib.Analysis.Complex.Convex

/-!
# Confined native concentration

Package P5b (first file) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `exists_native_concentration_cost` (`JainFirst/StripNativeConcentration.lean:125`),
* `exists_homogeneousStrip_concentration_subseq` (`JainFirst/HomogeneousStripConcentration.lean:41`)

for zero-Hamiltonian strips with values in a compact set `K` of a target which need not be compact, with closed
labels whose carriers need not be compact.

Changes against the base proofs (PLAN §2.2, §2.4):

* the concentration cost uses the area gaps for spheres and discs with values in `K` (package P1) and the confined
  local sphere and disc (package P4), whose outputs take values in `K`; the cost `δ` depends on `K`;
* the Arzelà–Ascoli extraction uses the compact set `e '' K` instead of `range e`, so the limit takes values in `K`
  off the concentration set;
* the labels are closed by hypothesis instead of as images of compact carriers.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem convex_complexStrip_conc : Convex ℝ complexStrip :=
  (convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ))

private theorem uniqueDiffOn_complexStrip_conc : UniqueDiffOn ℝ complexStrip := by
  apply uniqueDiffOn_convex convex_complexStrip_conc
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hz : Complex.I / 2 ∈ U := by norm_num [U]
  exact ⟨Complex.I / 2, interior_mono hUS (by rwa [hU.interior_eq])⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {P : Floer.StripData form} {L₀ L₁ : Set M}

/-- **Confined concentration cost.** Copy of `exists_native_concentration_cost` for strips with values in a compact
set `K` of a target which need not be compact, with closed labels: a common positive cost in every original ball
follows from native derivative blow-up, including when the blow-up points approach either boundary. The cost depends
on `K`. -/
theorem exists_native_concentration_cost_confined
    (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∀ {input output : Floer.HamiltonianChord P L₀ L₁}
      (u : ℕ → Floer.Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∀ {z : ℕ → ℂ} {z₀ : ℂ}, (∀ n, z n ∈ complexStrip) → z₀ ∈ complexStrip →
      Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖)
        atTop atTop →
      ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ w in ball z₀ r ∩ complexStrip, (u n).complexDensity w := by
  subst hL₀ hL₁
  obtain ⟨s, hs, hSphere⟩ := exists_pos_frozen_sphere_energy_gap_confined P he he'.contMDiff hK
  obtain ⟨d₀, hd₀, hDisc₀⟩ := exists_pos_disc_area_gap_confined
    (native_frozen_tame (D := P) 0) hj₀ hC₀ he he'.contMDiff hK
  obtain ⟨d₁, hd₁, hDisc₁⟩ := exists_pos_disc_area_gap_confined
    (native_frozen_tame (D := P) 1) hj₁ hC₁ he he'.contMDiff hK
  let δ := min s (min d₀ d₁) / 2
  have hpos : 0 < min s (min d₀ d₁) := lt_min hs (lt_min hd₀ hd₁)
  have hlt : δ < min s (min d₀ d₁) := half_lt_self hpos
  have hδs : δ < s := hlt.trans_le (min_le_left _ _)
  have hδ₀ : δ < d₀ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁ : δ < d₁ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, half_pos hpos, ?_⟩
  intro input output u A hA huK z z₀ hz hz₀ hlim hblow r hr
  by_contra hcost
  have hfreq : ∃ᶠ n in atTop, (∫ w in ball z₀ r, (u n).complexDensity w) < δ := by
    simpa only [native_mass_inter_strip _ measurableSet_ball, not_le] using
      (not_eventually.1 hcost)
  obtain ⟨σ, hσ, hσsmall⟩ := extraction_of_frequently_atTop hfreq
  let v (n : ℕ) := u (σ n)
  have hvK (n : ℕ) : range (v n).map ⊆ K := huK (σ n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (v n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (v n).complexMap_smooth)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ := exists_normalized_strip_scales
    (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip_conc (by simp)).norm)
    (fun _ _ _ ↦ norm_nonneg _) (fun n ↦ hz (σ n)) hz₀
    (hlim.comp hσ.tendsto_atTop) (hblow.comp hσ.tendsto_atTop)
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · obtain ⟨b, hbn, harea, hbK, -⟩ :=
      exists_sphere_of_native_infinite_boundary_distances_local_mass_confined
        hω he he' hK (fun n ↦ v (τ n)) hH (fun n ↦ hvK (τ n)) (hc.comp hτ.tendsto_atTop)
        hp.1 hp.2 (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
        (hτ.tendsto_atTop.eventually hscale) measurableSet_ball (ball_mem_nhds _ hr)
        (Eventually.of_forall fun n ↦ (hσsmall (τ n)).le)
    exact hδs.not_ge ((hSphere z₀.im hz₀ b hbK hbn).trans harea)
  · obtain ⟨b, hb, hl, -⟩ := hl
    have hi := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hl
    obtain ⟨d, hdn, -, hdK, ρ, hρ, hradius, hmass, -⟩ :=
      exists_disc_of_native_finite_boundary_distance_confined
        (J₀ := P.complexStructure.freezeSmooth 0) hω he he' hj₀ hC₀ false rfl rfl hK
        (fun n ↦ v (τ n)) hH (fun n ↦ hvK (τ n)) (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hl
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ v (τ (ρ n))) false
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (Eventually.of_forall fun n ↦ (hσsmall (τ (ρ n))).le) hmass
    exact hδ₀.not_ge
      ((Confined.HolomorphicDisc.le_area_of_gap_confined hDisc₀ d hdK hdn).trans harea)
  · obtain ⟨b, hb, ht, -⟩ := ht
    have hi := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) ht
    obtain ⟨d, hdn, -, hdK, ρ, hρ, hradius, hmass, -⟩ :=
      exists_disc_of_native_finite_boundary_distance_confined
        (J₀ := P.complexStructure.freezeSmooth 1) hω he he' hj₁ hC₁ true rfl rfl hK
        (fun n ↦ v (τ n)) hH (fun n ↦ hvK (τ n)) (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb ht
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ v (τ (ρ n))) true
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (Eventually.of_forall fun n ↦ (hσsmall (τ (ρ n))).le) hmass
    exact hδ₁.not_ge
      ((Confined.HolomorphicDisc.le_area_of_gap_confined hDisc₁ d hdK hdn).trans harea)

/-- **Confined concentration subsequence.** Copy of `exists_homogeneousStrip_concentration_subseq` for strips with
values in a compact set `K` of a target which need not be compact, with closed labels: bounded-energy native strips
with zero Hamiltonian have a labelled limit off a single finite set, every point of which consumes a common positive
amount of the original native density; the limit takes values in `K` off that set. -/
theorem exists_homogeneousStrip_concentration_subseq_confined
    (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∀ {input output : Floer.HamiltonianChord P L₀ L₁}
      (u : ℕ → Floer.Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ L₀) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ L₁) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K',
            ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C) ∧
        ∀ z ∈ complexStrip \ ↑Z, v z ∈ K := by
  classical
  obtain ⟨δ, hδ, hcost⟩ := exists_native_concentration_cost_confined hω he.isEmbedding he' hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hK
  refine ⟨δ, hδ, ?_⟩
  intro input output u A hA huK
  have hf (n : ℕ) : ContDiffOn ℝ 1 (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth).of_le (by simp))
  have hA' (n : ℕ) : (∫ z in complexStrip, (u n).complexDensity z) ≤ A :=
    (setIntegral_le_integral (u n).integrable_complexDensity
      (Eventually.of_forall (u n).complexDensity_nonneg)).trans
        ((u n).integral_complexDensity.trans_le (hA n))
  obtain ⟨σ, Z, w, hσ, hZS, hcard, hmass, hw, himage, hlim, hgrad⟩ :=
    exists_locallyUniformlyOn_subseq_off_finset_of_concentration
      isClosed_complexStrip convex_complexStrip_conc uniqueDiffOn_complexStrip_conc
      (hK.image he.continuous) hf
      (fun n z _ ↦ mem_image_of_mem e (Strip.complexMap_mem_of_range_subset (huK n) z)) hδ
      (fun n z _ ↦ (u n).complexDensity_nonneg z)
      (fun n ↦ (u n).integrable_complexDensity.integrableOn) hA'
      (fun φ _ z x hz hx hlim hblow r hr ↦ hcost (fun n ↦ u (φ n)) (fun n ↦ hA (φ n))
        (fun n ↦ huK (φ n)) hz hx hlim hblow r hr)
  let S := complexStrip \ (Z : Set ℂ)
  let v (z : ℂ) : M := if hz : z ∈ S then (himage hz).choose else (u 0).complexMap z
  have heq (z : ℂ) (hz : z ∈ S) : e (v z) = w z := by
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (himage hz).choose_spec.2
  have hvK (z : ℂ) (hz : z ∈ S) : v z ∈ K := by
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (himage hz).choose_spec.1
  have hv : ContinuousOn v S := he.isEmbedding.isInducing.continuousOn_iff.2
    (hw.congr fun z hz ↦ heq z hz)
  have hvlim : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop S := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    intro ε hε z hz
    obtain ⟨T, hT, hn⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim ε hε z hz
    refine ⟨T ∩ S, inter_mem hT self_mem_nhdsWithin, hn.mono fun n hn y hy ↦ ?_⟩
    rw [← he.dist_eq, heq y hy.2]
    exact hn y hy.1
  refine ⟨σ, Z, v, hσ, hZS, hcard, hmass, hv, hvlim, ?_, ?_, hgrad, hvK⟩
  · intro z hz hz₀
    apply hC₀.mem_of_tendsto (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz₀]
    rw [h]
    exact (u (σ n)).complexMap_lower z.re
  · intro z hz hz₁
    apply hC₁.mem_of_tendsto (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) + Complex.I := by apply Complex.ext <;> simp [hz₁]
    rw [h]
    exact (u (σ n)).complexMap_upper z.re

end JainFirst.Unconditional.CrossBlock.Confined
