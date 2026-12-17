module

public import JainFirst.Unconditional.EquationPassage.Gradient
public import JainFirst.CompactnessG3dSubsequence
import all JainFirst.CompactnessG3dSubsequence
import all JainFirst.StripCompactnessRescaling

/-!
# Arzelà–Ascoli on a window without concentration

Uniform first-derivative bounds of the ambient maps on the compact subsets of `complexStrip \ Z` make
the sequence equicontinuous there; its values lie in the compact image of the target. One
subsequence converges locally uniformly on the whole window (`exists_relative_subsequence`,
`CompactnessG3dSubsequence.lean`). The limit is read back in the target through the isometric
embedding, which keeps the convergence.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem convex_complexStrip' : Convex ℝ complexStrip := by
  have hS : complexStrip = {c : ℂ | 0 ≤ c.im} ∩ {c : ℂ | c.im ≤ 1} := by
    ext z
    simp [complexStrip]
  rw [hS]
  exact (convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ))

variable {Em Hm M W : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

/-- **Extraction.** Compact first-derivative bounds off a finite set give a subsequence and a target
map, continuous on the window, to which the complex strip maps converge locally uniformly there. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {e : M → W} (he : Isometry e)
    (hsm : ContMDiff I 𝓘(ℝ, W) ∞ e) (w : ℕ → Strip A x y) (Z : Finset ℂ)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContinuousOn v (complexStrip \ (Z : Set ℂ)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ (w (σ n)).complexMap) v atTop
        (complexStrip \ (Z : Set ℂ)) := by
  classical
  let S := complexStrip \ (Z : Set ℂ)
  have hf (n : ℕ) : DifferentiableOn ℝ (e ∘ (w n).complexMap) complexStrip :=
    (contMDiffOn_iff_contDiffOn.1 (hsm.comp_contMDiffOn (w n).complexMap_smooth)).differentiableOn
      (by simp)
  have hequi := JainFirst.equicontinuousOn_of_within_derivatives isClosed_complexStrip
    convex_complexStrip' hf hgrad
  have hK : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨σ, g, hσ, hg, hlim⟩ := JainFirst.exists_relative_subsequence isClosed_complexStrip Z hequi
    (fun _ _ ↦ ⟨range e, hK, fun n ↦ mem_range_self _⟩)
  have himage : ∀ z ∈ S, ∃ m : M, e m = g z := by
    intro z hz
    have hmem : g z ∈ range e := hK.isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ mem_range_self _)
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, hm⟩
  let v (z : ℂ) : M := if hz : z ∈ S then (himage z hz).choose else (w 0).complexMap z
  have heq (z : ℂ) (hz : z ∈ S) : e (v z) = g z := by
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (himage z hz).choose_spec
  have hv : ContinuousOn v S := he.isEmbedding.isInducing.continuousOn_iff.2
    (hg.congr fun z hz ↦ heq z hz)
  refine ⟨σ, v, hσ, hv, ?_⟩
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  obtain ⟨T, hT, hn⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim ε hε z hz
  refine ⟨T ∩ S, inter_mem hT self_mem_nhdsWithin, hn.mono fun n hn y hy ↦ ?_⟩
  rw [← he.dist_eq, heq y hy.2]
  exact hn y hy.1

omit [CompactSpace M] in
/-- Every boundary point of the window is sent by a locally uniform limit to the closed brane. -/
theorem limit_mem_lower {w : ℕ → Strip A x y} {Z : Finset ℂ} {v : ℂ → M} (hL₀ : IsClosed L₀)
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ))) :
    ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ L₀ := by
  intro z hz hz₀
  apply hL₀.mem_of_tendsto (hlim.tendsto_at hz)
  apply Eventually.of_forall
  intro n
  have h : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz₀]
  rw [h]
  exact (w n).complexMap_lower z.re

omit [CompactSpace M] in
theorem limit_mem_upper {w : ℕ → Strip A x y} {Z : Finset ℂ} {v : ℂ → M} (hL₁ : IsClosed L₁)
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ))) :
    ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ L₁ := by
  intro z hz hz₁
  apply hL₁.mem_of_tendsto (hlim.tendsto_at hz)
  apply Eventually.of_forall
  intro n
  have h : z = (z.re : ℂ) + Complex.I := by apply Complex.ext <;> simp [hz₁]
  rw [h]
  exact (w n).complexMap_upper z.re

end JainFirst.Unconditional.EquationPassage
