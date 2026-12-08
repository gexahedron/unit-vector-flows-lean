module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootRayCompletion

/-! A genuinely clean signed lens over an occupied wide radial band
has the same limit at its near and far positive ends. Missing
individual samples are completed only on the finite old intrusion
set; they do not change either radial end. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

theorem exists_complete_compact_signed_band_positive_ray
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    (F : Finset ℂ) (w : ℕ → ℝ → M) {x : M}
    (hKmap : ∀ n t, w n t ∈ K)
    (hLim : ∀ t : ℝ, 0 < t → (t : ℂ) ∉ F → Tendsto (fun n ↦ w n t) atTop (𝓝 x)) :
    ∃ (τ : ℕ → ℕ) (ray : ℝ → M), StrictMono τ ∧
      Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 x) ∧ Tendsto ray atTop (𝓝 x) ∧
      ∀ t > 0, Tendsto (fun n ↦ w (τ n) t) atTop (𝓝 (ray t)) := by
  classical
  let R := F.image Complex.re
  let g (n : ℕ) (t : R) := w n t.val
  have hC : IsCompact (Set.pi univ (fun _ : R ↦ K)) := isCompact_univ_pi (fun _ ↦ hK)
  have hg (n : ℕ) : g n ∈ Set.pi univ (fun _ : R ↦ K) := fun t _ ↦ hKmap n t.val
  obtain ⟨q,_,τ,hτ,hlim⟩ := hC.tendsto_subseq hg
  let ray (t : ℝ) := if ht : t ∈ R then q ⟨t,ht⟩ else x
  have hFar : ray =ᶠ[atTop] fun _ ↦ x := by
    obtain ⟨B,hB⟩ := R.bddAbove
    filter_upwards [eventually_gt_atTop B] with t ht
    have H : t ∉ R := fun h ↦ not_lt_of_ge (hB h) ht
    simp only [ray,dite_eq_right H]
  have hNear : ray =ᶠ[𝓝[>] (0:ℝ)] fun _ ↦ x := by
    have hCl : IsClosed ((R.erase 0 : Finset ℝ) : Set ℝ) := (R.erase 0).finite_toSet.isClosed
    have h₀ : (0:ℝ) ∈ (((R.erase 0 : Finset ℝ) : Set ℝ))ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hCl.isOpen_compl.mem_nhds h₀),
      self_mem_nhdsWithin] with t hn ht
    have hP : (0:ℝ) < t := ht
    have H : t ∉ R := fun h ↦ hn (Finset.mem_erase.2 ⟨hP.ne',h⟩)
    simp only [ray,dite_eq_right H]
  refine ⟨τ,ray,hτ,tendsto_const_nhds.congr' hNear.symm,tendsto_const_nhds.congr' hFar.symm,?_⟩
  intro t ht
  by_cases h : t ∈ R
  · simpa only [ray,dite_eq_left h,g,Function.comp_def] using
      ((continuous_apply (⟨t,h⟩ : R)).tendsto q).comp hlim
  · have hnot : (t : ℂ) ∉ F := fun he ↦ h (Finset.mem_image.2 ⟨(t:ℂ),he,Complex.ofReal_re t⟩)
    simpa only [ray,dite_eq_right h,Function.comp_def] using (hLim t ht hnot).comp hτ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_complete_compact_signed_band_positive_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_complete_compact_signed_band_positive_ray
