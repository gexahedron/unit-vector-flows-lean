module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindowsHierarchy

/-! Pairwise affine alternatives on one honest subsequence. A finite
nonzero relative scale is kept visible: it means two charts can be
the same-scale presentation of one component and cannot be declared
separate without additional evidence. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- Raw geometry before deciding whether a comparable-scale presentation
is a new component, and before proving finite attachment membership. -/
inductive RawNativeAffinePair (a b : ℕ → ℂ) (r s : ℕ → ℝ) : Prop
  | distant (h : Tendsto (fun n ↦ dist (a n) (b n) / max |r n| |s n|) atTop atTop)
  | right (q : ℂ) (ratio : ℝ)
      (hpoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 q))
      (hscale : Tendsto (fun n ↦ s n/r n) atTop (𝓝 ratio))
  | left (q : ℂ) (ratio : ℝ)
      (hpoint : Tendsto (fun n ↦ (a n-b n)/(s n : ℂ)) atTop (𝓝 q))
      (hscale : Tendsto (fun n ↦ r n/s n) atTop (𝓝 ratio))

private theorem finite_larger_affine_coordinates_subsequence
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} {L : ℝ}
    (hr : ∀ n, r n ≠ 0) (hdom : ∀ n, |s n| ≤ |r n|)
    (hD : Tendsto (fun n ↦ dist (a n) (b n) / max |r n| |s n|) atTop (𝓝 L)) :
    ∃ (κ : ℕ → ℕ) (q : ℂ) (ratio : ℝ), StrictMono κ ∧
      Tendsto (fun n ↦ (b (κ n)-a (κ n))/(r (κ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ s (κ n)/r (κ n)) atTop (𝓝 ratio) := by
  let v (n : ℕ) : ℂ × ℝ := ((b n-a n)/(r n : ℂ),s n/r n)
  have hV : ∀ᶠ n in atTop, v n ∈ closedBall (0 : ℂ) (L+1) ×ˢ Icc (-1 : ℝ) 1 := by
    filter_upwards [hD.eventually (gt_mem_nhds (lt_add_one L))] with n hn
    have hnorm : ‖(v n).1‖ = dist (a n) (b n) / max |r n| |s n| := by
      dsimp [v]
      rw [norm_div,norm_real,Real.norm_eq_abs,max_eq_left (hdom n),← dist_eq_norm,dist_comm]
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hnorm]; exact hn.le),abs_le.1 ?_⟩
    dsimp [v]
    rw [abs_div,div_le_iff₀ (abs_pos.2 (hr n)),one_mul]
    exact hdom n
  obtain ⟨q,_,κ,hκ,hq⟩ :=
    ((isCompact_closedBall (0 : ℂ) (L+1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).tendsto_subseq'
      hV.frequently
  exact ⟨κ,q.1,q.2,hκ,(continuous_fst.tendsto q).comp hq,(continuous_snd.tendsto q).comp hq⟩

/-- After a strict refinement, native chart pairs are distant, or
have finite original affine positions and signed relative scales in one
of the two physical chart directions. This never discards a possible
same-scale repeat. -/
theorem exists_raw_native_affine_pair_subsequence
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) (hs : ∀ n, s n ≠ 0) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ RawNativeAffinePair (a ∘ τ) (b ∘ τ) (r ∘ τ) (s ∘ τ) := by
  obtain ⟨σ,hσ,hD | hD⟩ := exists_subseq_finite_or_infinite
    (a := fun n ↦ dist (a n) (b n) / max |r n| |s n|)
    (fun _ ↦ div_nonneg dist_nonneg ((abs_nonneg _).trans (le_max_left _ _)))
  · obtain ⟨L,_,hL⟩ := hD
    by_cases hf : ∃ᶠ n in atTop, |s (σ n)| ≤ |r (σ n)|
    · obtain ⟨κ,hκ,hdom⟩ := extraction_of_frequently_atTop hf
      obtain ⟨υ,q,ratio,hυ,hq,hRatio⟩ := finite_larger_affine_coordinates_subsequence
        (a := a ∘ σ ∘ κ) (b := b ∘ σ ∘ κ) (r := r ∘ σ ∘ κ) (s := s ∘ σ ∘ κ)
        (fun n ↦ hr (σ (κ n))) hdom (hL.comp hκ.tendsto_atTop)
      exact ⟨σ ∘ κ ∘ υ,hσ.comp (hκ.comp hυ),.right q ratio hq hRatio⟩
    · have hf' : ∀ᶠ n in atTop, |r (σ n)| ≤ |s (σ n)| :=
        (not_frequently.1 hf).mono fun _ h ↦ (lt_of_not_ge h).le
      obtain ⟨κ,hκ,hdom⟩ := extraction_of_eventually_atTop hf'
      have hL' : Tendsto (fun n ↦ dist (b (σ (κ n))) (a (σ (κ n))) /
          max |s (σ (κ n))| |r (σ (κ n))|) atTop (𝓝 L) := by
        refine (hL.comp hκ.tendsto_atTop).congr fun n ↦ ?_
        simp only [Function.comp_apply]
        rw [dist_comm,max_comm]
      obtain ⟨υ,q,ratio,hυ,hq,hRatio⟩ := finite_larger_affine_coordinates_subsequence
        (a := b ∘ σ ∘ κ) (b := a ∘ σ ∘ κ) (r := s ∘ σ ∘ κ) (s := r ∘ σ ∘ κ)
        (fun n ↦ hs (σ (κ n))) hdom hL'
      exact ⟨σ ∘ κ ∘ υ,hσ.comp (hκ.comp hυ),.left q ratio hq hRatio⟩
  · exact ⟨σ,hσ,.distant hD⟩

/-- Previously verified native pair relations are hereditary under
further strict refinements. The identical declared attaching point is
retained, including its membership in the appropriate original set. -/
theorem BubbleChartPair.refine
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (h : BubbleChartPair c r Z i j) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    BubbleChartPair (fun k ↦ c k ∘ τ) (fun k ↦ r k ∘ τ) Z i j := by
  rcases h with hd | ⟨q,hq,hp,hs⟩ | ⟨q,hq,hp,hs⟩
  · exact .distant (hd.comp hτ.tendsto_atTop)
  · exact .childRight q hq (hp.comp hτ.tendsto_atTop) (hs.comp hτ.tendsto_atTop)
  · exact .childLeft q hq (hp.comp hτ.tendsto_atTop) (hs.comp hτ.tendsto_atTop)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_raw_native_affine_pair_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_raw_native_affine_pair_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.refine
