module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatCharge
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! At a genuinely adjacent intermediate scale, every represented old
chart is accounted for: it recedes, is a larger ancestor whose exact
attaching point is trimmed, or shrinks to an actual finite intrusive
point in the lens. No disjointness is asserted for arbitrary annular
mass crossing the finite set of intrusive prior charts. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

/-- Relations of an old signed chart to the intermediate positive lens,
centered at the old inner chart. Only an actual finite intrusion gives
a point to remove from lens tests. -/
inductive IntermediateLensOldChart (b a : ℕ → ℂ) (d r : ℕ → ℝ) (Z : Finset ℂ) :
    Option ℂ → Prop
  | intrusive (p : ℂ)
      (hPoint : Tendsto (fun n ↦ (a n-b n)/(d n : ℂ)) atTop (𝓝 p))
      (hScale : Tendsto (fun n ↦ r n/d n) atTop (𝓝 0)) :
      IntermediateLensOldChart b a d r Z (some p)
  | distant (hFar : Tendsto (fun n ↦ dist (b n) (a n) / max |d n| |r n|) atTop atTop) :
      IntermediateLensOldChart b a d r Z none
  | ancestor (p : ℂ) (hp : p ∈ Z)
      (hPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
      (hScale : Tendsto (fun n ↦ d n/r n) atTop (𝓝 0)) :
      IntermediateLensOldChart b a d r Z none

theorem IntermediateLensOldChart.refine
    {b a : ℕ → ℂ} {d r : ℕ → ℝ} {Z : Finset ℂ} {p : Option ℂ}
    (h : IntermediateLensOldChart b a d r Z p) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    IntermediateLensOldChart (b ∘ τ) (a ∘ τ) (d ∘ τ) (r ∘ τ) Z p := by
  rcases h with ⟨q,hP,hS⟩ | hFar | ⟨q,hq,hP,hS⟩
  · exact .intrusive q (hP.comp hτ.tendsto_atTop) (hS.comp hτ.tendsto_atTop)
  · exact .distant (hFar.comp hτ.tendsto_atTop)
  · exact .ancestor q hq (hP.comp hτ.tendsto_atTop) (hS.comp hτ.tendsto_atTop)

private theorem signed_div_pos_limit_zero
    {x d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (h : Tendsto (fun n ↦ |x n|/d n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n/d n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact h.congr fun n ↦ by rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n)]

/-- An old chart distant from the old inner in their own scales either
remains distant from the intermediate lens, or has a finite lens
coordinate and shrinks there. A comparable old chart cannot enter here:
its own width is already smaller than its distance to the inner. -/
theorem distant_inner_chart_intermediate_lens_subsequence
    {a b : ℕ → ℂ} {r w d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (Z : Finset ℂ)
    (hFar : Tendsto (fun n ↦ dist (b n) (a n) / max |w n| |r n|) atTop atTop) :
    ∃ (τ : ℕ → ℕ) (p : Option ℂ), StrictMono τ ∧
      IntermediateLensOldChart (b ∘ τ) (a ∘ τ) (d ∘ τ) (r ∘ τ) Z p := by
  let D (n : ℕ) := dist (b n) (a n)
  have hDpos : ∀ᶠ n in atTop, 0 < D n := by
    filter_upwards [hFar.eventually_ge_atTop 1] with n hn
    by_contra! h
    have he : D n = 0 := le_antisymm h dist_nonneg
    change 1 ≤ D n / _ at hn
    rw [he,zero_div] at hn
    linarith
  have hMax : Tendsto (fun n ↦ max |w n| |r n| / D n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hFar).congr fun n ↦ inv_div _ _
  have hSmall : Tendsto (fun n ↦ |r n| / D n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      (fun n ↦ div_le_div_of_nonneg_right (le_max_right _ _) dist_nonneg) hMax
  obtain ⟨κ,hκ,hD | hD⟩ := exists_subseq_finite_or_infinite
    (a := fun n ↦ D n/d n) (fun n ↦ div_nonneg dist_nonneg (hd n).le)
  · obtain ⟨L,_,hL⟩ := hD
    let v (n : ℕ) := (a (κ n)-b (κ n))/(d (κ n) : ℂ)
    have hBall : ∀ᶠ n in atTop, v n ∈ closedBall 0 (L+1) := by
      filter_upwards [hL.eventually (gt_mem_nhds (lt_add_one L))] with n hn
      apply mem_closedBall_zero_iff.2
      dsimp [v,D] at hn ⊢
      rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (hd (κ n)),← dist_eq_norm,
        dist_comm (a (κ n)) (b (κ n))]
      exact hn.le
    obtain ⟨p,_,ν,hν,hνP⟩ := (isCompact_closedBall (0 : ℂ) (L+1)).tendsto_subseq' hBall.frequently
    have hWidth : Tendsto (fun n ↦ |r (κ n)| / d (κ n)) atTop (𝓝 0) := by
      have hh := (hSmall.comp hκ.tendsto_atTop).mul hL
      rw [zero_mul] at hh
      refine hh.congr' ?_
      filter_upwards [hκ.tendsto_atTop.eventually hDpos] with n hn
      change (|r (κ n)| / D (κ n)) * (D (κ n) / d (κ n)) = _
      field_simp [hn.ne',(hd (κ n)).ne']
    exact ⟨κ ∘ ν,some p,hκ.comp hν,.intrusive p hνP
      ((signed_div_pos_limit_zero (fun n ↦ hd (κ n)) hWidth).comp hν.tendsto_atTop)⟩
  · have hDinv : Tendsto (fun n ↦ d (κ n)/D (κ n)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hD).congr fun n ↦ inv_div _ _
    have hSum : Tendsto (fun n ↦ max |d (κ n)| |r (κ n)| / D (κ n)) atTop (𝓝 0) := by
      have hh := hDinv.max (hSmall.comp hκ.tendsto_atTop)
      rw [max_self] at hh
      exact hh.congr fun n ↦ by
        rw [Function.comp_apply,abs_of_pos (hd (κ n)),max_div_div_right (show 0 ≤ D (κ n) from dist_nonneg)]
    have hSumPos : Tendsto (fun n ↦ max |d (κ n)| |r (κ n)| / D (κ n)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hSum,?_⟩
      filter_upwards [hκ.tendsto_atTop.eventually hDpos] with n hn
      exact div_pos ((abs_pos.2 (hd (κ n)).ne').trans_le (le_max_left _ _)) hn
    exact ⟨κ,none,hκ,.distant ((tendsto_inv_nhdsGT_zero.comp hSumPos).congr fun n ↦ inv_div _ _)⟩

/-- Compare the actual intermediate lens to one retained old chart.
Adjacency is checked in the only case where that old chart is an
ancestor of the inner one: the intermediate scale must still be
small relative to that ancestor. -/
theorem intermediate_lens_old_chart_subsequence
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
    (inner i : ι) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ j n, r j n ≠ 0)
    (hInner : Tendsto (fun n ↦ r inner n / d n) atTop (𝓝 0))
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (p : Option ℂ), StrictMono τ ∧
      IntermediateLensOldChart (c inner ∘ τ) (c i ∘ τ) (d ∘ τ) (r i ∘ τ) (Z i) p := by
  by_cases hi : inner = i
  · subst i
    exact ⟨id,some 0,strictMono_id,.intrusive 0 (by simp) hInner⟩
  rcases hPairs i hi with hFar | ⟨p,hp,hPoint,hSmall⟩ | ⟨p,hp,hPoint,hSmall⟩
  · exact distant_inner_chart_intermediate_lens_subsequence hd (Z i) hFar
  · have h₁ := hPoint.mul hInner.ofReal
    have h₂ := hSmall.mul hInner
    rw [Complex.ofReal_zero,mul_zero] at h₁
    rw [mul_zero] at h₂
    refine ⟨id,some 0,strictMono_id,.intrusive 0 (h₁.congr fun n ↦ ?_) (h₂.congr fun n ↦ ?_)⟩
    · simp only [Function.comp_apply,id_eq]
      rw [Complex.ofReal_div]
      have hr' : (r inner n : ℂ) ≠ 0 := by exact_mod_cast hr inner n
      have hd' : (d n : ℂ) ≠ 0 := by exact_mod_cast (hd n).ne'
      field_simp
    · simp only [Function.comp_apply,id_eq]
      field_simp [hr inner n,(hd n).ne']
  · exact ⟨id,none,strictMono_id,.ancestor p hp hPoint (hAdjacent i p hp hPoint hSmall)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.IntermediateLensOldChart.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.IntermediateLensOldChart.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.distant_inner_chart_intermediate_lens_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.distant_inner_chart_intermediate_lens_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_old_chart_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_old_chart_subsequence
