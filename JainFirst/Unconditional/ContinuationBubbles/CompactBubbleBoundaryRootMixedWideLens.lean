module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedCleanBranches
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensPacking

/-! The mixed wide lens excludes only the genuine finite limits of old
packed centres. The true clearance is now negligible, so the common
signed coordinates have zero pivot. The original physical strip
forces all finite centre limits into the signed half-plane. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "HP" => boundaryHalfPlane

private def mixedSignedWideInverse (top : Bool) : ℂ ↪ ℂ :=
  compactBoundaryPhysicalOffsetEmbedding top

private theorem mixed_wide_signed_inverse_right (top : Bool) (z : ℂ) :
    compactMixedBoundaryOffsetEmbedding top 0 (mixedSignedWideInverse top z) = z := by
  cases top <;>
    simp [compactMixedBoundaryOffsetEmbedding,mixedSignedWideInverse,
      compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset]

private theorem mixed_wide_signed_centre_limit_mem_halfPlane
    (top : Bool) {c e : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hD : Tendsto (fun n ↦ cylindricalSphereClearance top (c n)/d n) atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, (e n).im ∈ Icc (0:ℝ) 1) {q : ℂ}
    (hLim : Tendsto (fun n ↦ (e n-c n)/(d n:ℂ)) atTop (𝓝 q)) :
    mixedSignedWideInverse top q ∈ HP := by
  have hh := (Complex.continuous_im.tendsto q).comp hLim
  have hi (n : ℕ) : ((e n-c n)/(d n:ℂ)).im = ((e n).im-(c n).im)/d n := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,Complex.sub_im,div_eq_mul_inv]
  cases top
  · have H : ∀ᶠ n in atTop, -(cylindricalSphereClearance false (c n)/d n) ≤ ((e n-c n)/(d n:ℂ)).im := by
      filter_upwards [hE] with n hn
      rw [hi,←neg_div]
      apply div_le_div_of_nonneg_right _ (hd n).le
      simp only [cylindricalSphereClearance,Bool.false_eq_true,ite_false]
      linarith [hn.1]
    have hD' : Tendsto (fun n ↦ -(cylindricalSphereClearance false (c n)/d n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hD.neg
    have h := le_of_tendsto_of_tendsto hD' hh H
    change 0 ≤ (mixedSignedWideInverse false q).im
    simpa [mixedSignedWideInverse,compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset] using h
  · have H : ∀ᶠ n in atTop, ((e n-c n)/(d n:ℂ)).im ≤ cylindricalSphereClearance true (c n)/d n := by
      filter_upwards [hE] with n hn
      rw [hi]
      apply div_le_div_of_nonneg_right _ (hd n).le
      simpa only [cylindricalSphereClearance,ite_true] using sub_le_sub_right hn.2 (c n).im
    have h := le_of_tendsto_of_tendsto hh hD H
    change 0 ≤ (mixedSignedWideInverse true q).im
    simpa [mixedSignedWideInverse,compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset] using h

/-- Select the actual finite exclusions above the true clearance of an
original planar root on the boundary. Returned compact tests avoid all
fixed old cores on this very same clock, including genuinely
intruding old siblings. -/
theorem exists_compact_boundary_root_mixed_wide_lens
    {J : Type*} [Fintype J] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hD : Tendsto (fun n ↦ cylindricalSphereClearance top (c inner n)/d n) atTop (𝓝 0))
    (hC : ∀ j, ∀ᶠ n in atTop, (c j n).im ∈ Icc (0:ℝ) 1)
    (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ j, NativeAffineParent c r Z inner j →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (F : Finset ℂ), StrictMono τ ∧ (F : Set ℂ) ⊆ HP ∧
      ∀ B : Set ℂ, IsCompact B → Disjoint B
        ((F.map (compactMixedBoundaryOffsetEmbedding top 0) : Finset ℂ) : Set ℂ) →
        ∀ m : ℕ, ∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint (c inner (τ n)) (d (τ n)) B)
            (oldNativeTrimUnion (fun j ↦ c j ∘ τ) (fun j ↦ r j ∘ τ) S Z n m) := by
  classical
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (eventually_all.2 hr)
  let ν (n : ℕ) := n+n₀
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hV (j : J) (n : ℕ) : r j (ν n) ≠ 0 := hn₀ (ν n) (by dsimp [ν]; omega) j
  have hAd (j : J) (q : ℂ) (hq : q ∈ Z j)
      (hP : Tendsto (fun n ↦ (c inner (ν n)-c j (ν n))/(r j (ν n):ℂ)) atTop (𝓝 q))
      (hs : Tendsto (fun n ↦ r inner (ν n)/r j (ν n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (ν n)/r j (ν n)) atTop (𝓝 0) := by
    exact (hAnc j (nativeAffineParent_of_strict_refine hr (hPairs j) hν ⟨q,hq,hP,hs⟩)).comp hν.tendsto_atTop
  obtain ⟨κ,points,F,hκ,hPts,hF,hAvoid⟩ :=
    intermediate_lens_common_old_trim_avoidance (fun j ↦ c j ∘ ν) (fun j ↦ r j ∘ ν)
      S Z inner (fun n ↦ hd (ν n)) hV hS (hInner.comp hν.tendsto_atTop)
      (fun j hj ↦ (hPairs j hj).refine hν) hAd
  let τ := ν ∘ κ
  have hτ : StrictMono τ := hν.comp hκ
  let G := F.map (mixedSignedWideInverse top)
  refine ⟨τ,G,hτ,?_,?_⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨j,hj⟩ := (hF q).1 hq
    have H := hPts j
    rw [hj] at H
    cases H with
    | intrusive _ hp _ =>
      exact mixed_wide_signed_centre_limit_mem_halfPlane top
        (fun n ↦ hd (τ n)) (hD.comp hτ.tendsto_atTop)
        (hτ.tendsto_atTop.eventually (hC j)) hp
  · intro B hB hDis m
    apply hAvoid B hB _ m
    refine Set.disjoint_left.2 fun z hz hf ↦ Set.disjoint_left.1 hDis hz ?_
    exact Finset.mem_map.2 ⟨_,Finset.mem_map_of_mem _ hf,mixed_wide_signed_inverse_right top z⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_wide_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_wide_lens
