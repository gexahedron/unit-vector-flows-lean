module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedCleanBranches
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensPacking

/-! The mixed clearance lens excludes only the genuine finite limits
of old packed centres. These limits are in the actual signed
half-plane after changing from sphere-centred coordinates, because
the old centres all belong to the same original physical strip. -/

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

private def mixedSignedClearanceInverse (top : Bool) : ℂ ↪ ℂ :=
  ⟨fun z ↦ compactBoundaryPhysicalOffset top (z - (if top then Complex.I else -Complex.I)),
    fun _ _ h ↦ by
      have hn := compact_boundary_physical_offset_injective top h
      simpa using congrArg (fun x : ℂ ↦ x + (if top then Complex.I else -Complex.I)) hn⟩

private theorem mixed_clearance_signed_inverse_right (top : Bool) (z : ℂ) :
    compactMixedBoundaryOffsetEmbedding top (if top then Complex.I else -Complex.I)
      (mixedSignedClearanceInverse top z) = z := by
  cases top <;>
    simp [compactMixedBoundaryOffsetEmbedding,mixedSignedClearanceInverse,compactBoundaryPhysicalOffset]

private theorem mixed_clearance_signed_centre_limit_mem_halfPlane
    (top : Bool) {c e : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c n))
    (hE : ∀ᶠ n in atTop, (e n).im ∈ Icc (0:ℝ) 1) {q : ℂ}
    (hLim : Tendsto (fun n ↦ (e n-c n)/(d n:ℂ)) atTop (𝓝 q)) :
    mixedSignedClearanceInverse top q ∈ HP := by
  have hh := (Complex.continuous_im.tendsto q).comp hLim
  have hi (n : ℕ) : ((e n-c n)/(d n:ℂ)).im = ((e n).im-(c n).im)/d n := by
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,Complex.sub_im,div_eq_mul_inv]
  cases top
  · have H : ∀ᶠ n in atTop, -(1:ℝ) ≤ ((e n-c n)/(d n:ℂ)).im := by
      filter_upwards [hD,hE] with n he hn
      rw [hi,le_div_iff₀ (hd n)]
      simp only [cylindricalSphereClearance,Bool.false_eq_true,ite_false] at he
      linarith [hn.1]
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds hh H
    change 0 ≤ (mixedSignedClearanceInverse false q).im
    simp [mixedSignedClearanceInverse,compactBoundaryPhysicalOffset]
    linarith
  · have H : ∀ᶠ n in atTop, ((e n-c n)/(d n:ℂ)).im ≤ (1:ℝ) := by
      filter_upwards [hD,hE] with n he hn
      rw [hi,div_le_iff₀ (hd n)]
      simp only [cylindricalSphereClearance,ite_true] at he
      linarith [hn.2]
    have h := le_of_tendsto_of_tendsto hh tendsto_const_nhds H
    change 0 ≤ (mixedSignedClearanceInverse true q).im
    simp [mixedSignedClearanceInverse,compactBoundaryPhysicalOffset]
    linarith

/-- Select the actual finite exclusions at the true clearance of an
original planar root on the boundary. Returned compact tests avoid all
fixed old cores on this very same clock, including genuinely
intruding old siblings. -/
theorem exists_compact_boundary_root_mixed_clearance_lens_with_ancestors
    {J : Type*} [Fintype J] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c inner n))
    (hC : ∀ j, ∀ᶠ n in atTop, (c j n).im ∈ Icc (0:ℝ) 1)
    (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ j, NativeAffineParent c r Z inner j →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (F : Finset ℂ), StrictMono τ ∧ (F : Set ℂ) ⊆ HP ∧
      ∀ B : Set ℂ, IsCompact B → Disjoint B
        ((F.map (compactMixedBoundaryOffsetEmbedding top (if top then Complex.I else -Complex.I)) : Finset ℂ) : Set ℂ) →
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
  let G := F.map (mixedSignedClearanceInverse top)
  refine ⟨τ,G,hτ,?_,?_⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨j,hj⟩ := (hF q).1 hq
    have H := hPts j
    rw [hj] at H
    cases H with
    | intrusive _ hp _ =>
      exact mixed_clearance_signed_centre_limit_mem_halfPlane top
        (fun n ↦ hd (τ n)) (hτ.tendsto_atTop.eventually hD)
        (hτ.tendsto_atTop.eventually (hC j)) hp
  · intro B hB hDis m
    apply hAvoid B hB _ m
    refine Set.disjoint_left.2 fun z hz hf ↦ Set.disjoint_left.1 hDis hz ?_
    exact Finset.mem_map.2 ⟨_,Finset.mem_map_of_mem _ hf,mixed_clearance_signed_inverse_right top z⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_clearance_lens_with_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_clearance_lens_with_ancestors
