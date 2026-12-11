module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedLensAncestors
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedLensAncestors

/-! Retain the actual old-chart sources of a compact mixed root's
clearance lens. This is the original finite constructor with its
witnesses returned. The signed finite set is exactly the inverse image
of the physical set under the signed clearance coordinate map.
No projected origin is inserted and no arbitrary supplied finite set
is asserted to be minimal. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "HP" => boundaryHalfPlane

/-- The original compact clearance-fence selection retains every actual
intrusive source and both equivalent clean-test interfaces on that same
clock. The signed origin is excluded exactly when its physical image is
one of those retained sources. -/
theorem exists_compact_boundary_root_mixed_clearance_lens_with_sources
    {J : Type*} [Fintype J] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d : ℕ → ℝ}
    (hd : ∀ n,0 < d n)
    (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c inner n))
    (hC : ∀ j,∀ᶠ n in atTop,(c j n).im ∈ Icc (0:ℝ) 1)
    (hr : ∀ j,∀ᶠ n in atTop,r j n ≠ 0) (hS : ∀ j,IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPairs : ∀ j,inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ j,NativeAffineParent c r Z inner j →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0)) :
    let offset := compactMixedBoundaryOffsetEmbedding top
      (if top then Complex.I else -Complex.I)
    ∃ (τ : ℕ → ℕ) (points : J → Option ℂ) (F₀ F : Finset ℂ),
      StrictMono τ ∧
      (∀ j,IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ)
        (d ∘ τ) (r j ∘ τ) (Z j) (points j)) ∧
      (∀ z,z ∈ F₀ ↔ ∃ j,points j = some z) ∧
      (∀ z,z ∈ F ↔ offset z ∈ F₀) ∧
      (F : Set ℂ) ⊆ HP ∧
      (∀ B : Set ℂ,IsCompact B → Disjoint B (F₀ : Set ℂ) →
        ∀ m : ℕ,∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint (c inner (τ n)) (d (τ n)) B)
            (oldNativeTrimUnion (fun j ↦ c j ∘ τ) (fun j ↦ r j ∘ τ) S Z n m)) ∧
      ∀ B : Set ℂ,IsCompact B → Disjoint B ((F.map offset : Finset ℂ) : Set ℂ) →
        ∀ m : ℕ,∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint (c inner (τ n)) (d (τ n)) B)
            (oldNativeTrimUnion (fun j ↦ c j ∘ τ) (fun j ↦ r j ∘ τ) S Z n m) := by
  classical
  dsimp only
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (eventually_all.2 hr)
  let ν (n : ℕ) := n+n₀
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hV (j : J) (n : ℕ) : r j (ν n) ≠ 0 := hn₀ (ν n) (by dsimp [ν]; omega) j
  have hAd (j : J) (q : ℂ) (hq : q ∈ Z j)
      (hP : Tendsto (fun n ↦ (c inner (ν n)-c j (ν n))/(r j (ν n):ℂ)) atTop (𝓝 q))
      (hs : Tendsto (fun n ↦ r inner (ν n)/r j (ν n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (ν n)/r j (ν n)) atTop (𝓝 0) := by
    exact (hAnc j (nativeAffineParent_of_strict_refine hr (hPairs j) hν ⟨q,hq,hP,hs⟩)).comp
      hν.tendsto_atTop
  obtain ⟨κ,points,F₀,hκ,hPts,hF,hAvoid⟩ :=
    intermediate_lens_common_old_trim_avoidance (fun j ↦ c j ∘ ν) (fun j ↦ r j ∘ ν)
      S Z inner (fun n ↦ hd (ν n)) hV hS (hInner.comp hν.tendsto_atTop)
      (fun j hj ↦ (hPairs j hj).refine hν) hAd
  let τ := ν ∘ κ
  have hτ : StrictMono τ := hν.comp hκ
  let G := F₀.map (mixedSignedClearanceInverse top)
  refine ⟨τ,points,F₀,G,hτ,hPts,hF,?_,?_,hAvoid,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.1 hz
      rw [mixed_clearance_signed_inverse_right]
      exact hq
    · intro hz
      refine Finset.mem_map.2 ⟨_,hz,?_⟩
      apply (compactMixedBoundaryOffsetEmbedding top
        (if top then Complex.I else -Complex.I)).injective
      exact mixed_clearance_signed_inverse_right top _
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
    exact Finset.mem_map.2
      ⟨_,Finset.mem_map_of_mem _ hf,mixed_clearance_signed_inverse_right top z⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_clearance_lens_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_clearance_lens_with_sources
