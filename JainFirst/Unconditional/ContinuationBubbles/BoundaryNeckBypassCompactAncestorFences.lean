module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedFences
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! Compact lens tests in signed coordinates avoid the actual old
packed cores. Every excluded signed point is the limit of a genuine
old centre, and therefore belongs to the actual edge half-plane.
Larger packed ancestors are allowed at their true larger scales. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "HP" => boundaryHalfPlane

theorem exists_signed_boundary_common_native_clean_lenses_of_ancestor_rates
    {J I : Type*} [Fintype J] [Fintype I] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) (d : I → ℕ → ℝ)
    (hc : ∀ᶠ n in atTop,(c inner n).im = if top then 1 else 0)
    (hC : ∀ j,∀ᶠ n in atTop,(c j n).im ∈ Icc (0:ℝ) 1)
    (hd : ∀ i n,0 < d i n) (hr : ∀ j,∀ᶠ n in atTop,r j n ≠ 0) (hS : ∀ j,IsClosed (S j))
    (hInner : ∀ i,Tendsto (fun n ↦ r inner n/d i n) atTop (𝓝 0))
    (hPair : ∀ j,inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ (i : I) (j : J) (q : ℂ), q ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n:ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d i n/r j n) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (F : I → Finset ℂ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i,(F i : Set ℂ) ⊆ HP) ∧
      ∀ i T,IsCompact T → Disjoint T (((F i).map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) →
        ∀ m : ℕ,∀ᶠ n in atTop,Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m) := by
  classical
  let P (i : I) (τ : ℕ → ℕ) := ∃ F : Finset ℂ,(F : Set ℂ) ⊆ HP ∧
      ∀ T,IsCompact T → Disjoint T ((F.map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) →
        ∀ m : ℕ,∀ᶠ n in atTop,Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m)
  have hStep (i : I) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ,StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨A,hA⟩ := eventually_atTop.1
      (eventually_all.2 (fun j ↦ hψ.tendsto_atTop.eventually (hr j)))
    let ν (n : ℕ) := n+A
    have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
    have hθν : StrictMono (ψ ∘ ν) := hψ.comp hν
    have hNZ (j : J) (n : ℕ) : r j ((ψ ∘ ν) n) ≠ 0 := hA (ν n) (Nat.le_add_left _ _) j
    have hAnc' := fun j q hq hpt hsc ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner hr hPair (hAnc i) hθν j q hq hpt hsc
    obtain ⟨κ,point,F,hκ,hI,hRead,hAvoid⟩ := intermediate_lens_common_old_trim_avoidance
      (fun j ↦ c j ∘ ψ ∘ ν) (fun j ↦ r j ∘ ψ ∘ ν) S Z inner
      (fun n ↦ hd i ((ψ ∘ ν) n)) hNZ hS
      ((hInner i).comp hθν.tendsto_atTop)
      (fun j hj ↦ (hPair j hj).refine hθν) hAnc'
    let τ := ψ ∘ ν ∘ κ
    have hτ : StrictMono τ := hψ.comp (hν.comp hκ)
    refine ⟨ν ∘ κ,hν.comp hκ,F.map (compactBoundaryPhysicalOffsetEmbedding top),?_,?_⟩
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.1 hz
      obtain ⟨j,hj⟩ := (hRead q).1 hq
      have hh := hI j
      rw [hj] at hh
      cases hh with
      | intrusive _ hPt _ =>
        exact compact_boundary_native_intrusive_point_in_halfPlane top
          (fun n ↦ hd i (τ n)) (hτ.tendsto_atTop.eventually hc)
          (hτ.tendsto_atTop.eventually (hC j)) hPt
    · intro T hT hDis m
      have hDis' : Disjoint T (F : Set ℂ) := by
        simpa only [compact_boundary_physical_offset_map_twice] using hDis
      exact hAvoid T hT hDis' m
  have hKeep (i : I) (ψ κ : ℕ → ℕ) (hκ : StrictMono κ) (h : P i ψ) : P i (ψ ∘ κ) := by
    obtain ⟨F,hF,h⟩ := h
    exact ⟨F,hF,fun T hT hDis m ↦ hκ.tendsto_atTop.eventually (h T hT hDis m)⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset I)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ) (fun i _ ψ κ hκ h ↦ hKeep i ψ κ hκ h)
  choose F hF hAvoid using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,F,hτ,hσ.comp hτ,hF,hAvoid⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_signed_boundary_common_native_clean_lenses_of_ancestor_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_signed_boundary_common_native_clean_lenses_of_ancestor_rates
