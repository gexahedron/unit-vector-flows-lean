module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowing
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! All occupied interior widths admit simultaneous honest old-core
fences. Every finite exceptional set is obtained by the actual old
centre selection; its origin is kept for the actual inner chart. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- Select the actual intrusive centres and test avoidance for every
chosen interior lens width on one common further original sequence.
This is geometry of the original old charts only, and in particular
does not assert that a full annulus has zero residual energy. -/
theorem exists_interior_common_finite_old_fences
    {J I : Type*} [Fintype J] [Fintype I]
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) (d : I → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n) (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : ∀ i, Tendsto (fun n ↦ r inner n/d i n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ i j q, q ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d i n/r j n) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (F : I → Finset ℂ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧ (∀ i, (0 : ℂ) ∈ F i) ∧
      ∀ i T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ m : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m) := by
  classical
  let P (i : I) (τ : ℕ → ℕ) := ∃ F : Finset ℂ, (0 : ℂ) ∈ F ∧
      ∀ T, IsCompact T → Disjoint T (F : Set ℂ) → ∀ m : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m)
  have hStep (i : I) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (eventually_all.2 (fun j ↦ hψ.tendsto_atTop.eventually (hr j)))
    let ν (n : ℕ) := n+N
    have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
    have hθν : StrictMono (ψ ∘ ν) := hψ.comp hν
    have hNZ (j : J) (n : ℕ) : r j ((ψ ∘ ν) n) ≠ 0 := hN (ν n) (Nat.le_add_left _ _) j
    have hAnc' := fun j q hq hpt hsc ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner hr hPair (hAnc i) hθν j q hq hpt hsc
    obtain ⟨κ,_,A,hκ,_,_,hAvoid⟩ := intermediate_lens_common_old_trim_avoidance
      (fun j ↦ c j ∘ ψ ∘ ν) (fun j ↦ r j ∘ ψ ∘ ν) S Z inner
      (fun n ↦ hd i ((ψ ∘ ν) n)) hNZ hS
      ((hInner i).comp hθν.tendsto_atTop)
      (fun j hj ↦ (hPair j hj).refine hθν) hAnc'
    refine ⟨ν ∘ κ,hν.comp hκ,insert 0 A,Finset.mem_insert_self _ _,?_⟩
    intro T hT hTA m
    have hTA' : Disjoint T (A : Set ℂ) := Set.disjoint_left.2 fun z hz hzA ↦
      Set.disjoint_left.1 hTA hz (Finset.mem_insert_of_mem hzA)
    exact hAvoid T hT hTA' m
  have hKeep (i : I) (ψ κ : ℕ → ℕ) (hκ : StrictMono κ) (h : P i ψ) : P i (ψ ∘ κ) := by
    obtain ⟨F,hF,h⟩ := h
    exact ⟨F,hF,fun T hT hDis m ↦ hκ.tendsto_atTop.eventually (h T hT hDis m)⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset I)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ)
    (fun i _ ψ κ hκ h ↦ hKeep i ψ κ hκ h)
  choose F hF hAvoid using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,F,hτ,hσ.comp hτ,hF,hAvoid⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_common_finite_old_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_common_finite_old_fences
