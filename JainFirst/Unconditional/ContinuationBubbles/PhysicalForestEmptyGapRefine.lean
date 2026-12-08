module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsLens
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual

/-! Drop the finite prefix where a signed packed width could be zero.
In a true unoccupied gap, original tests off its collapsed origin then
avoid every fixed old core, on one further strict original selection. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem native_empty_gap_old_trim_avoidance_of_eventual_width
    {J : Type*} [Fintype J]
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hNZ : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAd : ∀ j, NativeAffineParent c r Z inner j →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    (hFloor : RadialBelow floor d)
    (hGap : ∀ j, RadialBelow (nativeRadialDistance c inner j floor) d ∨
      RadialBelow d (nativeRadialDistance c inner j floor)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ B : Set ℂ, IsCompact B → (0 : ℂ) ∉ B → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (c inner (τ n)) (d (τ n)) B)
          (⋃ j, physicalBubbleFootprint (c j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m)) := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (eventually_all.2 hNZ)
  let ν (n : ℕ) := n+n₀
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  let νT := hν.tendsto_atTop
  have hNV (j : J) (n : ℕ) : r j (ν n) ≠ 0 := hn₀ (ν n) (by dsimp [ν]; omega) j
  have hGap' (j : J) :
      RadialBelow (nativeRadialDistance (fun j ↦ c j ∘ ν) inner j (floor ∘ ν)) (d ∘ ν) ∨
      RadialBelow (d ∘ ν) (nativeRadialDistance (fun j ↦ c j ∘ ν) inner j (floor ∘ ν)) := by
    rcases hGap j with h | h
    · exact Or.inl (h.comp νT)
    · exact Or.inr (h.comp νT)
  have hAd' (j : J) (q : ℂ) (hq : q ∈ Z j)
      (hp : Tendsto (fun n ↦ (c inner (ν n)-c j (ν n))/(r j (ν n) : ℂ)) atTop (𝓝 q))
      (hs : Tendsto (fun n ↦ r inner (ν n)/r j (ν n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (ν n)/r j (ν n)) atTop (𝓝 0) := by
    have hh : NativeAffineParent (fun j ↦ c j ∘ ν) (fun j ↦ r j ∘ ν) Z inner j :=
      ⟨q,hq,hp,hs⟩
    exact (hAd j (nativeAffineParent_of_strict_refine hNZ (hPair j) hν hh)).comp νT
  obtain ⟨κ,hκ,hTests⟩ := intermediate_lens_actual_gap_trim_avoidance
    (fun j ↦ c j ∘ ν) (fun j ↦ r j ∘ ν) S Z inner
    (fun n ↦ hd (ν n)) hNV hS (hInner.comp νT)
    (fun j hj ↦ (hPair j hj).refine hν) hAd' (hFloor.comp νT) hGap'
  exact ⟨ν ∘ κ,hν.comp hκ,hTests⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_empty_gap_old_trim_avoidance_of_eventual_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_empty_gap_old_trim_avoidance_of_eventual_width
