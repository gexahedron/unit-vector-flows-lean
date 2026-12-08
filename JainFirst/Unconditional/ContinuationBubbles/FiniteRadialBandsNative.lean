module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsLens
public import Mathlib.Data.Fintype.Option

/-! Literal old radial band index family: the two retained chart widths
and the actual distances of old physical centres from the inner one.
Representatives are drawn from these same sequences. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

/-- `none` is the retained inner width, `some none` the retained
outer width, and `some (some j)` is the original old distance of
chart `j`, floored by the inner width. -/
def nativeRadialBandScales {J : Type*} (a : J → ℕ → ℂ) (inner : J)
    (innerWidth outerWidth : ℕ → ℝ) : Option (Option J) → ℕ → ℝ
  | none => innerWidth
  | some none => outerWidth
  | some (some j) => nativeRadialDistance a inner j innerWidth

/-- The actual finite radial representatives are all on one strict
original refinement, and the distinct true inner and outer widths
remain ordered. Each actual chart obtains exactly one comparable band. -/
theorem exists_native_radial_bands_on_original_refinement
    {J : Type*} [Fintype J] (a : J → ℕ → ℂ) (inner : J)
    {innerWidth outerWidth : ℕ → ℝ}
    (hIn : ∀ᶠ n in atTop, 0 < innerWidth n) (hOut : ∀ᶠ n in atTop, 0 < outerWidth n)
    (hSeparated : RadialBelow innerWidth outerWidth) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (R : Option (Option J) → Option (Option J)), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      let r := fun j ↦ nativeRadialBandScales a inner innerWidth outerWidth j ∘ τ
      (∀ j, RadialComparable (r j) (r (R j))) ∧
      (∀ i j, R i = R j ↔ RadialComparable (r i) (r j)) ∧
      (∀ i j, R i ≠ R j → RadialBelow (r (R i)) (r (R j)) ∨ RadialBelow (r (R j)) (r (R i))) ∧
      (∀ j, R (R j) = R j) ∧
      RadialBelow (r (R none)) (r (R (some none))) ∧
      (∀ i j, (¬∃ k, R k = k ∧ RadialBelow (r (R i)) (r k) ∧ RadialBelow (r k) (r (R j))) →
        ∀ d : ℕ → ℝ, (∀ᶠ n in atTop, d n ≠ 0) →
          RadialBelow (r (R i)) d → RadialBelow d (r (R j)) →
          ∀ k, RadialBelow (r k) d ∨ RadialBelow d (r k)) := by
  let r₀ := nativeRadialBandScales a inner innerWidth outerWidth
  have hPos (j : Option (Option J)) : ∀ᶠ n in atTop, 0 < r₀ j n := by
    cases j with
    | none => exact hIn
    | some j =>
      cases j with
      | none => exact hOut
      | some j => exact nativeRadialDistance_pos a inner j hIn
  obtain ⟨τ,hτ,hTri⟩ := exists_common_finite_radial_subsequence r₀ hPos
  let r := fun j ↦ r₀ j ∘ τ
  have hP (j : Option (Option J)) : ∀ᶠ n in atTop, 0 < r j n := hτ.tendsto_atTop.eventually (hPos j)
  have hNZ (j : Option (Option J)) : ∀ᶠ n in atTop, r j n ≠ 0 := (hP j).mono fun _ hn ↦ hn.ne'
  obtain ⟨R,hR,hEq,hOrd,hIdem⟩ := exists_finite_radial_representatives r hP hTri
  have hSep : RadialBelow (r none) (r (some none)) := hSeparated.comp hτ.tendsto_atTop
  refine ⟨τ,R,hτ,hσ.comp hτ,hR,hEq,hOrd,hIdem,?_,?_⟩
  · exact radialBelow_comparable_trans (hNZ _) (hNZ _)
      (radialComparable_below_trans (hNZ _) (hNZ _) (radialComparable_symm (hR none)) hSep)
      (hR (some none))
  · intro i j hGap d hD hI hJ k
    exact finite_radial_gap_no_nonzero_comparable hNZ hTri (R i) (R j) hD hI hJ
      (finite_radial_gap_from_representatives hNZ hR (R i) (R j) hGap hIdem) k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_radial_bands_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_radial_bands_on_original_refinement
