module

public import JainFirst.Unconditional.MovingEndInverse.Recorded
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! The finite neck supports at most one nonconstant autonomous strip. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000



theorem short_indices {ι : Type} [Fintype ι] (k : ι → ℤ) (j : ι)
    (hj : -1 ≤ k j) (hn : ∀ l, l ≠ j → 0 ≤ k l) :
    -1 ≤ ∑ l, k l ∧
      ∀ q : ℤ, q ≤ 0 → ∑ l, k l = q →
        (k j = q ∧ ∀ l, l ≠ j → k l = 0) ∨
        (q = 0 ∧ k j = -1 ∧ ∃ z, z ≠ j ∧ k z = 1 ∧
          ∀ l, l ≠ j → l ≠ z → k l = 0) := by
  classical
  have hp : ∀ l ∈ Finset.univ.erase j, 0 ≤ k l :=
    fun l hl ↦ hn l (Finset.mem_erase.mp hl).1
  have hs := Finset.sum_nonneg hp
  have hc := Finset.sum_erase_add _ k (Finset.mem_univ j)
  refine ⟨by omega,?_⟩
  intro q hq hsum
  by_cases hv : ∀ l, l ≠ j → k l = 0
  · have hz := Finset.sum_eq_zero (s := Finset.univ.erase j) (f := k)
      (fun l hl ↦ hv l (Finset.mem_erase.mp hl).1)
    exact Or.inl ⟨by omega,hv⟩
  push Not at hv
  obtain ⟨z,hz,hk⟩ := hv
  have hz' := hn z hz
  have hm := Finset.mem_erase.mpr ⟨hz,Finset.mem_univ z⟩
  have hs' := Finset.single_le_sum hp hm
  refine Or.inr ⟨by omega,by omega,z,hz,by omega,?_⟩
  intro l hl hne
  have hnn := hn l hl
  have hb := Finset.sum_erase_add _ k hm
  have hm' : l ∈ (Finset.univ.erase j).erase z := Finset.mem_erase.mpr
    ⟨hne,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩⟩
  have hl' := Finset.single_le_sum (f := k) (fun x hx ↦ hp x (Finset.mem_erase.mp hx).2) hm'
  omega

end JainFirst.Unconditional.MovingEndInverse
