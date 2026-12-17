module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Pointwise separation of block annuli using each outer boundary mark. -/

open Set

public section

namespace JainFirst.NativeInterface.V2

variable {X : Type} [PseudoMetricSpace X]

private theorem annularBlock_proper_subset_impossible
    {marks A B : Set X} {a b z : X} {w : ℝ}
    (hB : B ⊆ marks) (ha : a ∈ A) (hb : b ∈ B)
    (hAB : A ⊆ B) (hBA : ¬ B ⊆ A)
    (hDia : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ w)
    (hExt : ∀ x ∈ marks \ A, 2 * dist z a < dist x a)
    (hRad : (3 / 2 : ℝ) * w < dist z b) : False := by
  obtain ⟨x,hx,hxA⟩ := not_subset.mp hBA
  have hOut := hExt x ⟨hB hx,hxA⟩
  have hSpan := hDia x hx a (hAB ha)
  have hCenters := hDia a (hAB ha) b hb
  have hTriangle := dist_triangle z a b
  linarith only [hOut,hSpan,hCenters,hTriangle,hRad]

/-- The pointwise inner and outer inequalities of two active masks force
the same block. This includes singleton blocks and the whole mark list. -/
theorem annularBlock_eq_of_active
    {marks A B : Set X} {a b z : X} {wA wB : ℝ}
    (hA : A ⊆ marks) (hB : B ⊆ marks) (ha : a ∈ A) (hb : b ∈ B)
    (hDiaA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ wA)
    (hDiaB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ wB)
    (hExtA : ∀ x ∈ marks \ A, 2 * dist z a < dist x a)
    (hExtB : ∀ x ∈ marks \ B, 2 * dist z b < dist x b)
    (hRadA : (3 / 2 : ℝ) * wA < dist z a)
    (hRadB : (3 / 2 : ℝ) * wB < dist z b) : A = B := by
  by_cases hAB : A ⊆ B
  · by_cases hBA : B ⊆ A
    · exact subset_antisymm hAB hBA
    · exact (annularBlock_proper_subset_impossible hB ha hb hAB hBA hDiaB hExtA hRadB).elim
  by_cases hBA : B ⊆ A
  · exact (annularBlock_proper_subset_impossible hA hb ha hBA hAB hDiaA hExtB hRadA).elim
  have hMeet : ∃ x, x ∈ A ∧ x ∈ B := by
    by_contra h
    have hOutsideA : b ∉ A := fun hba ↦ h ⟨b,hba,hb⟩
    have hOutsideB : a ∉ B := fun hab ↦ h ⟨a,ha,hab⟩
    have heA := hExtA b ⟨hB hb,hOutsideA⟩
    have heB := hExtB a ⟨hA ha,hOutsideB⟩
    have ht := dist_triangle a z b
    rw [dist_comm b a] at heA
    rw [dist_comm a z] at ht
    linarith only [heA,heB,ht]
  obtain ⟨x,hxA,hxB⟩ := hMeet
  obtain ⟨y,hyA,hyB⟩ := not_subset.mp hAB
  obtain ⟨u,huB,huA⟩ := not_subset.mp hBA
  have heA := hExtA u ⟨hB huB,huA⟩
  have heB := hExtB y ⟨hA hyA,hyB⟩
  have htA := dist_triangle u x a
  have htB := dist_triangle y x b
  have hwA : 0 ≤ wA := dist_nonneg.trans (hDiaA a ha a ha)
  have hwB : 0 ≤ wB := dist_nonneg.trans (hDiaB b hb b hb)
  exfalso
  linarith only [heA,heB,htA,htB,hDiaA x hxA a ha,hDiaA y hyA x hxA,
    hDiaB x hxB b hb,hDiaB u huB x hxB,hRadA,hRadB,hwA,hwB]

end JainFirst.NativeInterface.V2
