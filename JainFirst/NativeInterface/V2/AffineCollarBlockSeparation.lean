module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! A quantitative criterion for two thin necks to prescribe data at the
same point of a common affine parent. -/

open Set

public section

namespace JainFirst.NativeInterface.V2

variable {X : Type} [PseudoMetricSpace X]

private theorem inner_contains_of_proper_block
    {marks A B : Set X} {a b z : X} {outer inner width : ℝ}
    (hB : B ⊆ marks) (ha : a ∈ A) (hb : b ∈ B) (hAB : A ⊆ B) (hBA : ¬ B ⊆ A)
    (hDia : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ width)
    (hOut : ∀ x ∈ marks \ A, 2 * outer ≤ dist x a)
    (hInner : (3 / 2 : ℝ) * width < inner) (hz : dist z a < outer) :
    dist z b < inner := by
  obtain ⟨x,hx,hxA⟩ := Set.not_subset.mp hBA
  have hO := hOut x ⟨hB hx,hxA⟩
  have hD := hDia x hx a (hAB ha)
  have hD' := hDia a (hAB ha) b hb
  have hT := dist_triangle z a b
  linarith only [hO,hD,hD',hT,hInner,hz]

/-- Outer collars of separated blocks can meet outside both inner
collars only when they surround the same marked block. -/
theorem affineCollarBlock_eq_of_common_thin
    {marks A B : Set X} {a b z : X} {wA wB iA iB oA oB : ℝ}
    (hA : A ⊆ marks) (hB : B ⊆ marks) (ha : a ∈ A) (hb : b ∈ B)
    (hDiaA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ wA)
    (hDiaB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ wB)
    (hExtA : ∀ x ∈ marks \ A, 2 * oA ≤ dist x a)
    (hExtB : ∀ x ∈ marks \ B, 2 * oB ≤ dist x b)
    (hSpanA : wA < oA / 4) (hSpanB : wB < oB / 4)
    (hInnerA : (3 / 2 : ℝ) * wA < iA) (hInnerB : (3 / 2 : ℝ) * wB < iB)
    (hzA : iA < dist z a ∧ dist z a < oA) (hzB : iB < dist z b ∧ dist z b < oB) :
    A = B := by
  by_cases hAB : A ⊆ B
  · by_cases hBA : B ⊆ A
    · exact subset_antisymm hAB hBA
    · exact (hzB.1.not_gt (inner_contains_of_proper_block hB ha hb hAB hBA hDiaB hExtA hInnerB hzA.2)).elim
  by_cases hBA : B ⊆ A
  · exact (hzA.1.not_gt (inner_contains_of_proper_block hA hb ha hBA hAB hDiaA hExtB hInnerA hzB.2)).elim
  have hMeet : ∃ x, x ∈ A ∧ x ∈ B := by
    by_contra h
    have hOutsideA : b ∉ A := fun hba ↦ h ⟨b,hba,hb⟩
    have hOutsideB : a ∉ B := fun hab ↦ h ⟨a,ha,hab⟩
    have heA := hExtA b ⟨hB hb,hOutsideA⟩
    have heB := hExtB a ⟨hA ha,hOutsideB⟩
    have ht := dist_triangle a z b
    rw [dist_comm b a] at heA
    rw [dist_comm a z] at ht
    linarith only [heA,heB,ht,hzA.2,hzB.2]
  obtain ⟨x,hxA,hxB⟩ := hMeet
  obtain ⟨y,hyA,hyB⟩ := Set.not_subset.mp hAB
  obtain ⟨u,huB,huA⟩ := Set.not_subset.mp hBA
  have heA := hExtA u ⟨hB huB,huA⟩
  have heB := hExtB y ⟨hA hyA,hyB⟩
  have htA := dist_triangle u x a
  have htB := dist_triangle y x b
  have hwA : 0 ≤ wA := dist_nonneg.trans (hDiaA a ha a ha)
  have hwB : 0 ≤ wB := dist_nonneg.trans (hDiaB b hb b hb)
  exfalso
  linarith only [heA,heB,htA,htB,hDiaA x hxA a ha,hDiaA y hyA x hxA,
    hDiaB x hxB b hb,hDiaB u huB x hxB,hSpanA,hSpanB,hwA,hwB]

end JainFirst.NativeInterface.V2
