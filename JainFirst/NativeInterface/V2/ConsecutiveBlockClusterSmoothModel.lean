module

public import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import all JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import all JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.V4.Coherence
import JainFirst.NativeInterface.V2.AffineRealMarkSides

/-! A whole cluster block has a smooth pulled-back mask whose boundary
value is the identical mask on the observed component. -/

open Complex Filter Function
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

/-- The limit of the parent finite marks in the framed observed component. -/
@[expose] def componentProjectiveMarks {n m : ℕ} (d : Domain m) (π : Fin (n+1) → Fin (m+1)) (j : Fin n) : ℂ :=
  (outputFrame d).toFun (d.puncture (π j.succ))

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)} (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "u" => componentProjectiveMarks d π
local notation "L" => componentLimit_blockLayout hm hφ
local notation "E" => ComponentBlockLayout.expandBlock L
local notation "x" => finiteCoordinate d

variable (B : ConsecutiveMarkBlock (m+1))

private theorem expandedBlock_leftNeighbor_exists {i : Fin (m+1)} (hi : B.leftNeighbor = some i) :
    ∃ j, (E B).leftNeighbor = some j := by
  have hLt := (L).separated i B.first (B.leftNeighbor_lt hi)
  have hn : 0 < (E B).first.val := (Nat.zero_le ((L).last i).val).trans_lt hLt
  exact ⟨_,(E B).leftNeighbor_eq_some hn⟩

private theorem expandedBlock_rightNeighbor_exists {i : Fin (m+1)} (hi : B.rightNeighbor = some i) :
    ∃ j, (E B).rightNeighbor = some j := by
  have hLt := ((L).separated B.last i (B.last_lt_rightNeighbor hi)).trans_le ((L).first_le_last i)
  have hn : (E B).last.val + 1 < n + 1 := (Nat.succ_le_of_lt hLt).trans_lt ((L).last i).isLt
  exact ⟨_,(E B).rightNeighbor_eq_some hn⟩

theorem componentLimit_expandedBlock_first_mark :
    u ((E B).first) = realBoundaryPoint (x B.first) := by
  have h : π ((E B).first).succ = B.first.succ := cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) _
  rw [componentProjectiveMarks,h,outputFrame_input]

theorem componentLimit_expandedBlock_last_mark :
    u ((E B).last) = realBoundaryPoint (x B.last) := by
  have h : π ((E B).last).succ = B.last.succ := cluster_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) _
  rw [componentProjectiveMarks,h,outputFrame_input]

private theorem expandedBlock_neighbor_mark (i : Fin (n+1)) (o : Option (Fin (m+1)))
    (h : π i.succ = (o.map Fin.succ).getD 0) :
    u i = o.elim 1 (fun j ↦ realBoundaryPoint (x j)) := by
  cases o with
  | none =>
    change π i.succ = 0 at h
    simp only [componentProjectiveMarks,h,outputFrame_output,Option.elim_none]
  | some j =>
    change π i.succ = j.succ at h
    simp only [componentProjectiveMarks,h,outputFrame_input,Option.elim_some]

private theorem blockNeighborFactor_eq_of_cluster (w : ℂ)
    (j : Option (Fin (n+1))) (i : Option (Fin (m+1)))
    (h0 : ∀ a, j = some a → π a.succ = (i.map Fin.succ).getD 0)
    (h1 : ∀ a, i = some a → a ≠ B.first ∧ ∃ b, j = some b) :
    projectiveNeighborFactor u (E B) w j = neighborFactor x B w i := by
  cases j with
  | none =>
    cases i with
    | none => rfl
    | some i =>
      obtain ⟨_,k,h⟩ := h1 i rfl
      cases h
  | some a =>
    have hA := expandedBlock_neighbor_mark (d := d) a i (h0 a rfl)
    cases i with
    | none =>
      exact projectiveNeighborFactor_output (E B) w a hA
    | some i =>
      have hi := (h1 i rfl).1
      unfold projectiveNeighborFactor neighborFactor
      simp only [Option.elim_some,componentLimit_expandedBlock_first_mark hm hφ B,hA,ConsecutiveMarkBlock.radiusSq,
        exteriorRatio_real w (x B.first) (x i) ((coordinate_strictMono d).injective.ne hi.symm)]

/-- The smooth model at the projective cluster limit is the exact observed
block mask, including the correct exterior factors at both ends. -/
theorem componentLimit_projectiveBlockMask_eq (w : ℂ) (hw : w ≠ (x B.first : ℂ)) :
    projectiveBlockMask u (E B) w = blockMask x B w := by
  have hl : projectiveNeighborFactor u (E B) w (E B).leftNeighbor =
      neighborFactor x B w B.leftNeighbor :=
    blockNeighborFactor_eq_of_cluster hm hφ B w _ _
      (fun _ h ↦ componentLimit_expandBlock_leftNeighbor hm hφ B h)
      (fun _ h ↦ ⟨B.neighbor_ne_first (Or.inl h),expandedBlock_leftNeighbor_exists hm hφ B h⟩)
  have hr : projectiveNeighborFactor u (E B) w (E B).rightNeighbor =
      neighborFactor x B w B.rightNeighbor :=
    blockNeighborFactor_eq_of_cluster hm hφ B w _ _
      (fun _ h ↦ componentLimit_expandBlock_rightNeighbor hm hφ B h)
      (fun _ h ↦ ⟨B.neighbor_ne_first (Or.inr h),expandedBlock_rightNeighbor_exists hm hφ B h⟩)
  unfold projectiveBlockMask blockMask widthFactor
  rw [hl,hr,componentLimit_expandedBlock_first_mark hm hφ B,componentLimit_expandedBlock_last_mark hm hφ B,widthRatio_real w _ _ hw]
  rfl

/-- The exact nonvanishing conditions for the model at an expanded cluster block. -/
theorem componentLimit_projectiveBlockMask_guards (w : ℂ) (hw : w ≠ (x B.first : ℂ)) :
    radialDiff w (u ((E B).first)) ≠ 0 ∧ u ((E B).last) ≠ 1 ∧
      ∀ j, (E B).IsNeighbor j → u ((E B).first) ≠ u j := by
  refine ⟨?_,?_,?_⟩
  · rw [componentLimit_expandedBlock_first_mark hm hφ B,radialDiff_real]
    exact mul_ne_zero (sub_ne_zero.mpr hw) (denominator_real_ne _)
  · rw [componentLimit_expandedBlock_last_mark hm hφ B]
    exact realBoundaryPoint_ne_one _
  · intro j hj
    have H (i : Option (Fin (m+1))) (h : π j.succ = (i.map Fin.succ).getD 0)
        (hI : ∀ k, i = some k → k ≠ B.first) : u ((E B).first) ≠ u j := by
      rw [componentLimit_expandedBlock_first_mark hm hφ B,expandedBlock_neighbor_mark (d := d) j i h]
      cases i with
      | none => exact realBoundaryPoint_ne_one _
      | some k =>
        exact fun he ↦ (hI k rfl) ((coordinate_strictMono d).injective
          (DomainTree.realBoundaryPoint_injective he.symm))
    rcases hj with hl | hr
    · exact H B.leftNeighbor (componentLimit_expandBlock_leftNeighbor hm hφ B hl)
        (fun _ he ↦ B.neighbor_ne_first (Or.inl he))
    · exact H B.rightNeighbor (componentLimit_expandBlock_rightNeighbor hm hφ B hr)
        (fun _ he ↦ B.neighbor_ne_first (Or.inr he))

/-- The actual model is jointly smooth near the observed framed point and
the entire limiting projective mark vector. -/
theorem componentLimit_projectiveBlockMask_contDiffAt (w : ℂ) (hw : w ≠ (x B.first : ℂ)) :
    ContDiffAt ℝ ∞ (fun p : (Fin (n+1) → ℂ) × ℂ ↦ projectiveBlockMask p.1 (E B) p.2) (u,w) := by
  obtain ⟨hR,hLast,hN⟩ := componentLimit_projectiveBlockMask_guards hm hφ B w hw
  exact projectiveBlockMask_contDiffAt (E B) hR hLast hN

end JainFirst.NativeInterface.V2
