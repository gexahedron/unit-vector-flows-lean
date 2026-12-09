module

public import JainFirst.DiscBoundaryExpansionPartition
import all JainFirst.DiscBoundaryExpansionPartition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! Compact subsets of the punctured boundary separate the original polygon
sides. This gives smooth side weights for the actual graph fibre rotation. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n)

theorem originalSides_separated :
    Pairwise fun i j ↦ Disjoint (d.side i) (d.side j) := by
  have hwrap : d.angle (Fin.last n) < d.angle 0 + 2 * Real.pi := by
    linarith [d.angle_nonneg 0, d.angle_lt (Fin.last n)]
  exact circle_gap_disjoint d.angle d.angle (fun _ ↦ le_rfl) d.ordered hwrap

/-- Cutting an original side by a compact set which avoids all punctures
leaves a compact set. -/
theorem isCompact_inter_originalSide {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface)
    (i : Fin (n + 1)) : IsCompact (K ∩ d.side i) := by
  let a : ℝ := if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
    else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let b := d.angle i
  let p (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have hphase : Continuous p := by fun_prop
  have ha : p a ∈ range d.puncture := by
    unfold a
    split_ifs with h
    · refine ⟨Fin.last n, ?_⟩
      change phase (d.angle (Fin.last n)) = phase (d.angle (Fin.last n) - 2 * Real.pi)
      have hper := phase_periodic (d.angle (Fin.last n) - 2 * Real.pi)
      rwa [sub_add_cancel] at hper
    · exact ⟨_, rfl⟩
  have hb : p b ∈ range d.puncture := ⟨i, rfl⟩
  have hEq : K ∩ d.side i = K ∩ p '' Icc a b := by
    ext z
    change z ∈ K ∩ p '' Ioo a b ↔ z ∈ K ∩ p '' Icc a b
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨h, image_mono Ioo_subset_Icc_self hz⟩
    · rintro ⟨hz, t, ht, rfl⟩
      have hne := (hKd hz).2
      refine ⟨hz, t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · intro h
        exact hne (h ▸ ha)
      · intro h
        exact hne (h.symm ▸ hb)
  rw [hEq]
  exact hK.inter_right (isCompact_Icc.image hphase).isClosed

/-- A compact connected subset of the punctured boundary stays in its initial side. -/
theorem compact_preconnected_subset_originalSide {K : Set ℂ} (hK : IsCompact K)
    (hConn : IsPreconnected K) (hKd : K ⊆ d.surface ∩ discBoundary)
    {i : Fin (n + 1)} (hi : (K ∩ d.side i).Nonempty) :
    K ⊆ d.side i := by
  let U := K ∩ d.side i
  let V := ⋃ j : {j : Fin (n + 1) // j ≠ i}, K ∩ d.side j.val
  have hSubset := hKd.trans_eq (originalSides_partition d).symm
  have hUnion : K ⊆ U ∪ V := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hSubset hz)
    by_cases h : j = i
    · exact Or.inl ⟨hz, h ▸ hj⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hz, hj⟩)
  have hDisj : Disjoint U V := by
    apply disjoint_left.2
    intro z hz hVz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hVz
    exact (disjoint_left.1 (originalSides_separated d j.property)) hj.2 hz.2
  have hS : K ⊆ d.surface := hKd.trans inter_subset_left
  have hU : IsClosed U := (isCompact_inter_originalSide d hK hS i).isClosed
  have hV : IsClosed V := (isCompact_iUnion fun (j : {j : Fin (n + 1) // j ≠ i}) ↦ isCompact_inter_originalSide d hK hS j.val).isClosed
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hConn) U V hU hV hUnion
    (by rw [hDisj.inter_eq, inter_empty]) with hLeft | hRight
  · exact hLeft.trans inter_subset_right
  · obtain ⟨z, hz⟩ := hi
    exact ((disjoint_left.1 hDisj) hz (hRight hz.1)).elim

/-- On a compact clipped source, all side weights are smooth, bounded and
equal to the single prescribed weight on their corresponding original side. -/
theorem exists_originalSideWeights {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    ∃ weights : (Fin (n + 1)) → ℂ → ℝ,
      (∀ i, ContDiff ℝ ∞ (weights i) ∧ range (weights i) ⊆ Icc 0 1) ∧
      ∀ i z, z ∈ K ∩ d.side i → weights i z = 1 ∧ ∀ j, j ≠ i → weights j z = 0 := by
  classical
  have hOne (i : Fin (n + 1)) :
      ∃ w : ℂ → ℝ, (ContDiff ℝ ∞ w ∧ range w ⊆ Icc 0 1) ∧
        (∀ z ∈ K ∩ d.side i, w z = 1) ∧
        (∀ j, j ≠ i → ∀ z ∈ K ∩ d.side j, w z = 0) := by
    let V := ⋃ j : {j : Fin (n + 1) // j ≠ i}, K ∩ d.side j.val
    have hVc : IsClosed V :=
      (isCompact_iUnion fun (j : {j : Fin (n + 1) // j ≠ i}) ↦ isCompact_inter_originalSide d hK hKd j.val).isClosed
    have hDisj : K ∩ d.side i ⊆ Vᶜ := by
      intro z hz hv
      obtain ⟨j, hj⟩ := mem_iUnion.1 hv
      exact (disjoint_left.1 (originalSides_separated d j.property)) hj.2 hz.2
    obtain ⟨w, hw, hw01, hw1, _, hwas⟩ := (isCompact_inter_originalSide d hK hKd i).exists_contDiff_cutoff
      hVc.isOpen_compl hDisj
    refine ⟨w, ⟨hw, hw01⟩, fun z hz ↦ mem_singleton_iff.1
      (show z ∈ w ⁻¹' {1} from interior_subset (hw1 hz)), ?_⟩
    intro j hj z hz
    exact image_eq_zero_of_notMem_tsupport (fun hs ↦ hwas hs (mem_iUnion.2 ⟨⟨j, hj⟩, hz⟩))
  choose weights hReg hEq using hOne
  exact ⟨weights, hReg, fun i z hz ↦ ⟨(hEq i).1 z hz, fun j hj ↦ (hEq j).2 i hj.symm z hz⟩⟩

end JainFirst.DiscBoundaryExpansion
