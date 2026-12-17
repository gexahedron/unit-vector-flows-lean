module

public import JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.Coherence

/-!
Each descendant branch stays within half of the original next gap in its
parent's output frame, including when some edges have zero scale.
-/

open Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- The interval holding all finite marks of the fully expanded subtree
in the original output frame of this vertex. -/
def subtreeInterval (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) : Set ℝ :=
  Icc (T.firstFiniteCoordinate hT v) (T.firstFiniteCoordinate hT v + T.assembledWidth hT q v)

private theorem inputWidth_le_assembledWidth (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (v : Fin (T.edges + 1)) :
    inputWidth (T.domain v) (arity_pos hT v) ≤ T.assembledWidth hT q v := by
  rw [assembledWidth]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro e _
  split
  · apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg (hq e)))
        (assembledWidth_nonneg T hT q hq e.succ)
    · exact add_nonneg zero_le_one (assembledWidth_nonneg T hT q hq e.succ)
  · exact le_rfl

theorem finiteCoordinate_mem_subtreeInterval (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    finiteCoordinate (T.domain v) i ∈ T.subtreeInterval hT q v := by
  refine ⟨(coordinate_strictMono _).monotone (Nat.zero_le _), ?_⟩
  have h : finiteCoordinate (T.domain v) i ≤ finiteCoordinate (T.domain v) (last (arity_pos hT v)) := by
    apply (coordinate_strictMono _).monotone
    have hi := i.isLt
    change i.val ≤ T.arity v - 1
    omega
  have H := inputWidth_le_assembledWidth T hT q hq v
  change finiteCoordinate (T.domain v) (last (arity_pos hT v)) - T.firstFiniteCoordinate hT v ≤
    T.assembledWidth hT q v at H
  change finiteCoordinate (T.domain v) i ≤ T.firstFiniteCoordinate hT v + T.assembledWidth hT q v
  linarith

theorem edgeCoordinate_bounds (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 ≤ q e) (e : Fin T.edges) {x : ℝ} (hx : x ∈ T.subtreeInterval hT q e.succ) :
    T.edgeAnchor e ≤ T.edgeCoordinate hT q e x ∧
    T.edgeCoordinate hT q e x < T.edgeAnchor e + inputGap (T.domain (T.parent e)) (T.slot e) / 2 := by
  let a := T.firstFiniteCoordinate hT e.succ
  let w := T.assembledWidth hT q e.succ
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  let s := T.edgeDilation hT q e
  let t := oneNodeScale (q e)
  have hw : 0 ≤ w := assembledWidth_nonneg T hT q hq e.succ
  have hg : 0 < g := inputGap_pos _ _
  have ht : 0 ≤ t := scale_nonneg (hq e)
  have hs : 0 ≤ s := edgeDilation_nonneg T hT q hq e
  have hq' : g * w / (g + w) ≤ g := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hg hw)).2
    linarith [mul_self_nonneg g]
  have hs' : s * w = 2 * t * (g * w / (g + w)) := by
    change (2 * t * g / (g + w)) * w = _
    ring
  have hb : s * w < g / 2 := by
    rw [hs']
    exact (mul_le_mul_of_nonneg_left hq' (mul_nonneg (by norm_num) ht)).trans_lt (by
      have h := mul_lt_mul_of_pos_right (oneNodeScale_lt (q e)) hg
      change t * g < (1 / 4 : ℝ) * g at h
      linarith)
  change a ≤ x ∧ x ≤ a + w at hx
  change T.edgeAnchor e ≤ T.edgeAnchor e + s * (x - a) ∧ T.edgeAnchor e + s * (x - a) < T.edgeAnchor e + g / 2
  have H := mul_le_mul_of_nonneg_left (show x - a ≤ w by linarith [hx.2]) hs
  exact ⟨le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hx.1)), by linarith⟩

/-- A branch mark lies strictly before every later parent input. -/
theorem edgeCoordinate_lt_later (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e : Fin T.edges)
    {x : ℝ} (hx : x ∈ T.subtreeInterval hT q e.succ)
    (i : Fin (T.arity (T.parent e))) (hi : (T.slot e).val < i.val) :
    T.edgeCoordinate hT q e x < finiteCoordinate (T.domain (T.parent e)) i := by
  have hj : (T.slot e).val + 1 < T.arity (T.parent e) :=
    (Nat.succ_le_of_lt hi).trans_lt i.isLt
  let j : Fin (T.arity (T.parent e)) := ⟨(T.slot e).val + 1, hj⟩
  have hG : inputGap (T.domain (T.parent e)) (T.slot e) =
      finiteCoordinate (T.domain (T.parent e)) j - T.edgeAnchor e := by
    simp only [inputGap, nextGap, dite_eq_left hj, edgeAnchor, j]
  have hl := (edgeCoordinate_bounds T hT q hq e hx).2
  have hg := inputGap_pos (T.domain (T.parent e)) (T.slot e)
  have hji : j ≤ i := Nat.succ_le_of_lt hi
  have hB := (coordinate_strictMono (T.domain (T.parent e))).monotone hji
  linarith

theorem edgeCoordinate_ne_other_input (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e : Fin T.edges) {x : ℝ}
    (hx : x ∈ T.subtreeInterval hT q e.succ)
    (i : Fin (T.arity (T.parent e))) (hi : i ≠ T.slot e) :
    T.edgeCoordinate hT q e x ≠ finiteCoordinate (T.domain (T.parent e)) i := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hl := (coordinate_strictMono (T.domain (T.parent e))) h
    exact (hl.trans_le (edgeCoordinate_bounds T hT q hq e hx).1).ne'
  · exact (edgeCoordinate_lt_later T hT q hq e hx i h).ne

private theorem edgeCoordinate_lt_of_slot_lt (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e f : Fin T.edges)
    (hpar : T.parent e = T.parent f) (hslot : (T.slot e).val < (T.slot f).val)
    {x y : ℝ} (hx : x ∈ T.subtreeInterval hT q e.succ) (hy : y ∈ T.subtreeInterval hT q f.succ) :
    T.edgeCoordinate hT q e x < T.edgeCoordinate hT q f y := by
  let j := Fin.cast (congrArg T.arity hpar.symm) (T.slot f)
  have hJ : finiteCoordinate (T.domain (T.parent e)) j = T.edgeAnchor f :=
    finiteCoordinate_eq_of_heq (congrArg T.arity hpar) (dependent_apply_heq T.domain hpar) rfl
  have h := edgeCoordinate_lt_later T hT q hq e hx j hslot
  rw [hJ] at h
  exact h.trans_le (edgeCoordinate_bounds T hT q hq f hy).1

theorem edgeCoordinate_ne_other_branch (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e f : Fin T.edges)
    (hpar : T.parent e = T.parent f) (hne : e ≠ f)
    {x y : ℝ} (hx : x ∈ T.subtreeInterval hT q e.succ) (hy : y ∈ T.subtreeInterval hT q f.succ) :
    T.edgeCoordinate hT q e x ≠ T.edgeCoordinate hT q f y := by
  have h := fun he ↦ hne (hT.2.2.1 e f hpar he)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (edgeCoordinate_lt_of_slot_lt T hT q hq e f hpar hlt hx hy).ne
  · exact (edgeCoordinate_lt_of_slot_lt T hT q hq f e hpar.symm hgt hy hx).ne'

private theorem edgeCoordinate_mem_subtreeInterval (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (e : Fin T.edges) {x : ℝ}
    (hx : x ∈ T.subtreeInterval hT q e.succ) :
    T.edgeCoordinate hT q e x ∈ T.subtreeInterval hT q (T.parent e) := by
  let v := T.parent e
  let a := T.firstFiniteCoordinate hT v
  let z := finiteCoordinate (T.domain v) (last (arity_pos hT v))
  let w := T.assembledWidth hT q e.succ
  let s := T.edgeDilation hT q e
  have h := edgeCoordinate_bounds T hT q hq e hx
  refine ⟨?_, ?_⟩
  · exact ((finiteCoordinate_mem_subtreeInterval T hT q hq v (T.slot e)).1).trans h.1
  · by_cases hlast : T.lastInput e
    · have hslot : T.slot e = last (arity_pos hT v) := by
        apply Fin.ext
        change (T.slot e).val = T.arity v - 1
        change (T.slot e).val + 1 = T.arity v at hlast
        omega
      have hG : inputGap (T.domain v) (T.slot e) = 1 := by
        have hLast : (T.slot e).val + 1 = T.arity v := hlast
        unfold inputGap nextGap
        rw [dite_eq_right (not_lt_of_ge (le_of_eq hLast.symm))]
      let S (f : Fin T.edges) : ℝ := if T.parent f = v ∧ T.lastInput f then
        (2 * oneNodeScale (q f)) * T.assembledWidth hT q f.succ /
          (1 + T.assembledWidth hT q f.succ) else 0
      have he : s * w = S e := by
        have hCond : T.parent e = v ∧ T.lastInput e := ⟨rfl, hlast⟩
        change s * w = if T.parent e = v ∧ T.lastInput e then
          (2 * oneNodeScale (q e)) * w / (1 + w) else 0
        rw [ite_eq_left hCond]
        change (2 * oneNodeScale (q e) * inputGap (T.domain v) (T.slot e) /
          (inputGap (T.domain v) (T.slot e) + w)) * w = _
        rw [hG]
        ring
      have hSum : S e ≤ ∑ f : Fin T.edges, S f := by
        apply Finset.single_le_sum _ (Finset.mem_univ e)
        intro f _
        unfold S
        split
        · have hf := assembledWidth_nonneg T hT q hq f.succ
          have hqf := scale_nonneg (hq f)
          positivity
        · exact le_rfl
      have hW : T.assembledWidth hT q v = z - a + ∑ f : Fin T.edges, S f := by
        rw [assembledWidth]
        simp only [dite_eq_ite]
        rfl
      have hX : T.edgeCoordinate hT q e x ≤ T.edgeAnchor e + s * w := by
        have hx' : x - T.firstFiniteCoordinate hT e.succ ≤ w := by linarith [hx.2]
        have H := mul_le_mul_of_nonneg_left hx' (edgeDilation_nonneg T hT q hq e)
        change T.edgeAnchor e + s * (x - T.firstFiniteCoordinate hT e.succ) ≤ T.edgeAnchor e + s * w
        linarith only [H]
      have hz : T.edgeAnchor e = z := congrArg (finiteCoordinate (T.domain v)) hslot
      change T.edgeCoordinate hT q e x ≤ a + T.assembledWidth hT q v
      rw [hW]
      linarith
    · have hlt : (T.slot e).val < (last (arity_pos hT v)).val := by
        have hSlot := (T.slot e).isLt
        change (T.slot e).val < T.arity v at hSlot
        change (T.slot e).val + 1 ≠ T.arity v at hlast
        change (T.slot e).val < T.arity v - 1
        omega
      exact (edgeCoordinate_lt_later T hT q hq e hx _ hlt).le.trans
        (finiteCoordinate_mem_subtreeInterval T hT q hq v _).2

namespace DownPath

variable {a w : Fin (T.edges + 1)}

theorem coordinate_mem_subtreeInterval (P : DownPath T a w) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) {x : ℝ} (hx : x ∈ T.subtreeInterval hT q w) :
    P.coordinate hT q x ∈ T.subtreeInterval hT q a := by
  induction P with
  | nil _ => exact hx
  | cons e he P ih =>
    exact he ▸ edgeCoordinate_mem_subtreeInterval T hT q hq e (ih hx)

end DownPath

end JainFirst.NativeInterface.V2.DomainTree

