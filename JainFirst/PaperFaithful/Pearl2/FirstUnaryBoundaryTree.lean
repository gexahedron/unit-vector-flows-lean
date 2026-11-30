module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.Floer.Disc

/-!
# No constant ghosts in a boundary-only stable first-entry tree

Every vertex is an actual trine holomorphic disc. The two outer flags are
attached to the fixed sheared gradient rays from the minimum and to index one.
There are no sphere components or interior marks in this carrier. Constant
disc components are permitted subject to the usual boundary stability bound.
At total Maslov index two the actual outer evaluations and the flag count
exclude every extra component.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryTree

open FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false

abbrev EdgeFlag (n : ℕ) := Fin n ⊕ Fin n

@[expose] def edgeVertex {n : ℕ} (parent : Fin n → Fin (n + 1)) : EdgeFlag n → Fin (n + 1) :=
  Sum.elim parent Fin.succ

@[expose] def flagCount {A V : Type} [Fintype A] [DecidableEq V] (f : A → V) (v : V) : ℕ :=
  ∑ a, if f a = v then 1 else 0

private theorem sum_flagCount {A V : Type} [Fintype A] [Fintype V] [DecidableEq V] (f : A → V) :
    ∑ v, flagCount f v = Fintype.card A := by
  unfold flagCount
  rw [Finset.sum_comm]
  simp

private theorem one_le_flagCount {A V : Type} [Fintype A] [DecidableEq V] {f : A → V} {v : V}
    (a : A) (ha : f a = v) : 1 ≤ flagCount f v := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun b ↦ if f b = v then (1 : ℕ) else 0) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ a)
  simpa only [ha, ite_true, flagCount] using h

/-- A stable connected tree of actual discs with only boundary nodes and exactly two outer
marks. The two outer marks have the literal incoming and outgoing gradient rays. -/
structure Tree (n : ℕ) where
  disc : Fin (n + 1) → TrineDisc
  parent : Fin n → Fin (n + 1)
  parent_lt : ∀ j, parent j < j.succ
  flag : EdgeFlag n → discBoundary
  flagDistinct : ∀ e f, edgeVertex parent e = edgeVertex parent f → flag e = flag f → e = f
  node_eq : ∀ j, (disc (parent j)).val.eval (flag (.inl j)) =
    (disc j.succ).val.eval (flag (.inr j))
  markedVertex : Fin 2 → Fin (n + 1)
  mark : Fin 2 → discBoundary
  marksDistinct : ∀ a b, markedVertex a = markedVertex b → mark a = mark b → a = b
  markFlagDistinct : ∀ a e, markedVertex a = edgeVertex parent e → mark a ≠ flag e
  ghostStable : ∀ v, ¬ (disc v).val.Nonconstant →
    3 ≤ flagCount (edgeVertex parent) v + flagCount markedVertex v
  output : BackwardEdge trineShearMorseField ((disc (markedVertex 0)).val.eval (mark 0))
    (trineShearMorsePoint 0)
  input : ForwardEdge trineShearMorseField ((disc (markedVertex 1)).val.eval (mark 1))
    (trineShearMorsePoint 1)

namespace Tree

variable {n : ℕ}

@[expose] def relClass (u : Tree n) : IntegralTrineRelativeSecondHomology :=
  ∑ v, (u.disc v).val.relClass

@[expose] def eval (u : Tree n) (m : Fin 2) : TrineLevel :=
  (u.disc (u.markedVertex m)).val.eval (u.mark m)

@[expose] def specialCount (u : Tree n) (v : Fin (n + 1)) : ℕ :=
  flagCount (edgeVertex u.parent) v + flagCount u.markedVertex v

private theorem sum_specialCount (u : Tree n) : ∑ v, u.specialCount v = 2 * n + 2 := by
  simp only [specialCount, Finset.sum_add_distrib, sum_flagCount, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem one_le_edgeFlags (u : Tree n) (hn : 0 < n) (v : Fin (n + 1)) :
    1 ≤ flagCount (edgeVertex u.parent) v := by
  refine Fin.cases ?_ (fun j ↦ one_le_flagCount (Sum.inr j) rfl) v
  let j : Fin n := ⟨0, hn⟩
  have hp : u.parent j = 0 := by
    apply Fin.ext
    have ht : (u.parent j).val < 1 := u.parent_lt j
    simpa only [Fin.val_zero] using Nat.lt_one_iff.mp ht
  exact one_le_flagCount (Sum.inl j) hp

private theorem total_lower (u : Tree n) (live : Fin (n + 1))
    (hghost : ∀ v, v ≠ live → 3 ≤ u.specialCount v) (c : ℕ) (hc : c ≤ u.specialCount live) :
    3 * n + c ≤ 2 * n + 2 := by
  classical
  let f (v : Fin (n + 1)) : ℕ := if v = live then c else 3
  have hle : (∑ v, f v) ≤ ∑ v, u.specialCount v := by
    apply Finset.sum_le_sum
    intro v _
    rcases eq_or_ne v live with rfl | hne
    · simpa only [f, ite_true] using hc
    · simpa only [f, hne, ite_false] using hghost v hne
  have hsub : (∑ v ∈ (Finset.univ : Finset (Fin (n + 1))).erase live, f v) = 3 * n := by
    calc
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin (n + 1))).erase live, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [f, Finset.ne_of_mem_erase hv, ite_false]
      _ = 3 * n := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ live)]
        simp [Nat.mul_comm]
  have hsum := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ live)
  rw [hsub, show f live = c by simp [f]] at hsum
  rwa [← hsum, u.sum_specialCount] at hle

/-- The two outer marks evaluate to distinct trine points. The first is at the minimum,
whose complete constant orbit cannot tend to the distinct index-one critical point. -/
theorem outer_evaluations_ne (u : Tree n) : u.eval 0 ≠ u.eval 1 := by
  have hu : u.eval 0 ∈ trineShearMorseField_adapted.flow.unstableSet (trineShearMorsePoint 0) :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic u.output (Iic_mem_atBot 0))
  have hs : u.eval 1 ∈ trineShearMorseField_adapted.flow.stableSet (trineShearMorsePoint 1) :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici u.input (Ici_mem_atTop 0))
  rw [unstableSet_minimum, mem_singleton_iff] at hu
  intro h
  rw [← h, hu] at hs
  have hstay : trineShearMorsePoint 0 ∈ trineShearMorseField_adapted.flow.stableSet
      (trineShearMorsePoint 0) :=
    Flow.self_mem_stableSet_iff.2 (fun t ↦ trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t)
  have hpoints : trineShearMorsePoint 0 ≠ trineShearMorsePoint 1 := by
    intro he
    have hp := congrArg trineShearCoordinates he
    rw [trineShearCoordinates_point, trineShearCoordinates_point] at hp
    exact projective_coordinateLine_ne (by decide : (0 : Fin 4) ≠ 1) hp
  exact Set.disjoint_left.mp (Flow.disjoint_stableSet hpoints) hstay hs

private theorem fin_two_other_eq (a b k : Fin 2) (ha : a ≠ k) (hb : b ≠ k) : a = b := by
  apply Fin.ext
  have ha' : a.val ≠ k.val := fun h ↦ ha (Fin.ext h)
  have hb' : b.val ≠ k.val := fun h ↦ hb (Fin.ext h)
  omega

/-- Stability and the actual two gradient ends exclude constant bubbles at Maslov index two
on this boundary-only two-marked carrier. -/
theorem nodes_eq_zero (u : Tree n) (hμ : trineRelativeMaslov u.relClass = 2) : n = 0 := by
  obtain ⟨live, _, _, _, hconst⟩ := triangleDiscFamily_maslovTwo_unique_nonconstant u.disc hμ
  have hghost (v : Fin (n + 1)) (hv : v ≠ live) : 3 ≤ u.specialCount v :=
    u.ghostStable v (hconst v hv)
  by_contra hn
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hle := u.one_le_edgeFlags hn' live
  have hdeg : 1 ≤ u.specialCount live := hle.trans (Nat.le_add_right _ _)
  have hbound := u.total_lower live hghost 1 hdeg
  have hn1 : n = 1 := by omega
  subst n
  have hoff (m : Fin 2) : u.markedVertex m ≠ live := by
    intro hm
    have hm' := one_le_flagCount m hm
    have h2 : 2 ≤ u.specialCount live := Nat.add_le_add hle hm'
    have h := u.total_lower live hghost 2 h2
    omega
  have he := fin_two_other_eq (u.markedVertex 0) (u.markedVertex 1) live (hoff 0) (hoff 1)
  apply u.outer_evaluations_ne
  apply Subtype.ext
  change (u.disc (u.markedVertex 0)).val (u.mark 0) = (u.disc (u.markedVertex 1)).val (u.mark 1)
  rw [← he]
  by_contra hne
  exact hconst (u.markedVertex 0) (hoff 0)
    ⟨⟨(u.mark 0).val, Metric.sphere_subset_closedBall (u.mark 0).property⟩,
      ⟨(u.mark 1).val, Metric.sphere_subset_closedBall (u.mark 1).property⟩, hne⟩

private def oneDiscRaw (u : Tree 0) : Raw u.relClass := by
  let e : Fin 2 ↪ discBoundary :=
    ⟨u.mark, fun a b h ↦ u.marksDistinct a b (Subsingleton.elim (α := Fin 1) _ _) h⟩
  let d : TwoMarkedDisc u.relClass := ⟨u.disc 0, by
    change _ = ∑ j : Fin 1, (u.disc j).val.relClass
    rw [Fin.sum_univ_one], e⟩
  have he (m : Fin 2) : markedEval d m = u.eval m := by
    have h : u.markedVertex m = 0 := Subsingleton.elim (α := Fin 1) _ _
    change (u.disc 0).val.eval (u.mark m) = (u.disc (u.markedVertex m)).val.eval (u.mark m)
    rw [h]
  exact ⟨d, (he 0).symm ▸ u.output, (he 1).symm ▸ u.input⟩

/-- The whole surviving disc with both distinct actual marks and the original two rays. -/
def recoverRaw (u : Tree n) (hμ : trineRelativeMaslov u.relClass = 2) : Raw u.relClass := by
  have hn := u.nodes_eq_zero hμ
  subst n
  exact u.oneDiscRaw

end Tree

end JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryTree
