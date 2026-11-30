module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.Floer.StableDiscs

/-! The actual ordered two-marked stable source at a variable attaching point. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Classical ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryBoundaryTree (EdgeFlag edgeVertex)
open FirstUnaryStableTree (Component NativeTree)
open FirstUnaryMarkCollision FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def seamRoot (q : TrineLevel) : TrineDisc := by
  refine ⟨⟨fun _ ↦ q.val, contMDiffOn_const, fun _ _ ↦ q.property⟩, ?_⟩
  intro w hw
  change mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ q.val) w Complex.I =
    triangleProductStructure q.val (mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ q.val) w (1 : ℂ))
  simp

private abbrev seamLeaf (q : TrineLevel) (i : Fin 3) : TrineDisc := (triangleNormalizedDisc i q).map

private def seamComponent (q : TrineLevel) (i : Fin 3) : Fin 2 → Component :=
  ![.disc (seamRoot q), .disc (seamLeaf q i)]

private def seamFlag (q : TrineLevel) (i : Fin 3) (upper : Bool) (e : EdgeFlag 1) :
    (seamComponent q i (edgeVertex (fun _ ↦ 0) e)).source := by
  cases e with
  | inl j => exact discSourceAt _ (rootMark upper (nodeSlot upper).succ)
  | inr j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact discSourceAt _ triangleFirstMark

private def seamTree (q : TrineLevel) (i : Fin 3) (upper : Bool) : NativeTree where
  nodes := 1
  component := seamComponent q i
  parent := fun _ ↦ 0
  parent_lt := fun _ ↦ Fin.succ_pos _
  flag := seamFlag q i upper
  distinct := by
    intro e f he _
    rcases e with a | a <;> rcases f with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact (Fin.succ_ne_zero _ he.symm).elim
    · exact (Fin.succ_ne_zero _ he).elim
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  boundary_iff := by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact iff_of_true (discBoundaryAt _ (rootMark upper (nodeSlot upper).succ)).property
      (discBoundaryAt _ triangleFirstMark).property
  disc_attaches_at_boundary := by
    intro j _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (discBoundaryAt _ triangleFirstMark).property
  sphere_attaches_at_infty := by
    intro j h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (Set.nonempty_iff_ne_empty.1
      ⟨_, (discBoundaryAt (seamLeaf q i) triangleFirstMark).property⟩ h).elim
  node_eq := by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (congrArg Subtype.val (triangleNormalizedDisc_evaluation i q)).symm
  root_disc := ⟨_, (discBoundaryAt (seamRoot q) (rootMark upper 0)).property⟩
  markedVertex := 0
  mark := discBoundaryAt _ (rootMark upper 0)
  mark_distinct := by
    intro e he
    cases e with
    | inl j =>
      intro h
      exact Fin.succ_ne_zero _ (rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h)))
    | inr j => exact (Fin.succ_ne_zero _ he).elim

private theorem seamLeaf_nonconstant (q : TrineLevel) (i : Fin 3) : (seamLeaf q i).val.Nonconstant := by
  by_contra hn
  have hz := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant (seamLeaf q i).val hn
  have h := congrArg trineRelativeMaslov ((triangleNormalizedDisc i q).class_eq.symm.trans hz)
  rw [trineRelativeMaslov_diagonalBasis, map_zero] at h
  exact (by norm_num : (2 : ℤ) ≠ 0) h

/-- The actual stable two-marked disc at a finite neck's zero-length seam.
The normalized one-marked leaf and the trivalent ghost retain their physical node. -/
def sharedSeamDisc (q : TrineLevel) (i : Fin 3) (upper : Bool) : TwoMarkedStableDisc where
  tree := seamTree q i upper
  secondVertex := 0
  secondMark := discBoundaryAt _ (rootMark upper (nodeSlot upper).rev.succ)
  second_distinct_flags := by
    intro e he
    cases e with
    | inl j =>
      intro h
      have hh := rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h))
      have hc := Fin.succ_injective _ hh
      cases upper <;> exact (by decide : ¬ _ = _) hc
    | inr j => exact (Fin.succ_ne_zero _ he).elim
  marks_distinct := by
    intro _ h
    exact Fin.succ_ne_zero _ (rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h))).symm
  stable := by
    intro v h
    fin_cases v
    · change 3 ≤ (1 + 1) + ∑ e : EdgeFlag 1,
        if edgeVertex (fun _ ↦ 0) e = (0 : Fin 2) then
          if (seamComponent q i 0).boundary.Nonempty ∧
            (seamFlag q i upper e : OnePoint ℂ) ∉ (seamComponent q i 0).boundary then 2 else 1
        else 0
      have hflag : (seamFlag q i upper (.inl (0 : Fin 1)) : OnePoint ℂ) ∈ (seamComponent q i 0).boundary :=
        (discBoundaryAt _ (rootMark upper (nodeSlot upper).succ)).property
      have hl : edgeVertex (fun _ ↦ 0) (.inl (0 : Fin 1)) = (0 : Fin 2) := rfl
      have hr : edgeVertex (fun _ ↦ 0) (.inr (0 : Fin 1)) ≠ (0 : Fin 2) := by
        change (1 : Fin 2) ≠ 0
        decide
      have hb : ¬ ((seamComponent q i 0).boundary.Nonempty ∧
          (seamFlag q i upper (.inl (0 : Fin 1)) : OnePoint ℂ) ∉ (seamComponent q i 0).boundary) :=
        fun h ↦ h.2 hflag
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [ite_eq_left hl, ite_eq_right hr, ite_eq_right hb]
      decide
    · obtain ⟨x, hx⟩ := h
      obtain ⟨a, b, hab⟩ := seamLeaf_nonconstant q i
      exact (hab ((hx (a.val : OnePoint ℂ) ⟨a.val, a.property, rfl⟩).trans
        (hx (b.val : OnePoint ℂ) ⟨b.val, b.property, rfl⟩).symm)).elim

theorem sharedSeamDisc_eval (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc q i upper).tree.eval = q ∧ (sharedSeamDisc q i upper).evalSecond = q :=
  ⟨rfl, rfl⟩

theorem sharedSeamDisc_leaf (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc q i upper).tree.component 1 = .disc (triangleNormalizedDisc i q).map := by
  rfl

theorem sharedSeamDisc_class (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc q i upper).tree.relClass = trineDiagonalBasis i := by
  have hRoot : (seamRoot q).val.relClass = 0 := by
    apply Floer.V4.disc_relClass_eq_zero_of_not_nonconstant
    rintro ⟨_, _, h⟩
    exact h rfl
  rw [MarkedDiscTree.relClass]
  change (∑ v : Fin 2, (seamComponent q i v).relClass) = _
  rw [Fin.sum_univ_two]
  change (seamRoot q).val.relClass + (seamLeaf q i).val.relClass = _
  rw [hRoot, zero_add, (triangleNormalizedDisc i q).class_eq]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
