module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.Floer.StableDiscs

/-! The actual top-based stable collision tree retains both ordered exterior marks. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryBoundaryTree (EdgeFlag edgeVertex)
open FirstUnaryStableTree (Component NativeTree)
open FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryStrings HighUnary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private def ghostDisc : TrineDisc := by
  refine ⟨⟨fun _ ↦ (p₃).val, contMDiffOn_const, fun _ _ ↦ (p₃).property⟩, ?_⟩
  intro w hw
  change mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ (p₃).val) w Complex.I =
    triangleProductStructure (p₃).val
      (mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ (p₃).val) w (1 : ℂ))
  simp

private theorem ghostDisc_class : ghostDisc.val.relClass = 0 := by
  apply Floer.V4.disc_relClass_eq_zero_of_not_nonconstant
  rintro ⟨_, _, h⟩
  exact h rfl

private def topComponent (i : Fin 3) : Fin 2 → Component :=
  ![.disc ghostDisc, .disc (topCollisionDisc i).map]

private def topFlag (i : Fin 3) (e : EdgeFlag 1) :
    (topComponent i (edgeVertex (fun _ ↦ 0) e)).source := by
  cases e with
  | inl j => exact discSourceAt ghostDisc triangleFirstMark
  | inr j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact discSourceAt (topCollisionDisc i).map triangleFirstMark

private theorem topLeaf_eval (i : Fin 3) : (topCollisionDisc i).map.val.eval triangleFirstMark = p₃ := by
  have hm : (topCollisionDisc i).mark 0 = triangleFirstMark :=
    Subtype.ext ((triangleRotatedReference_mark i (basedRotation i p₃)).trans firstMark_value.symm)
  rw [← hm, topCollisionDisc_eval]

private theorem ghostInput_not_one (upper : Bool) : ghostInputPosition upper ≠ triangleFirstMark := by
  intro h
  have he := congrArg (fun z : discBoundary ↦ (z : ℂ).re) h
  cases upper <;> norm_num [ghostInputPosition, firstMark_value] at he

private theorem ghostInput_not_negOne (upper : Bool) : ghostInputPosition upper ≠ negOne := by
  intro h
  have he := congrArg (fun z : discBoundary ↦ (z : ℂ).re) h
  cases upper <;> norm_num [ghostInputPosition, negOne] at he

private def topCollisionTree (i : Fin 3) (upper : Bool) : NativeTree where
  nodes := 1
  component := topComponent i
  parent := fun _ ↦ 0
  parent_lt := fun _ ↦ Fin.succ_pos _
  flag := topFlag i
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
    exact iff_of_true (discBoundaryAt ghostDisc triangleFirstMark).property
      (discBoundaryAt (topCollisionDisc i).map triangleFirstMark).property
  disc_attaches_at_boundary := by
    intro j _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (discBoundaryAt (topCollisionDisc i).map triangleFirstMark).property
  sphere_attaches_at_infty := by
    intro j h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (Set.nonempty_iff_ne_empty.1
      ⟨_, (discBoundaryAt (topCollisionDisc i).map triangleFirstMark).property⟩ h).elim
  node_eq := by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (congrArg Subtype.val (topLeaf_eval i)).symm
  root_disc := ⟨_, (discBoundaryAt ghostDisc (ghostInputPosition upper)).property⟩
  markedVertex := 0
  mark := discBoundaryAt ghostDisc (ghostInputPosition upper)
  mark_distinct := by
    intro e he h
    cases e with
    | inl j => exact ghostInput_not_one upper (Subtype.ext (OnePoint.coe_injective h.symm))
    | inr j => exact Fin.succ_ne_zero _ he

private theorem topLeaf_nonconstant (i : Fin 3) : (topCollisionDisc i).map.val.Nonconstant := by
  by_contra hn
  have hz := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant _ hn
  have he := congrArg trineRelativeMaslov ((topCollisionDisc i).class_eq.symm.trans hz)
  rw [trineRelativeMaslov_diagonalBasis, map_zero] at he
  norm_num at he

/-- The ghost carries the two ordered external marks and one nodal flag.
The positive leaf is the actual normalized top-based one-marked map. -/
def topCollisionTarget (i : Fin 3) (upper : Bool) : TwoMarkedStableDisc where
  tree := topCollisionTree i upper
  secondVertex := 0
  secondMark := discBoundaryAt ghostDisc negOne
  second_distinct_flags := by
    intro e he h
    cases e with
    | inl j =>
      have hr := congrArg Complex.re (OnePoint.coe_injective h)
      change (triangleFirstMark : ℂ).re = (negOne : ℂ).re at hr
      norm_num [firstMark_value, negOne] at hr
    | inr j => exact Fin.succ_ne_zero _ he
  marks_distinct := by
    intro _ h
    exact ghostInput_not_negOne upper (Subtype.ext (OnePoint.coe_injective h))
  stable := by
    intro v h
    fin_cases v
    · change 3 ≤ (1 + 1) + ∑ e : EdgeFlag 1,
        if edgeVertex (fun _ ↦ 0) e = (0 : Fin 2) then
          if (topComponent i 0).boundary.Nonempty ∧
            (topFlag i e : OnePoint ℂ) ∉ (topComponent i 0).boundary then 2 else 1
        else 0
      have hflag : (topFlag i (.inl (0 : Fin 1)) : OnePoint ℂ) ∈ (topComponent i 0).boundary :=
        (discBoundaryAt ghostDisc triangleFirstMark).property
      have hleft : edgeVertex (fun _ ↦ 0) (.inl (0 : Fin 1)) = (0 : Fin 2) := rfl
      have hright : edgeVertex (fun _ ↦ 0) (.inr (0 : Fin 1)) ≠ (0 : Fin 2) := by decide
      have hbound : ¬ ((topComponent i 0).boundary.Nonempty ∧
          (topFlag i (.inl (0 : Fin 1)) : OnePoint ℂ) ∉ (topComponent i 0).boundary) :=
        fun h ↦ h.2 hflag
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [ite_eq_left hleft, ite_eq_right hright, ite_eq_right hbound]
      decide
    · obtain ⟨x, hx⟩ := h
      obtain ⟨a, b, hab⟩ := topLeaf_nonconstant i
      exact (hab ((hx (a.val : OnePoint ℂ) ⟨a.val, a.property, rfl⟩).trans
        (hx (b.val : OnePoint ℂ) ⟨b.val, b.property, rfl⟩).symm)).elim

theorem topCollisionTarget_class (i : Fin 3) (upper : Bool) :
    (topCollisionTarget i upper).tree.relClass = trineDiagonalBasis i := by
  rw [MarkedDiscTree.relClass]
  change (∑ v : Fin 2, (topComponent i v).relClass) = _
  rw [Fin.sum_univ_two]
  change ghostDisc.val.relClass + (topCollisionDisc i).map.val.relClass = _
  rw [ghostDisc_class, zero_add, (topCollisionDisc i).class_eq]

theorem topCollisionTarget_eval (i : Fin 3) (upper : Bool) :
    (topCollisionTarget i upper).tree.eval = p₃ ∧ (topCollisionTarget i upper).evalSecond = p₃ := by
  unfold topCollisionTarget topCollisionTree
  exact ⟨rfl, rfl⟩

/-- This representative uses the fixed physical top-based map and keeps
the original moving output mark and fixed input mark. -/
def topMarkedRepresentative (i : Fin 3) (s : ℝ) :
    MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) where
  map := (topCollisionDisc i).map
  class_eq := (topCollisionDisc i).class_eq
  mark := (swapDisc (triangleTwoMarkedDisc i p₃ (phaseMark s))).mark

private theorem topClass_ne_zero (i : Fin 3) : trineDiagonalBasis i ≠ 0 := by
  intro he
  have h := congrArg trineRelativeMaslov he
  rw [trineRelativeMaslov_diagonalBasis, map_zero] at h
  norm_num at h

def topMarkedRepresentativeOrbit (i : Fin 3) (s : ℝ) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i, Quotient.mk _ (topMarkedRepresentative i s)⟩, topClass_ne_zero i⟩

theorem topMarkedRepresentative_orbit (i : Fin 3) (s : ℝ) :
    topMarkedRepresentativeOrbit i s = upperOrbit i s := by
  apply Subtype.ext
  unfold upperOrbit topMarkedRepresentativeOrbit
  apply congrArg (Sigma.mk (trineDiagonalBasis i))
  apply Quotient.sound
  exact ⟨DiscAutomorphism.refl, (normalizedDisc_eqOn_based i p₃).symm, fun _ ↦ rfl⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
