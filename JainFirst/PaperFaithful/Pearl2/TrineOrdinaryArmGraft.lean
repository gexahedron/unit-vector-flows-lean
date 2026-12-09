module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryArmSplit
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralSplitEquiv
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralGraft
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralSplitEquiv
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StableDiscs

/-! Graft the two actual Maslov-two bead representatives into a native
two-marked split source and identify its componentwise conformal quotient. -/

public noncomputable section

open Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open OrdinaryUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

private theorem armBead_eval_representative (b : Bead J) (i : Fin 2) :
    b.eval i = b.representative.map.val.eval (b.representative.mark i) := by
  unfold Bead.eval
  rw [← b.representative_eq]
  rfl

namespace ZeroTimeBeadPair

/-- Both actual ordered bead representatives can be kept verbatim in
the graft, with their physical exterior marks and their common node. -/
theorem exists_splitRepresentative (a : ZeroTimeBeadPair J) :
    ∃ s : OrderedArmSplit J, ∀ input,
      s.disc input = (a.bead input).representative.map ∧
      s.marks input = (a.bead input).representative.mark := by
  let u := (a.bead false).representative
  let v := (a.bead true).representative
  let p := u.mark 1
  let q := v.mark 0
  let e := u.mark 0
  have hne : p ≠ e := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (u.mark.injective h)
  have hnode : u.map.val.eval p = v.map.val.eval q := by
    rw [← armBead_eval_representative (a.bead false) 1,
      ← armBead_eval_representative (a.bead true) 0]
    exact a.attach
  let T := pairTree u.map v.map p q e hne hnode
  let m (i : Bool) : TreeMark T :=
    if i then pairMark u.map v.map p q e hne hnode 1 (v.mark 1)
    else pairMark u.map v.map p q e hne hnode 0 e
  refine ⟨{
    tree := T
    nodes_one := rfl
    edge := ⟨0, by change 0 < 1; decide⟩
    outputChild := false
    disc := fun i ↦ (a.bead i).representative.map
    component_eq := ?_
    exterior := m
    output_mark := rfl
    exterior_vertex := ?_
    marks := fun i ↦ (a.bead i).representative.mark
    mark_exterior := ?_
    mark_node := ?_
    stable := ?_
    maslov_four := ?_ }, fun _ ↦ ⟨rfl, rfl⟩⟩
  · intro i
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · intro i w hw hconstant
    have hi : i = 0 ∨ i = 1 := by
      by_contra! h
      have h₀ : i.val ≠ 0 := fun hh ↦ h.1 (Fin.ext hh)
      have h₁ : i.val ≠ 1 := fun hh ↦ h.2 (Fin.ext hh)
      have hb := i.isLt
      change i.val < 2 at hb
      omega
    rcases hi with rfl | rfl
    · have he : StableDiscComponent.disc u.map = .disc w := hw
      exact (hconstant (StableDiscComponent.disc.inj he ▸
        (a.bead false).representative_nonconstant)).elim
    · have he : StableDiscComponent.disc v.map = .disc w := hw
      exact (hconstant (StableDiscComponent.disc.inj he ▸
        (a.bead true).representative_nonconstant)).elim
  · change trineRelativeMaslov (∑ i : Fin 2, (pairComponent u.map v.map i).relClass) = 4
    rw [Fin.sum_univ_two]
    change trineRelativeMaslov (u.map.val.relClass + v.map.val.relClass) = 4
    rw [map_add, u.class_eq, v.class_eq, a.maslov_two false, a.maslov_two true]
    rfl

private theorem ext_bead {a b : ZeroTimeBeadPair J} (hab : a.bead = b.bead) : a = b := by
  cases a
  cases b
  cases hab
  rfl

/-- Cutting the constructed native graft recovers the same two marked
ordinary orbits and their exact incidence. -/
theorem exists_split_toZeroTime_eq (hJ : trineProductForm.Tames J) (a : ZeroTimeBeadPair J) :
    ∃ s : OrderedArmSplit J, s.toZeroTime hJ = a := by
  obtain ⟨s, hs⟩ := a.exists_splitRepresentative
  use s
  apply ext_bead
  funext i
  apply beadClassOrbit_injective
  change orderedOrbit (s.disc i) (s.marks i) = beadClassOrbit (a.bead i)
  rw [(hs i).1, (hs i).2, orderedOrbit_eq_classOrbit]
  unfold classOrbit beadClassOrbit
  rw [(a.bead i).representative_eq]

end ZeroTimeBeadPair

namespace OrderedArmSplit

/-- The two original ordered components are independently reparametrized
on the full closed disc, including each original exterior mark and node. -/
@[expose] def Same (s t : OrderedArmSplit J) : Prop :=
  ∀ input, SameOrderedDisc (s.marked input) (t.marked input)

theorem same_iff_toZeroTime_eq (hJ : trineProductForm.Tames J) (s t : OrderedArmSplit J) :
    s.Same t ↔ s.toZeroTime hJ = t.toZeroTime hJ := by
  constructor
  · intro h
    apply ZeroTimeBeadPair.ext_bead
    funext i
    apply beadClassOrbit_injective
    exact (sameOrderedDisc_iff_classOrbit_eq _ _).mp (h i)
  · intro h i
    apply (sameOrderedDisc_iff_classOrbit_eq _ _).mpr
    exact congrArg (fun a : ZeroTimeBeadPair J ↦ beadClassOrbit (a.bead i)) h

/-- The genuine geometric quotient of the ordered arm split. -/
def setoid (J : SmoothAlmostComplexStructure triangleModel TrineProduct) :
    Setoid (OrderedArmSplit J) where
  r := Same
  iseqv := by
    refine ⟨fun _ i ↦ ?_, fun h i ↦ ?_, fun hab hbc i ↦ ?_⟩
    · exact (sameOrderedDisc_iff_classOrbit_eq _ _).mpr rfl
    · exact (sameOrderedDisc_iff_classOrbit_eq _ _).mpr
        ((sameOrderedDisc_iff_classOrbit_eq _ _).mp (h i)).symm
    · exact (sameOrderedDisc_iff_classOrbit_eq _ _).mpr
        (((sameOrderedDisc_iff_classOrbit_eq _ _).mp (hab i)).trans
          ((sameOrderedDisc_iff_classOrbit_eq _ _).mp (hbc i)))

/-- The actual two-marked boundary split and the actual internal
zero-time configuration have the same geometrical carrier. -/
def zeroTimeEquiv (hJ : trineProductForm.Tames J) :
    Quotient (setoid J) ≃ ZeroTimeBeadPair J :=
  Equiv.ofBijective
    (Quotient.lift (fun s ↦ s.toZeroTime hJ) fun s t h ↦ (same_iff_toZeroTime_eq hJ s t).mp h)
    ⟨by
      intro u v
      refine Quotient.inductionOn₂ u v fun s t h ↦ ?_
      exact Quotient.sound ((same_iff_toZeroTime_eq hJ s t).mpr h),
      fun a ↦ by
        obtain ⟨s, hs⟩ := a.exists_split_toZeroTime_eq hJ
        exact ⟨Quotient.mk _ s, hs⟩⟩

theorem zeroTimeEquiv_mk (hJ : trineProductForm.Tames J) (s : OrderedArmSplit J) :
    zeroTimeEquiv hJ (Quotient.mk _ s) = s.toZeroTime hJ := by
  unfold zeroTimeEquiv
  rfl

end OrderedArmSplit

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
