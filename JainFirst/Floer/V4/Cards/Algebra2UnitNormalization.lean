module

public import JainFirst.AInfinityCohomology
import all JainFirst.AInfinityCohomology

/-!
# Normalizing invertible cohomological unit actions

An even endomorphism class whose left and right actions are bijective determines
an identity class. This criterion needs neither a strict unit model nor finite
dimensionality. It is useful after a finite filtration proves bijectivity of the
actions of a corrected diagonal cycle.
-/

public noncomputable section

open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

/-- A bijective even action admits an even preimage of an even endomorphism class. -/
theorem exists_even_preimage_of_unit_action (X : O) (e : C.HomCohomologyZero X X)
    (h : Function.Surjective (C.cohomologyComp X X X e.val)) :
    ∃ b : C.HomCohomologyZero X X, C.cohomologyComp X X X e.val b.val = e.val := by
  obtain ⟨a, ha⟩ := h e.val
  let G := C.cohomologyGrading X X
  have hg : TauCeti.LinearMap.IsHomogeneous (C.cohomologyComp X X X e.val)
      G.piece G.piece (0 : ZMod 2) := by
    apply TauCeti.LinearMap.isHomogeneous_def.mpr
    intro p x hx
    simpa only [zero_add, add_zero] using C.cohomologyComp_mem_grade e.property hx
  refine ⟨DirectSum.decompose G.piece a 0, ?_⟩
  rw [hg.map_decompose 0 a, add_zero, ha]
  exact DirectSum.decompose_of_mem_same G.piece e.property

/-- Bijective left and right actions give an actual cohomological identity at one object.
The two resulting laws apply to every object, without requiring units there first. -/
theorem exists_cohomologicalUnitAt_of_bijective_actions (X : O)
    (e : C.HomCohomologyZero X X)
    (hleft : ∀ Y, Function.Bijective (C.cohomologyComp X X Y e.val))
    (hright : ∀ Y, Function.Bijective ((C.cohomologyComp Y X X).flip e.val)) :
    ∃ b : C.Cycles X X, (b : Q.hom X X) ∈ (Q.grading X X).piece 0 ∧
      (∀ (Y : O) (f : C.Cycles X Y),
        C.m.comp X X Y b f - (f : Q.hom X Y) ∈ LinearMap.range (C.m.differential X Y)) ∧
      (∀ (Y : O) (f : C.Cycles Y X),
        C.m.comp Y X X f b - (f : Q.hom Y X) ∈ LinearMap.range (C.m.differential Y X)) := by
  obtain ⟨b, hb⟩ := exists_even_preimage_of_unit_action C X e (hleft X).surjective
  have hbe : C.cohomologyComp X X X b.val e.val = e.val := by
    apply (hleft X).injective
    rw [← C.cohomologyComp_assoc, hb]
  have hbl (Y : O) (f : C.HomCohomology X Y) :
      C.cohomologyComp X X Y b.val f = f := by
    apply (hleft Y).injective
    rw [← C.cohomologyComp_assoc, hb]
  have hbr (Y : O) (f : C.HomCohomology Y X) :
      C.cohomologyComp Y X X f b.val = f := by
    apply (hright Y).injective
    change C.cohomologyComp Y X X (C.cohomologyComp Y X X f b.val) e.val =
      C.cohomologyComp Y X X f e.val
    rw [C.cohomologyComp_assoc, hbe]
  obtain ⟨z, hz, hzb⟩ := C.mem_cohomologyGrading_iff.mp b.property
  refine ⟨z, hz, ?_, ?_⟩
  · intro Y f
    rw [← AInfinityCategory.coe_cyclesComp, ← C.cohomologyClass_eq_iff,
      ← C.cohomologyComp_class, hzb]
    exact hbl Y _
  · intro Y f
    rw [← AInfinityCategory.coe_cyclesComp, ← C.cohomologyClass_eq_iff,
      ← C.cohomologyComp_class, hzb]
    exact hbr Y _

/-- Normalize even classes with bijective actions into cohomological unit representatives.
All identities are proved by associativity and injectivity on cohomology. -/
def cohomologicalUnitsOfBijectiveActions (e : ∀ X, C.HomCohomologyZero X X)
    (hleft : ∀ X Y, Function.Bijective (C.cohomologyComp X X Y (e X).val))
    (hright : ∀ X Y, Function.Bijective ((C.cohomologyComp X Y Y).flip (e Y).val)) :
    C.CohomologicalUnits where
  cycle X := Classical.choose
    (exists_cohomologicalUnitAt_of_bijective_actions C X (e X) (hleft X) (fun Y ↦ hright Y X))
  even X := (Classical.choose_spec
    (exists_cohomologicalUnitAt_of_bijective_actions C X (e X) (hleft X)
      (fun Y ↦ hright Y X))).1
  left X Y f := (Classical.choose_spec
    (exists_cohomologicalUnitAt_of_bijective_actions C X (e X) (hleft X)
      (fun Z ↦ hright Z X))).2.1 Y f
  right X Y f := (Classical.choose_spec
    (exists_cohomologicalUnitAt_of_bijective_actions C Y (e Y) (hleft Y)
      (fun Z ↦ hright Z Y))).2.2 X f

/-- Two unit-action defects on one closed odd edge have an even correction. Only the
two endpoint cycles and their actions on this edge are needed. -/
theorem exists_even_correction_of_unit_defects {X Y : O}
    (eX : C.Cycles X X) (eY : C.Cycles Y Y)
    (heX : (eX : Q.hom X X) ∈ (Q.grading X X).piece 0)
    (heY : (eY : Q.hom Y Y) ∈ (Q.grading Y Y).piece 0)
    (f : C.Cycles X Y) (hf : (f : Q.hom X Y) ∈ (Q.grading X Y).piece 1)
    (hleft : C.m.comp X X Y eX f - (f : Q.hom X Y) ∈
      LinearMap.range (C.m.differential X Y))
    (hright : C.m.comp X Y Y f eY - (f : Q.hom X Y) ∈
      LinearMap.range (C.m.differential X Y)) :
    ∃ h : Q.hom X Y, h ∈ (Q.grading X Y).piece 0 ∧
      C.m.differential X Y h =
        C.m.comp X X Y eX f + C.m.comp X Y Y f eY := by
  let a := C.m.comp X X Y eX f + C.m.comp X Y Y f eY
  have ha : a ∈ (Q.grading X Y).piece 1 :=
    Submodule.add_mem _
      (by simpa only [zero_add] using C.comp_mem_grade X X Y heX hf)
      (by simpa only [add_zero] using C.comp_mem_grade X Y Y hf heY)
  have hb : a ∈ LinearMap.range (C.m.differential X Y) := by
    have h := Submodule.add_mem _ hleft hright
    have htwo : (f : Q.hom X Y) + f = 0 := by
      rw [← two_smul K (f : Q.hom X Y), CharTwo.two_eq_zero, zero_smul]
    convert h using 1
    dsimp [a]
    rw [sub_add_sub_comm, htwo, sub_zero]
  obtain ⟨b, hb⟩ := hb
  refine ⟨DirectSum.decompose (Q.grading X Y).piece b 0,
    (DirectSum.decompose (Q.grading X Y).piece b 0).property, ?_⟩
  rw [(C.differential_isHomogeneous X Y).map_decompose, hb, zero_add,
    DirectSum.decompose_of_mem_same _ ha]

/-- The first off-diagonal unit defect is a boundary with an even primitive.
This is the correction required when extending two unit cycles across a closed odd edge. -/
theorem exists_even_unit_correction (U : C.CohomologicalUnits) {X Y : O}
    (f : C.Cycles X Y) (hf : (f : Q.hom X Y) ∈ (Q.grading X Y).piece 1) :
    ∃ h : Q.hom X Y, h ∈ (Q.grading X Y).piece 0 ∧
      C.m.differential X Y h =
        C.m.comp X X Y (U.cycle X) f + C.m.comp X Y Y f (U.cycle Y) :=
  exists_even_correction_of_unit_defects C (U.cycle X) (U.cycle Y) (U.even X) (U.even Y)
    f hf (U.left X Y f) (U.right X Y f)

end JainFirst.Floer.V4
