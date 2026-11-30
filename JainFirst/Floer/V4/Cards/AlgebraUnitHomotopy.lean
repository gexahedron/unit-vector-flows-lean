module

public import JainFirst.Floer.V4.Envelope
public import JainFirst.TorusSplitGenerationTransfer
import all JainFirst.Floer.V4.Envelope
import all JainFirst.AInfinityCohomology
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.TwistedTransportCategory

/-!
# Algebra of the unit homotopy

An even boundary has an odd primitive. Consequently the unit homotopy in the V4
interface can always be chosen odd. Its existence is independent of the representatives
of the cohomological units. Surjectivity on endomorphism cohomology is one sufficient
condition; none of these statements constructs the geometric mixed unit homotopy.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v u' v' w

variable {k : Type w} [CommRing k] [CharP k 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} k O}
  {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')

/-- Any primitive of an even cochain can be replaced by its odd component. -/
theorem exists_odd_primitive {X Y : O} {a : Q.hom X Y}
    (ha : a ∈ (Q.grading X Y).piece 0)
    (h : a ∈ LinearMap.range (C.m.differential X Y)) :
    ∃ b : Q.hom X Y, b ∈ (Q.grading X Y).piece 1 ∧ C.m.differential X Y b = a := by
  obtain ⟨b, hb⟩ := h
  refine ⟨DirectSum.decompose (Q.grading X Y).piece b 1,
    (DirectSum.decompose (Q.grading X Y).piece b 1).property, ?_⟩
  rw [(C.differential_isHomogeneous X Y).map_decompose, hb,
    show (1 + 1 : ZMod 2) = 0 by decide, DirectSum.decompose_of_mem_same _ ha]

/-- The unit homotopy can be required to have odd parity without strengthening the card. -/
theorem unitPreservingHomotopy_iff_odd (F : C.ParityFunctor D)
    (U : C.CohomologicalUnits) (V : D.CohomologicalUnits) :
    UnitPreservingHomotopy C D F U V ↔
      ∀ X, ∃ h : Q'.hom (F.obj X) (F.obj X),
        h ∈ (Q'.grading (F.obj X) (F.obj X)).piece 1 ∧
          D.m.differential _ _ h = F.component.first X X (U.cycle X).val -
            (V.cycle (F.obj X)).val := by
  constructor
  · intro h X
    apply exists_odd_primitive D
    · apply Submodule.sub_mem _ _ (V.even _)
      rw [FunctorComponents.first_apply]
      apply (by
        simpa only [Fin.sum_univ_one, Nat.cast_one, sub_self, add_zero] using
          F.degree (by decide : 0 < 1) ![X, X] (fun _ ↦ 0)
            (Fin.snoc (fun i ↦ i.elim0) (U.cycle X).val) (by
              intro i
              obtain rfl := Fin.fin_one_eq_zero i
              exact U.even X))
    · exact h X
  · intro h X
    obtain ⟨b, _, hb⟩ := h X
    exact ⟨b, hb⟩

/-- All choices of cohomological units represent the same endomorphism class. -/
theorem cohomologicalUnit_class_eq (U V : C.CohomologicalUnits) (X : O) :
    C.cohomologyClass X X (U.cycle X) = C.cohomologyClass X X (V.cycle X) := by
  have hl := (C.cohomologyClass_eq_iff X X
    (C.cyclesComp X X X (U.cycle X) (V.cycle X)) (V.cycle X)).mpr
      (by simpa only [coe_cyclesComp] using U.left X X (V.cycle X))
  have hr := (C.cohomologyClass_eq_iff X X
    (C.cyclesComp X X X (U.cycle X) (V.cycle X)) (U.cycle X)).mpr
      (by simpa only [coe_cyclesComp] using V.right X X (U.cycle X))
  exact hr.symm.trans hl

/-- Replacing either set of unit representatives leaves the unit-homotopy card unchanged. -/
theorem unitPreservingHomotopy_iff_of_units (F : C.ParityFunctor D)
    (U U' : C.CohomologicalUnits) (V V' : D.CohomologicalUnits) :
    UnitPreservingHomotopy C D F U V ↔ UnitPreservingHomotopy C D F U' V' := by
  rw [unitPreservingHomotopy_iff, unitPreservingHomotopy_iff]
  change (∀ X, F.cohomologyMap X X (C.cohomologyClass X X (U.cycle X)) =
    D.cohomologyClass _ _ (V.cycle (F.obj X))) ↔ _
  simp only [cohomologicalUnit_class_eq C U U', cohomologicalUnit_class_eq D V V']
  rfl

/-- A surjective endomorphism comparison supplies the unit homotopy algebraically. -/
theorem unitPreservingHomotopy_of_surjective (F : C.ParityFunctor D)
    (U : C.CohomologicalUnits) (V : D.CohomologicalUnits)
    (h : ∀ X, Function.Surjective (F.cohomologyMap X X)) :
    UnitPreservingHomotopy C D F U V :=
  (unitPreservingHomotopy_iff C D F U V).mpr
    (F.isCohomologicallyUnital_of_surjective U V h)

/-- Original Hom quasi-isomorphisms supply unit homotopies on the actual twisted functor,
provided cohomological units on both twisted categories have been supplied. -/
theorem twistedUnitPreservingHomotopy_of_quasiFullyFaithful (F : C.ParityFunctor D)
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits)
    (h : ∀ X Y, Function.Bijective (F.cohomologyMap X Y)) :
    UnitPreservingHomotopy (twistedCategory C) (twistedCategory D)
      (twistedFunctor C D F) U V :=
  (unitPreservingHomotopy_iff _ _ _ U V).mpr
    (twistedFunctor_isCohomologicallyUnital_of_quasiFullyFaithful F U V h)

end JainFirst.Floer.V4
