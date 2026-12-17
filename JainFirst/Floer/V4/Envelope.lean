module

public import JainFirst.Floer.V3.Envelope
import all JainFirst.Floer.V3.Envelope
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology
import all JainFirst.TwistedTransportCategory
import all JainFirst.TwistedComplexHom

/-!
# Unit preservation up to homotopy in the intrinsic envelope

A unit cycle is preserved when its image differs from the target unit by the differential
of a cochain. For matrix factorizations this differential is `dh + hd`, hence this asks
for a homotopy of matrix-factorization maps. It does not ask for equality of the maps.
The condition is equivalent to the cohomological condition used by the proved V3 envelope
comparison. Generation still takes place in the intrinsic Karoubi envelope of twisted C.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v u' v' w

variable {k : Type w} {O : Type u} {O' : Type u'} [CommRing k] [CharP k 2]
  {Q : ParityLinearQuiver.{u, v, w} k O}
  {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')

/-- Unit cycles agree up to the Hom differential, not as cochains. -/
def UnitPreservingHomotopy (F : C.ParityFunctor D)
    (U : C.CohomologicalUnits) (V : D.CohomologicalUnits) : Prop :=
  ∀ X, ∃ h : Q'.hom (F.obj X) (F.obj X),
    D.m.differential _ _ h = F.component.first X X (U.cycle X).val -
      (V.cycle (F.obj X)).val

/-- The explicit homotopy requirement is exactly preservation of unit classes. -/
theorem unitPreservingHomotopy_iff (F : C.ParityFunctor D)
    (U : C.CohomologicalUnits) (V : D.CohomologicalUnits) :
    UnitPreservingHomotopy C D F U V ↔ F.IsCohomologicallyUnital U V := by
  change (∀ X, _ ∈ LinearMap.range (D.m.differential _ _)) ↔ _
  constructor
  · intro h X
    change D.cohomologyClass _ _ (F.mapCycle (U.cycle X)) = _
    exact (D.cohomologyClass_eq_iff _ _ _ _).mpr (h X)
  · intro h X
    apply (D.cohomologyClass_eq_iff _ _ (F.mapCycle (U.cycle X)) _).mp
    simpa only [ParityFunctor.cohomologyMap_class] using h X

/-- Intrinsic extension and source generation with an explicit unit homotopy.
The homotopy at each twisted object is a target Hom cochain. In the MF target, after the
proved twisted identifications, it is a homotopy between closed factorization maps. -/
def ExactCountExtension (F : C.ParityFunctor D) (T : O) : Prop :=
  ∃ (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits),
    UnitPreservingHomotopy (twistedCategory C) (twistedCategory D)
      (twistedFunctor C D F) U V ∧ V3.TorusSplitGenerates C U T

/-- The honest homotopy formulation supplies precisely the existing envelope input. -/
theorem exactCountExtension_iff (F : C.ParityFunctor D) (T : O) :
    ExactCountExtension C D F T ↔ V3.ExactCountExtension' C D F T := by
  constructor <;> rintro ⟨U, V, hF, hT⟩
  · exact ⟨U, V, (unitPreservingHomotopy_iff _ _ _ U V).mp hF, hT⟩
  · exact ⟨U, V, (unitPreservingHomotopy_iff _ _ _ U V).mpr hF, hT⟩

/-- Generation and the generator map propagate this very functor's cohomology map. -/
theorem cohomologyMap_bijective_of_exactCountExtension (F : C.ParityFunctor D) (T : O)
    (hext : ExactCountExtension C D F T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X Y : O) :
    Function.Bijective (F.cohomologyMap X Y) :=
  V3.cohomologyMap_bijective_of_exactCountExtension' C D F T
    ((exactCountExtension_iff C D F T).mp hext) hT X Y

/-- The completed mirror comparison follows from the intrinsic homotopy-unit extension. -/
theorem completedComparison_of_exactCountExtension
    {k ι P : Type} [Field k] [CharP k 2] [Fintype ι]
    {Q : ParityLinearQuiver.{0, 0, 0} k P} (C : AInfinityCategory Q)
    (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential q))).toAInfinity)
    (T : P)
    (hext : ExactCountExtension C (MatrixFactorization.dgCategoryOver (K := k)
      (w := algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential q))).toAInfinity F T)
    (hgen : Function.Bijective (F.cohomologyMap T T)) : HasCompletedMirrorComparison C q :=
  V3.completedComparison_of_exactCountExtension' C q roots hroot F T
    ((exactCountExtension_iff C _ F T).mp hext) hgen

end JainFirst.Floer.V4
