module

public import JainFirst.Floer.V5_1.GraphCountConstruction
import all JainFirst.Floer.V5_1.TransferGeneration
import all JainFirst.Floer.V4.Nonbypass
import all JainFirst.Floer.V5.Nonbypass
import all JainFirst.AInfinityCohomology

/-!
# Non-bypass checks with cohomological units

The actual source operations cannot all vanish. Intrinsic BF8 generation propagates
the specified count functor's own torus comparison, so its nonzero source objects
cannot map to zero. The zero-matrix exclusion continues to use the actual finite basis
and scalar-square equation. No strict minimum identity is needed for these checks.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5_1

universe u v u' v' w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
  (U : C.CohomologicalUnits) (UT : (twistedCategory C).CohomologicalUnits)
  (WT : (twistedCategory B).CohomologicalUnits) (T : O)
  (hF : V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B)
    (twistedFunctor C B F) UT WT)
  (hbar : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X))
  (hcorr : FiniteBarCorrections C T)
  (hT : Function.Bijective (F.cohomologyMap T T))

include U UT WT T hF hbar hcorr hT in
/-- A nontrivial source object cannot have a zero target under the BF8 transfer route. -/
theorem nontrivial_targetEnd_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) :
    Nontrivial (B.HomCohomology (F.obj X) (F.obj X)) :=
  V4.nontrivial_targetEnd_of_exactCountExtension C B F T
    (exactCountExtension_of_cohomologicalUnits C B F U UT WT T hF hbar hcorr) hT X hX

include U UT WT T hF hbar hcorr hT in
/-- A zero own unary comparison cannot satisfy generation and the torus comparison. -/
theorem cohomologyMap_ne_zero_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : F.cohomologyMap X X ≠ 0 :=
  V4.cohomologyMap_ne_zero_of_exactCountExtension C B F T
    (exactCountExtension_of_cohomologicalUnits C B F U UT WT T hF hbar hcorr) hT X hX

include U in
/-- Cohomological units alone exclude zero binary counts on a nontrivial source object. -/
theorem comp_ne_zero_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : C.m.comp X X X ≠ 0 := by
  intro hz
  have hclass (a : C.Cycles X X) : C.cohomologyClass X X a = 0 := by
    change C.cohomologyClass X X a = C.cohomologyClass X X 0
    apply (C.cohomologyClass_eq_iff X X a 0).mpr
    obtain ⟨b, hb⟩ := U.left X X a
    refine ⟨-b, ?_⟩
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, zero_sub] at hb
    change C.m.differential X X (-b) = (a : Q.hom X X) - 0
    rw [map_neg, hb, neg_neg, sub_zero]
  have hzero (a : C.HomCohomology X X) : a = 0 := by
    obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X X a
    exact hclass z
  exact (not_subsingleton_iff_nontrivial.mpr hX)
    ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end JainFirst.Floer.V5_1
