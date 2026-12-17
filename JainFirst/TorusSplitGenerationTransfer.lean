module

public import JainFirst.BarTorusSplitGeneration
import all JainFirst.BarTorusSplitGeneration
import all JainFirst.TwistedSplitGeneration
import all JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedTransportCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology

/-!
# Transfer of intrinsic split generation from a strict model

A cohomologically unital parity functor carries a retract of a finite twisted complex
to such a retract in its target. Essential surjectivity on original singletons therefore
transfers intrinsic split generation. Quasi-isomorphisms on the original Hom modules
automatically preserve any given cohomological units on the twisted categories.

The strict-model corollaries make the remaining geometric inputs explicit: a comparison
functor from the strict model, its Hom quasi-isomorphisms, cohomological units on the
target twisted category, and essential surjectivity on original singletons. They do not
construct an FK6 extension or assert strict unit identities for the original cochains.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver JainFirst.ParityLinearQuiver.ofHom
  instCategoryCohomologyCategory
attribute [local irreducible] twistedCategory

universe u v u' v' w

namespace JainFirst.AInfinityCategory.ParityFunctor

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

/-- Surjectivity on endomorphism cohomology forces preservation of any chosen unit classes.
No identity of the representing cochains is required. -/
theorem isCohomologicallyUnital_of_surjective (U : C.CohomologicalUnits)
    (V : D.CohomologicalUnits)
    (h : ∀ X, Function.Surjective (F.cohomologyMap X X)) :
    F.IsCohomologicallyUnital U V := by
  intro X
  let e := C.cohomologyClass X X (U.cycle X)
  let E := D.cohomologyClass (F.obj X) (F.obj X) (V.cycle (F.obj X))
  obtain ⟨a, ha⟩ := h X E
  have he : C.cohomologyComp X X X e a = a := by
    obtain ⟨z, rfl⟩ := C.cohomologyClass_surjective X X a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact U.left X X z
  have hE : D.cohomologyComp _ _ _ (F.cohomologyMap X X e) E =
      F.cohomologyMap X X e := by
    obtain ⟨z, hz⟩ := D.cohomologyClass_surjective _ _ (F.cohomologyMap X X e)
    rw [← hz, cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact V.right _ _ z
  have hc := F.cohomologyMap_comp e a
  rw [he, ha] at hc
  exact hE.symm.trans hc.symm

end JainFirst.AInfinityCategory.ParityFunctor

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

/-- Pushforward preserves the statement that all summands come from the generator. -/
theorem BuiltFrom.map {A : O} {T : C.OneSidedTwistedComplex} (hT : T.BuiltFrom A) :
    (map F T).BuiltFrom (F.obj A) :=
  fun i ↦ congrArg F.obj (hT i)

/-- Original Hom quasi-isomorphisms give Hom quasi-isomorphisms for the actual extended
parity functor on arbitrary finite twisted complexes. -/
theorem twistedFunctor_cohomologyMap_bijective
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (T S : C.OneSidedTwistedComplex) :
    Function.Bijective ((twistedFunctor C D F).cohomologyMap T S) := by
  let G := twistedFunctor C D F
  exact homologyMap_bijective_of_agreement (T := T) (S := S)
    (f := G.component.first T S) (f' := mapHomLinear F T S) rfl rfl
    ((twistedCategory C).differential_sq T S) (homDifferential_sq T S)
    ((twistedCategory D).differential_sq (G.obj T) (G.obj S))
    (homDifferential_sq (map F T) (map F S))
    (LinearMap.ext (G.chain T S)) (mapHomLinear_homDifferential F T S)
    (twistedCategory_differential T S)
    (heq_of_eq (twistedCategory_differential (G.obj T) (G.obj S)))
    (heq_of_eq (twistedFunctor_first F T S))
    (mapHomCohomology_bijective_of_entries F T S (fun i j ↦ hF _ _))

/-- A quasi-fully faithful comparison preserves any cohomological units already supplied
on the two twisted categories. Existence of the target units is an explicit premise. -/
theorem twistedFunctor_isCohomologicallyUnital_of_quasiFullyFaithful
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y)) :
    (twistedFunctor C D F).IsCohomologicallyUnital U V :=
  (twistedFunctor C D F).isCohomologicallyUnital_of_surjective U V
    (fun T ↦ (twistedFunctor_cohomologyMap_bijective F hF T T).surjective)

end JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.Floer.V3

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')

/-- The intrinsic Karoubi formulation is equivalent to retracts in even twisted cohomology.
Both endpoints of these retracts have identity idempotents. -/
theorem torusSplitGenerates_iff_retract_cohomology
    (U : (twistedCategory C).CohomologicalUnits) (A : O) :
    TorusSplitGenerates C U A ↔
      ∀ X : O, ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
        Nonempty (Retract (⟨single C X 0⟩ : (twistedCategory C).CohomologyCategory U) ⟨T⟩) := by
  rw [torusSplitGenerates_iff_retract_twisted]
  constructor
  · intro h X
    obtain ⟨T, hT, ⟨r⟩⟩ := h X
    refine ⟨T, hT, ⟨⟨r.i.f, r.r.f, ?_⟩⟩⟩
    exact congrArg (fun f : original C U X ⟶ original C U X ↦ f.f) r.retract
  · intro h X
    obtain ⟨T, hT, ⟨r⟩⟩ := h X
    exact ⟨T, hT, ⟨r.map (toKaroubi _)⟩⟩

/-- A cohomologically unital comparison transfers split generation when every target
original singleton is isomorphic to a singleton in the image. -/
theorem torusSplitGenerates_of_functor (F : C.ParityFunctor D)
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits)
    (hF : (twistedFunctor C D F).IsCohomologicallyUnital U V)
    (hEss : ∀ Y : O', ∃ X : O,
      Nonempty ((⟨single D Y 0⟩ : (twistedCategory D).CohomologyCategory V) ≅
        ⟨single D (F.obj X) 0⟩))
    (A : O) (hA : TorusSplitGenerates C U A) :
    TorusSplitGenerates D V (F.obj A) := by
  apply (torusSplitGenerates_iff_retract_cohomology D V (F.obj A)).mpr
  intro Y
  obtain ⟨X, ⟨e⟩⟩ := hEss Y
  obtain ⟨T, hT, ⟨r⟩⟩ := (torusSplitGenerates_iff_retract_cohomology C U A).mp hA X
  let G := (twistedFunctor C D F).cohomologyFunctor hF
  have hsingle : G.obj ⟨single C X 0⟩ = ⟨single D (F.obj X) 0⟩ :=
    congrArg (fun T ↦ (⟨T⟩ : (twistedCategory D).CohomologyCategory V)) (map_single F X 0)
  exact ⟨map F T, hT.map F,
    ⟨(Retract.ofIso (e.trans (eqToIso hsingle).symm)).trans (r.map G)⟩⟩

/-- Quasi-fully faithful parity functors transfer intrinsic generation under essential
surjectivity on original singletons, with cohomological units explicitly supplied. -/
theorem torusSplitGenerates_of_quasiFullyFaithful (F : C.ParityFunctor D)
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (hEss : ∀ Y : O', ∃ X : O,
      Nonempty ((⟨single D Y 0⟩ : (twistedCategory D).CohomologyCategory V) ≅
        ⟨single D (F.obj X) 0⟩))
    (A : O) (hA : TorusSplitGenerates C U A) :
    TorusSplitGenerates D V (F.obj A) :=
  torusSplitGenerates_of_functor C D F U V
    (twistedFunctor_isCohomologicallyUnital_of_quasiFullyFaithful F U V hF) hEss A hA

/-- For a comparison surjective on objects, the singleton coverage premise is automatic.
This includes same-object strict models with identity object map. -/
theorem torusSplitGenerates_of_surjective_quasiFullyFaithful (F : C.ParityFunctor D)
    (U : (twistedCategory C).CohomologicalUnits)
    (V : (twistedCategory D).CohomologicalUnits)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (hObj : Function.Surjective F.obj) (A : O) (hA : TorusSplitGenerates C U A) :
    TorusSplitGenerates D V (F.obj A) := by
  apply torusSplitGenerates_of_quasiFullyFaithful C D F U V hF ?_ A hA
  intro Y
  obtain ⟨X, rfl⟩ := hObj Y
  exact ⟨X, ⟨Iso.refl _⟩⟩

section StrictModel

variable {K : Type w} [Field K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  (Cplus : AInfinityCategory Q) (C : AInfinityCategory Q')

/-- Bar unit-in-image in a strict model transfers to the original category through a
quasi-fully faithful comparison covering the original singletons. The target twisted
cohomological units and the comparison are explicit inputs, not constructed here. -/
theorem torusSplitGenerates_of_unit_mem_image_of_strictModel
    (Uplus : Cplus.StrictUnits) (V : (twistedCategory C).CohomologicalUnits)
    (F : Cplus.ParityFunctor C)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (hEss : ∀ Y : O', ∃ X : O,
      Nonempty ((⟨single C Y 0⟩ : (twistedCategory C).CohomologyCategory V) ≅
        ⟨single C (F.obj X) 0⟩))
    (A : O) [∀ X, Module.Finite K (Q.hom A X)]
    (hUnit : ∀ X, originalUnitClass Cplus Uplus X ∈
      Set.range (TwoSidedBar.evaluateHomology Cplus X A X)) :
    TorusSplitGenerates C V (F.obj A) :=
  torusSplitGenerates_of_quasiFullyFaithful Cplus C F (twistedUnits Cplus Uplus) V
    hF hEss A (torusSplitGenerates_of_unit_mem_image Cplus Uplus A hUnit)

/-- A strict model with a surjective object comparison needs no separate singleton
coverage proof. In particular, an FK6 model on the same objects can use this theorem. -/
theorem torusSplitGenerates_of_unit_mem_image_of_surjective_strictModel
    (Uplus : Cplus.StrictUnits) (V : (twistedCategory C).CohomologicalUnits)
    (F : Cplus.ParityFunctor C)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (hObj : Function.Surjective F.obj)
    (A : O) [∀ X, Module.Finite K (Q.hom A X)]
    (hUnit : ∀ X, originalUnitClass Cplus Uplus X ∈
      Set.range (TwoSidedBar.evaluateHomology Cplus X A X)) :
    TorusSplitGenerates C V (F.obj A) :=
  torusSplitGenerates_of_surjective_quasiFullyFaithful Cplus C F
    (twistedUnits Cplus Uplus) V hF hObj A
    (torusSplitGenerates_of_unit_mem_image Cplus Uplus A hUnit)

end StrictModel

end JainFirst.Floer.V3
