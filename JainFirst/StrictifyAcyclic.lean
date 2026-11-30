module

public import JainFirst.StrictifyUnitSplitting
public import JainFirst.ParityStrictFunctor
public import JainFirst.HomotopyUnitPair
import all JainFirst.ParityAInfinityFunctor

/-!
# Strict models for categories with zero unit classes

If every unit class vanishes, every Hom cohomology vanishes. The category with the same
objects and zero Hom modules is then a strictly unital model, with actual parity functors
in both directions. They are bijective on Hom cohomology and surjective on objects. The
induced functor to the original cohomology category is essentially surjective.

This settles the acyclic case of unit strictification. It does not assert that a general
cohomologically unital category is acyclic or construct its higher unit normalization.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Strictify

open CategoryTheory

universe u v w

/-- The quiver on the original object labels with zero Hom modules. -/
@[expose]
def zeroQuiver (K : Type w) [CommRing K] (O : Type u) :
    ParityLinearQuiver.{u, 0, w} K O :=
  ParityLinearQuiver.ofHom (fun _ _ ↦ ModuleCat.of K PUnit)
    (fun _ _ ↦ HomotopyUnitPair.concentrated 0)

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom zeroQuiver

/-- The uncurved parity category with zero Hom modules. -/
@[expose]
def zeroCategory (K : Type w) [CommRing K] [CharP K 2] (O : Type u) :
    AInfinityCategory (zeroQuiver K O) where
  m _ _ := 0
  respectsGrading _ _ _ _ _ := Submodule.zero_mem _
  stasheff _ _ := by ext
  curvature_zero _ := Subsingleton.elim _ _

set_option allowUnsafeReducibility true in
attribute [local reducible] zeroCategory

/-- The zero category has strict unit zero at every object. -/
@[expose]
def zeroUnits (K : Type w) [CommRing K] [CharP K 2] (O : Type u) :
    (zeroCategory K O).StrictUnits where
  unit _ := 0
  even _ := Submodule.zero_mem _
  differential_unit _ := Subsingleton.elim _ _
  unit_comp _ _ _ := Subsingleton.elim _ _
  comp_unit _ _ _ := Subsingleton.elim _ _
  higher _ _ _ _ _ := Subsingleton.elim _ _

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

private theorem zeroToOriginal_operations (n : ℕ) (hn : 0 < n)
    (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, (zeroQuiver K O).hom (X j.castSucc) (X j.succ)) :
    (0 : (zeroQuiver K O).hom (X 0) (X (Fin.last n)) →ₗ[K]
      Q.hom (X 0) (X (Fin.last n))) ((zeroCategory K O).m n X x) =
      C.m n X (fun _ ↦ 0) := by
  rw [LinearMap.zero_apply, (C.m n X).map_coord_zero ⟨0, hn⟩ rfl]

/-- The zero category maps to the original category by zero on Homs and identity on objects. -/
def zeroToOriginal : (zeroCategory K O).ParityFunctor C :=
  StrictComparison.functor (zeroCategory K O) C (fun _ _ ↦ 0)
    (zeroToOriginal_operations C)
    (fun _ _ _ _ _ ↦ Submodule.zero_mem _)

/-- The original category maps to the zero category by zero on Homs and identity on objects. -/
def zeroFromOriginal : C.ParityFunctor (zeroCategory K O) :=
  StrictComparison.functor C (zeroCategory K O) (fun _ _ ↦ 0)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ _ ↦ Submodule.zero_mem _)

/-- The comparison from the zero model fixes every object label. -/
@[simp]
theorem zeroToOriginal_obj (X : O) : (zeroToOriginal C).obj X = X := by
  rw [zeroToOriginal, StrictComparison.functor_obj]

/-- The comparison to the zero model fixes every object label. -/
@[simp]
theorem zeroFromOriginal_obj (X : O) : (zeroFromOriginal C).obj X = X := by
  rw [zeroFromOriginal, StrictComparison.functor_obj]

variable (hzero : ∀ X, C.cohomologyClass X X (U.cycle X) = 0)

include U hzero

private theorem cohomology_subsingleton (X Y : O) : Subsingleton (C.HomCohomology X Y) :=
  ⟨fun a b ↦ (cohomology_eq_zero_of_source_unitClass_eq_zero C U X Y (hzero X) a).trans
    (cohomology_eq_zero_of_source_unitClass_eq_zero C U X Y (hzero X) b).symm⟩

/-- When all unit classes vanish, the zero-model comparison is bijective on Hom cohomology. -/
theorem zeroToOriginal_cohomologyMap_bijective (X Y : O) :
    Function.Bijective ((zeroToOriginal C).cohomologyMap X Y) := by
  have := cohomology_subsingleton C U hzero
    ((zeroToOriginal C).obj X) ((zeroToOriginal C).obj Y)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The reverse comparison is also bijective on every Hom cohomology. -/
theorem zeroFromOriginal_cohomologyMap_bijective (X Y : O) :
    Function.Bijective ((zeroFromOriginal C).cohomologyMap X Y) := by
  have := cohomology_subsingleton C U hzero X Y
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The zero-model comparison preserves the chosen cohomological units. -/
theorem zeroToOriginal_isCohomologicallyUnital :
    (zeroToOriginal C).IsCohomologicallyUnital (zeroUnits K O).toCohomologicalUnits U :=
  (zeroToOriginal C).isCohomologicallyUnital_of_surjective
    (zeroUnits K O).toCohomologicalUnits U
    (fun X ↦ (zeroToOriginal_cohomologyMap_bijective C U hzero X X).surjective)

/-- The actual functor from the zero strict model is essentially surjective on cohomology. -/
theorem zeroToOriginal_cohomologyFunctor_essSurj :
    ((zeroToOriginal C).cohomologyFunctor
      (zeroToOriginal_isCohomologicallyUnital C U hzero)).EssSurj := by
  apply Functor.essSurj_of_surj
  intro X
  refine ⟨⟨X.obj⟩, ?_⟩
  change (⟨(zeroToOriginal C).obj X.obj⟩ : C.CohomologyCategory U) = X
  rw [zeroToOriginal_obj]

/-- The zero-unit-class case has an actual strictly unital, finite-Hom model and comparison. -/
theorem exists_strictModel_of_unitClasses_eq_zero :
    ∃ (Qplus : ParityLinearQuiver.{u, 0, w} K O) (Cplus : AInfinityCategory Qplus)
      (_ : Cplus.StrictUnits) (F : Cplus.ParityFunctor C),
      (∀ X Y, Module.Finite K (Qplus.hom X Y)) ∧
      (∀ X Y, Function.Bijective (F.cohomologyMap X Y)) ∧ Function.Surjective F.obj := by
  refine ⟨zeroQuiver K O, zeroCategory K O, zeroUnits K O, zeroToOriginal C,
    fun _ _ ↦ inferInstance, zeroToOriginal_cohomologyMap_bijective C U hzero, ?_⟩
  exact fun X ↦ ⟨X, zeroToOriginal_obj C X⟩

/-- Twisted cohomological units pulled back from the actual zero strict model. -/
def acyclicTwistedUnits :
    (OneSidedTwistedComplex.twistedCategory C).CohomologicalUnits :=
  (zeroFromOriginal C).twistedCohomologicalUnitsOfStrictTarget
    (zeroFromOriginal_cohomologyMap_bijective C U hzero) (zeroUnits K O)

/-- A category whose unit classes all vanish is split-generated by any of its objects. -/
theorem torusSplitGenerates_of_unitClasses_eq_zero (A : O) :
    Floer.V3.TorusSplitGenerates C (acyclicTwistedUnits C U hzero) A := by
  have h := Floer.V3.torusSplitGenerates_of_unit_mem_image_of_surjective_strictModel
    (zeroCategory K O) C (zeroUnits K O) (acyclicTwistedUnits C U hzero)
    (zeroToOriginal C) (zeroToOriginal_cohomologyMap_bijective C U hzero)
    (fun X ↦ ⟨X, zeroToOriginal_obj C X⟩) A (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  simpa only [zeroToOriginal_obj] using h

end JainFirst.AInfinityCategory.Strictify
