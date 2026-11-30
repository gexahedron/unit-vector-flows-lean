module

public import JainFirst.BarCohomologyRealization
import all JainFirst.BarCohomologyRealization
import all JainFirst.AInfinityCohomology
import all JainFirst.OneSidedTwistedComplex

/-!
# Evaluation on the original objects

The original objects in the twisted cohomology category are the unshifted singleton
complexes. Evaluation on such an object is transported from its original even Hom cohomology.
The resulting family satisfies the realization compatibility required by the Cardy interface.
-/

public noncomputable section

open CategoryTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (U : C.StrictUnits)

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom
  instCategoryCohomologyCategory instPreadditiveCohomologyCategory
  instLinearCohomologyCategory
attribute [local irreducible] twistedCategory

/-- The original unshifted singleton objects in the canonical cohomology realization. -/
def originalObjects : ObjectProperty (CohomologyRealization C U) :=
  fun T ↦ ∃ X : O, T.obj = single C X 0

/-- Choose the original label of a singleton object; use `A` on other twisted objects. -/
def originalObject (A : O) (T : CohomologyRealization C U) : O :=
  if h : originalObjects C U T then Classical.choose h else A

private theorem originalObject_spec (A : O) (T : CohomologyRealization C U)
    (h : originalObjects C U T) : T.obj = single C (originalObject C U A T) 0 := by
  rw [originalObject, dite_eq_left h]
  exact Classical.choose_spec h

/-- Identify an original object with the singleton on its chosen original label. -/
def originalIso (A : O) (T : CohomologyRealization C U) (h : originalObjects C U T) :
    T ≅ cohomologyRealize C U (single C (originalObject C U A T) 0) :=
  eqToIso (by
    have he := originalObject_spec C U A T h
    cases T with
    | mk T => exact congrArg (fun S ↦ cohomologyRealize C U S) he)

/-- Canonical bar evaluation at original objects, transported along the singleton
identification. Its extension to the other objects is the zero linear map. -/
def originalEvaluation (A : O) (T : CohomologyRealization C U) :
    TwoSidedBar.HomologyZero C (originalObject C U A T) A (originalObject C U A T) →ₗ[K]
      (T ⟶ T) :=
  if h : originalObjects C U T then
    let e := originalIso C U A T h
    { toFun z := e.hom ≫ originalClass C U (originalObject C U A T)
        (TwoSidedBar.evaluateHomology C (originalObject C U A T) A
          (originalObject C U A T) z) ≫ e.inv
      map_add' z t := by simp only [map_add, Preadditive.comp_add, Preadditive.add_comp]
      map_smul' r z := by simp only [map_smul, Linear.comp_smul, Linear.smul_comp,
        RingHom.id_apply] }
  else 0

/-- The evaluation compatibility `hEval` holds for the canonical singleton comparison.
There is no evaluation-comparison hypothesis in this theorem. -/
theorem originalEvaluation_eq (A : O) (T : CohomologyRealization C U)
    (h : originalObjects C U T) :
    ∃ e : T ≅ cohomologyRealize C U (single C (originalObject C U A T) 0),
      ∀ z, originalEvaluation C U A T z = e.hom ≫
        originalClass C U (originalObject C U A T)
          (TwoSidedBar.evaluateHomology C (originalObject C U A T) A
            (originalObject C U A T) z) ≫ e.inv := by
  refine ⟨originalIso C U A T h, fun z ↦ ?_⟩
  rw [originalEvaluation, dite_eq_left h]
  rfl

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
