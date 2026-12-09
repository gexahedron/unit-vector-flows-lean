module

public import JainFirst.Unconditional.Marked.StrictModelAnyQuiver
public import JainFirst.StrictifySeidelFunctor
import all JainFirst.ParityStrictFunctor
import all JainFirst.ParityAInfinityFunctor

/-!
# Positive control for the strict-model input

If `C` already has strict units, `StrictModelExtensionOn C B F Q A` holds with `Cp = C`, the
identity strict comparison, the identity reverse functor and `G = F`. So the input of
`directComparison_of_strictModelExtensionOn` is inhabited whenever strict units exist; the open
content of P-STRICT+ is exactly the passage from cohomological to strict units.
-/

public noncomputable section

open JainFirst.AInfinityCategory

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v u'' v'' w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  {O'' : Type u''} {Q'' : ParityLinearQuiver.{u'', v'', w} K O''} (B : ParityDGCategory Q'')
  (F : C.ParityFunctor B.toAInfinity)

/-- The identity strict comparison of a category with itself. -/
abbrev identityComparison : C.ParityFunctor C :=
  StrictComparison.functor C C (fun _ _ ↦ LinearMap.id) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ha ↦ ha)

/-- The identity strict comparison is the identity on Hom cohomology. -/
theorem identityComparison_cohomologyMap_bijective (X Y : O) :
    Function.Bijective ((identityComparison C).cohomologyMap X Y) := by
  apply Seidel.cohomologyMap_bijective
  rw [StrictComparison.functor_first]
  exact Function.bijective_id

/-- Positive control: strict units give the strict-model input with `Cp = C`. -/
theorem strictModelExtensionOn_of_strictUnits (V : C.StrictUnits) (A : O)
    [hA : ∀ X, Module.Finite K (Q.hom A X)] : StrictModelExtensionOn C B F Q A :=
  ⟨C, V, fun _ _ ↦ LinearMap.id, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ha ↦ ha,
    identityComparison_cohomologyMap_bijective C, identityComparison C, F,
    identityComparison_cohomologyMap_bijective C, rfl, hA, rfl,
    fun _ _ _ _ ↦ HEq.rfl⟩

end JainFirst.Unconditional.Marked
