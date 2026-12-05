module

public import JainFirst.Pairwise.NativeCylindricalEndReferenceData
public import JainFirst.Floer.SphereProduct
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Compatible end paths with prescribed boundary slices

The cylindrical construction needs the two boundary values of its end paths,
not a particular Cayley interpolation. This bundle retains the entire paths,
one common lower value and the independently prescribed upper values. The
existing Cayley paths are a literal seed instance; no height is selected here.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalOriginalEnds

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (E : Type) [Fintype E]

/-- Full original end references, with their actual boundary slices. -/
structure AlignedEndReferences where
  lower : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  lower_compatible : (sphereProductForm (Dart E)).Compatible lower
  upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  upper_compatible : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)
  reference : Finset E × Bool → StripData (sphereProductForm (Dart E))
  reference_lower : ∀ i, (reference i).complexStructure.freezeSmooth 0 = lower
  reference_upper : ∀ i, (reference i).complexStructure.freezeSmooth 1 = upper i

namespace AlignedEndReferences

variable {E} (B : AlignedEndReferences E)

theorem reference_lower_apply (i : Finset E × Bool) (x : Dart E → UnitSphere)
    (v : TangentSpace (sphereProductModel (Dart E)) x) :
    (B.reference i).complexStructure.tangentEndomorphism (0, x) v =
      B.lower.toEndomorphism x v := by
  have h := congrArg (fun J : SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) ↦ J.toEndomorphism x v)
    (B.reference_lower i)
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism] at h
  exact ((B.reference i).complexStructure.freeze_apply _ x v).symm.trans h

theorem reference_upper_apply (i : Finset E × Bool) (x : Dart E → UnitSphere)
    (v : TangentSpace (sphereProductModel (Dart E)) x) :
    (B.reference i).complexStructure.tangentEndomorphism (1, x) v =
      (B.upper i).toEndomorphism x v := by
  have h := congrArg (fun J : SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere) ↦ J.toEndomorphism x v)
    (B.reference_upper i)
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism] at h
  exact ((B.reference i).complexStructure.freeze_apply _ x v).symm.trans h

/-- The old Cayley reference family, with precisely its original paths. -/
def seed {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)) :
    AlignedEndReferences E where
  lower := Jref
  lower_compatible := hRef
  upper := upper
  upper_compatible := hUpper
  reference := fun i ↦ nativeCylindricalEndReferenceData hRef (hUpper i)
  reference_lower i := nativeCylindricalEndReferenceData_freeze_zero hRef (hUpper i)
  reference_upper i := nativeCylindricalEndReferenceData_freeze_one hRef (hUpper i)

end AlignedEndReferences

end JainFirst.Pairwise.NativeCylindricalOriginalEnds
