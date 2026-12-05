module

public import JainFirst.Pairwise.NativeCylindricalAlignedFamily
public import JainFirst.Pairwise.NativeCylindricalAlignedLower

/-! The generic construction recovers the original seed definitions. These
equalities preserve the original computation rules without changing a single
existing declaration or call site. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAligned

open Floer GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))

@[simp] theorem seed_originalReference (i : Finset E × Bool) :
    originalReference (.seed hRef upper hUpper) i =
      NativeCylindricalOriginalEnds.originalReference hRef upper hUpper i := rfl

@[simp] theorem seed_originalHeightData (a : Dart E → Vec3) (i : Finset E × Bool) :
    originalHeightData (.seed hRef upper hUpper) a i =
      NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a i := rfl

@[simp] theorem seed_originalFinalData (a : Dart E → Vec3) (i : Finset E × Bool) :
    originalFinalData (.seed hRef upper hUpper) a i =
      NativeCylindricalOriginalEnds.originalFinalData hRef upper hUpper a i := rfl

@[simp] theorem seed_originalLower (a : Dart E → Vec3) :
    originalLower (.seed hRef upper hUpper) a =
      NativeCylindricalOriginalEnds.originalLower hRef upper hUpper a := rfl

variable [DecidableEq E]

@[simp] theorem seed_actualCompactEnds (s : Finset E) (a : Dart E → Vec3) (i : Fin 3) :
    actualCompactEnds edge (.seed hRef upper hUpper) s a i =
      NativeCylindricalOriginalEnds.actualCompactEnds edge hRef upper hUpper s a i := rfl

@[simp] theorem seed_actualCompactLower (a : Dart E → Vec3) :
    actualCompactLower edge (.seed hRef upper hUpper) a =
      NativeCylindricalOriginalEnds.actualCompactLower edge hRef upper hUpper a := rfl

@[simp] theorem seed_actualSharedData (s : Finset E) (a : Dart E → Vec3) (c : ℝ) :
    actualSharedData edge (.seed hRef upper hUpper) s a c =
      NativeCylindricalOriginalEnds.actualSharedData edge hRef upper hUpper s a c := rfl

@[simp] theorem seed_actualFamily {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : Dart E → Vec3) :
    NativeCylindricalAlignedAdmissible.ActualFamily W edge (.seed hRef upper hUpper) s a =
      NativeCylindricalAdmissible.ActualFamily W edge hRef upper hUpper s a := rfl

end JainFirst.Pairwise.NativeCylindricalAligned
