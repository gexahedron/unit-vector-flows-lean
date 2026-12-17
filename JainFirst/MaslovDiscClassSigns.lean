module

public import JainFirst.DiscMaslovOrientation
public import JainFirst.TrineRotatedDiscs
public import JainFirst.TrineSignedIntersection
public import JainFirst.AntidiagonalCapClass
-- Read the defining composite of the cap class when applying its homology computation.
import all JainFirst.AntidiagonalCapClass

/-!
# Complex orientations of the geometric disc classes

The trine intersection basis and the antidiagonal factor sphere generators are
the images of the complex-oriented disc class under the corresponding disc maps.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Each trine disc map with its complex orientation represents the diagonal-oriented basis
element. -/
theorem trineDiagonalBasis_eq_complexOrientedDiscClass (i : Fin 3) :
    trineDiagonalBasis i =
      TopPair.singularHomologyMap (trineDiscPairMaps i) Zₘ 2 complexOrientedDiskClass := by
  rw [trineDiagonalBasis_eq_neg_trineDiscBasis, trineDiscBasis_apply,
    trineDiscClasses_eq_diskGenerator, complexOrientedDiskClass_eq_neg_standard]
  rw [map_neg]
  rfl

/-- The standard-generator basis has the opposite orientation to each complex trine disc. -/
theorem trineDiscBasis_eq_neg_complexOrientedDiscClass (i : Fin 3) :
    trineDiscBasis i =
      -TopPair.singularHomologyMap (trineDiscPairMaps i) Zₘ 2 complexOrientedDiskClass := by
  rw [← trineDiagonalBasis_eq_complexOrientedDiscClass,
    trineDiagonalBasis_eq_neg_trineDiscBasis, neg_neg]

/-- The complex-oriented antidiagonal cap represents the normalized sphere factor class. -/
theorem antidiagonalSphereFactorClass_eq_complexOrientedCapClass (p : UnitSphere) (j : Bool) :
    antidiagonalSphereFactorClass p j =
      TopPair.singularHomologyMap antidiagonalCapPairMap Zₘ 2 complexOrientedDiskClass := by
  have h : antidiagonalSphereFactorClass p j =
      antidiagonalSphereFactorClass (affineRoundSphere 0) false := by
    apply antidiagonalSecondHomologyIso.toLinearEquiv.injective
    exact (antidiagonalSecondHomologyIso_sphereFactor p j).trans
      (antidiagonalSecondHomologyIso_sphereFactor (affineRoundSphere 0) false).symm
  rw [h, complexOrientedDiskClass_eq_neg_standard, map_neg]
  have hcap := antidiagonalCapClass_eq_neg_sphereFactor
  rw [antidiagonalCapClass, ModuleCat.comp_apply] at hcap
  rw [hcap, neg_neg]

end JainFirst
