module

public import JainFirst.Pairwise.NativeTrineCircleCap
public import JainFirst.DiscBoundaryOrientation

@[expose] public section

/-! The degree-positive native cap is exactly the existing forward-boundary disc class. -/
noncomputable section
open AlgebraicTopology CategoryTheory TauCeti
namespace JainFirst.Pairwise.NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The normalized native cap is the image of the repository's existing complex-oriented
relative disk class, whose connecting image is the forward exponential boundary loop. -/
theorem commonCircleCapClass_eq_complexOriented (reverse : Bool) :
    commonCircleCapClass reverse =
      (TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass := by
  rw [complexOrientedDiskClass_eq_neg_standard, map_neg]
  rfl

/-- The actual connecting image of the common cap is its forward exponential boundary loop. -/
theorem commonCircleCapClass_boundary_forward (reverse : Bool) :
    (trinePair.singularHomologyδ Zₘ 2 1).hom (commonCircleCapClass reverse) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
        (TopCat.ofHom (commonCircleBoundary reverse))).hom
          (loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
  have hmap : TopPair.Hom.snd (commonCircleCapPairMap reverse) =
      sphereOneIsoCircleUnlifted.hom ≫ TopCat.ofHom (commonCircleBoundary reverse) := by
    apply TopCat.ext
    exact commonCircleCapPairMap_boundary reverse
  rw [commonCircleCapClass_eq_complexOriented]
  have hn := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality Zₘ (commonCircleCapPairMap reverse) 2 1 rfl)
      complexOrientedDiskClass
  change H.map (TopPair.Hom.snd (commonCircleCapPairMap reverse))
    (((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1).hom complexOrientedDiskClass) =
      (trinePair.singularHomologyδ Zₘ 2 1).hom
        ((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
          complexOrientedDiskClass) at hn
  rw [singularHomologyδ_complexOrientedDiskClass] at hn
  refine hn.symm.trans ?_
  erw [hmap, Functor.map_comp, diskBoundaryCircuit_def]
  change H.map (TopCat.ofHom (commonCircleBoundary reverse))
    (H.map sphereOneIsoCircleUnlifted.hom
      (H.map sphereOneIsoCircleUnlifted.inv (loopSingularHomologyClass Circle.expLoop))) = _
  exact congrArg (fun y => H.map (TopCat.ofHom (commonCircleBoundary reverse)) y)
    ((H.mapIso sphereOneIsoCircleUnlifted).inv_hom_id_apply
      (loopSingularHomologyClass Circle.expLoop))

/-- With the existing forward-boundary orientation, the native cap has all projection
coordinates equal to one. -/
theorem commonCircleComplexCap_doubleDegrees (reverse : Bool) :
    nativeTrineDoubleDegrees
      ((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass) = fun _ => 1 := by
  rw [← commonCircleCapClass_eq_complexOriented, commonCircleCapClass_doubleDegrees]

/-- The actual native trine character takes the prescribed product value on the
common cap oriented by its forward exponential boundary. -/
theorem nativeTrineCharacter_commonCircleComplexCap {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTrineCharacter lambda
      ((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass)).toMul = ∏ i, lambda i := by
  rw [← commonCircleCapClass_eq_complexOriented, nativeTrineCharacter_commonCircleCap]

end JainFirst.Pairwise.NativeTrineWeights
