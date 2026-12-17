module

public import JainFirst.Pairwise.NativeCoefficientAssembly

/-! The common-circle calculation identifies actual relative cohomology pullbacks,
not only a single numerical ratio. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)

/-- The positively oriented disk class determines every relative degree-two character. -/
theorem disk_character_ext {M : ModuleCat.{0} ℤ}
    {f g : (diskBoundaryPair.{0} 2).singularHomology Zₘ 2 ⟶ M}
    (h : f complexOrientedDiskClass = g complexOrientedDiskClass) : f = g := by
  apply (cancel_epi (singularHomologyDiskBoundaryPairIso Zₘ 2).inv).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change f ((singularHomologyDiskBoundaryPairIso Zₘ 2).inv 1) =
    g ((singularHomologyDiskBoundaryPairIso Zₘ 2).inv 1)
  rw [complexOrientedDiskClass_eq_neg_standard, map_neg, map_neg] at h
  exact neg_injective h

/-- The actual native relative lifts agree after pullback along their identical common-circle cap. -/
theorem nativeCommonCircle_relativeBackground_eq {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    TopPair.singularCohomologyMap (commonCircleCapPairMap reverse) 2
        (nativeRelativeBackground lambda false) =
      TopPair.singularCohomologyMap (commonCircleTorusCapPairMap reverse) 2
        (nativeRelativeBackground lambda true) := by
  let := (isZero_singularHomology_diskBoundaryPair_of_ne Zₘ
    (n := 2) (k := 1) (by decide)).projective
  have hUCT := (diskBoundaryPair.{0} 2).singularKronecker_bijective_succ_of_projective_homology
    Zₘ (Uₘ K) 1
  rw [← moduleCat_intLinear_eq] at hUCT
  apply hUCT.1
  apply disk_character_ext
  erw [TopPair.singularKronecker_naturality, TopPair.singularKronecker_naturality]
  change ((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2) ≫
      (nativeLabelPair false).singularKronecker ℤ 2 (nativeRelativeBackground lambda false)).hom
        complexOrientedDiskClass =
    ((TopPair.singularHomologyMap (commonCircleTorusCapPairMap reverse) Zₘ 2) ≫
      (nativeLabelPair true).singularKronecker ℤ 2 (nativeRelativeBackground lambda true)).hom
        complexOrientedDiskClass
  rw [nativeRelativeBackground_kronecker, nativeRelativeBackground_kronecker]
  change nativeTrineCharacter lambda
      ((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass) =
    nativeTorusCharacter lambda (commonCircleTorusCapClass reverse)
  rw [← commonCircleCapClass_eq_complexOriented]
  exact nativeCharacters_commonCircleCap_eq lambda reverse

end JainFirst.Pairwise.NativeTorusWeights
