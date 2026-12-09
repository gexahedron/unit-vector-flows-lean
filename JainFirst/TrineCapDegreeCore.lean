module

public import JainFirst.AffineDiscIntersection
public import JainFirst.SphereLocalDegreeCore
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The affine cap and the equator degree

The affine cap lies in the north-punctured chart. Its boundary avoids the
south pole too. Excision and naturality of the relative connecting morphism
identify its diagonal degree with the degree of its projected boundary on
the equator.
-/

public noncomputable section

open CategoryTheory Metric Set TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The affine cap with nonzero scale, valued in the sphere puncture pair. -/
def diskToRoundSpherePuncturedPair (a : ℂ) (ha : a ≠ 0) :
    diskBoundaryPair.{0} 2 ⟶ roundSpherePuncturedPair := by
  let f : C(TopCat.disk.{0} 2, UnitSphere) :=
    ⟨fun p => affineRoundSphere (a * diskComplexParameter p),
      affineRoundSphere.continuous.comp (continuous_const.mul diskComplexParameter.continuous)⟩
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hf (p : TopCat.disk.{0} 2) : f p ∈ ({roundSphereNorth}ᶜ : Set UnitSphere) :=
    affineRoundSphere_ne_roundSphereNorth _
  have hg (w : TopCat.diskBoundary.{0} 2) :
      g w ∈ ({roundSphereNorth}ᶜ : Set UnitSphere) ∩ {-roundSphereNorth}ᶜ := by
    refine ⟨hf _, ?_⟩
    intro he
    have hEq : affineRoundSphere (a * diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)) =
        affineRoundSphere 0 := he.trans affineRoundSphere_zero_eq_neg_roundSphereNorth.symm
    have hz := affineRoundSphere_injective hEq
    have hz' := (mul_eq_zero.mp hz).resolve_left ha
    have hnorm := norm_diskComplexParameter_boundary w
    rw [hz', norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact TopPair.ofHom (TopCat.ofHom ⟨fun p => ⟨f p, hf p⟩, f.continuous.subtype_mk hf⟩)
    (TopCat.ofHom ⟨fun w => ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

private theorem diskToRoundSpherePuncturedPair_fst_value (a : ℂ) (ha : a ≠ 0)
    (p : TopCat.disk.{0} 2) :
    (TopPair.Hom.fst (diskToRoundSpherePuncturedPair a ha) p :
      ({roundSphereNorth}ᶜ : Set UnitSphere)).val =
      affineRoundSphere (a * diskComplexParameter p) := by
  rfl

/-- The boundary of the affine cap is the scaled standard complex circle in the affine chart. -/
theorem diskToRoundSpherePuncturedPair_snd_value (a : ℂ) (ha : a ≠ 0)
    (w : TopCat.diskBoundary.{0} 2) :
    (TopPair.Hom.snd (diskToRoundSpherePuncturedPair a ha) w :
      ↥(({roundSphereNorth}ᶜ ∩ {-roundSphereNorth}ᶜ) : Set UnitSphere)).val =
      affineRoundSphere (a * (sphereOneIsoCircleUnlifted.hom w : ℂ)) := by
  change affineRoundSphere (a * diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)) = _
  rw [diskComplexParameter_boundary_eq_circle]

private def roundSphereSouthToOriginPair : roundSphereSouthLocalPair ⟶
    affineRoundSphereOriginPair :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of UnitSphere)) fun x hx => by
    change x ≠ affineRoundSphere 0
    rw [affineRoundSphere_zero_eq_neg_roundSphereNorth]
    exact hx

private theorem roundSphereSouthToOriginPair_fst :
    TopPair.Hom.fst roundSphereSouthToOriginPair = 𝟙 (TopCat.of UnitSphere) :=
  TopPair.ofSubsetMap_fst _ _

private theorem diskToRoundSpherePuncturedPair_comp_excision (a : ℂ) (ha : a ≠ 0) :
    diskToRoundSpherePuncturedPair a ha ≫ roundSphereSouthExcisionMap ≫
      roundSphereSouthToOriginPair = diskAffineLocalMap a ha := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, roundSphereSouthToOriginPair_fst,
    Category.comp_id, TopCat.openCoverLeftExcisionMap_fst]
  apply TopCat.ext
  intro p
  exact (diskToRoundSpherePuncturedPair_fst_value a ha p).trans
    (diskAffineLocalMap_fst_apply a ha p).symm

private theorem homologyMap_southToOrigin_comp_degree :
    TopPair.singularHomologyMap roundSphereSouthToOriginPair intCoeffs 2 ≫
      affineRoundSphereDiagonalDegree = roundSphereSouthLocalHomologyIso.hom := by
  let : ContractibleSpace roundSphereSouthLocalPair.snd :=
    contractibleSpace_sphere_compl_singleton (-roundSphereNorth)
  let : IsIso (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace roundSphereSouthLocalPair intCoeffs 1
  apply (cancel_epi (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2)).mp
  erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality,
    roundSphereSouthToOriginPair_fst, CategoryTheory.Functor.map_id,
    SSet.homologyMap_id, Category.id_comp]
  exact singularHomologyπ_comp_affineRoundSphereDiagonalDegree.trans
    singularHomologyπ_comp_roundSphereSouthLocalHomologyIso.symm

private theorem affineDegree_eq_excision_boundary (a : ℂ) (ha : a ≠ 0) :
    TopPair.singularHomologyMap (diskAffineLocalMap a ha) intCoeffs 2 ≫
      affineRoundSphereDiagonalDegree =
    TopPair.singularHomologyMap (diskToRoundSpherePuncturedPair a ha) intCoeffs 2 ≫
      roundSpherePuncturedPair.singularHomologyδ intCoeffs 2 1 ≫
        roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
  rw [← diskToRoundSpherePuncturedPair_comp_excision a ha, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp, Category.assoc, Category.assoc,
    homologyMap_southToOrigin_comp_degree, roundSphereSouthExcision_hom_comp_localDegree]

/-- The local diagonal degree of the affine disk generator is the oriented degree of its
boundary projected onto the equator. -/
theorem diskAffineLocalMap_degree_eq_equator (a : ℂ) (ha : a ≠ 0) :
    (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
      TopPair.singularHomologyMap (diskAffineLocalMap a ha) intCoeffs 2 ≫
        affineRoundSphereDiagonalDegree =
    (reducedSingularHomologyTopCatSphereIso intCoeffs 1).inv ≫
      (reducedSingularHomologyι intCoeffs 1).app (TopCat.diskBoundary.{0} 2) ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (diskToRoundSpherePuncturedPair a ha) ≫
            TopCat.ofHom roundSphereToEquator)) intCoeffs 1 ≫ roundSphereEquatorHomologyIso.hom := by
  rw [affineDegree_eq_excision_boundary]
  erw [← Category.assoc (TopPair.singularHomologyMap (diskToRoundSpherePuncturedPair a ha)
    intCoeffs 2), ← TopPair.singularHomologyδ_naturality intCoeffs
      (diskToRoundSpherePuncturedPair a ha) 2 1 (by decide), Category.assoc,
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ_assoc intCoeffs 1]
  let f : TopCat.diskBoundary.{0} 2 ⟶ roundSpherePuncturedPair.snd :=
    TopPair.Hom.snd (diskToRoundSpherePuncturedPair a ha)
  let g : roundSpherePuncturedPair.snd ⟶ TopCat.of roundSphereEquator :=
    TopCat.ofHom roundSphereToEquator
  let f₁ := SSet.homologyMap (TopCat.toSSet.map f) intCoeffs 1
  let g₁ := SSet.homologyMap (TopCat.toSSet.map g) intCoeffs 1
  let c := roundSphereEquatorHomologyIso.hom
  have hcomp : SSet.homologyMap (TopCat.toSSet.map (f ≫ g)) intCoeffs 1 = f₁ ≫ g₁ := by
    rw [CategoryTheory.Functor.map_comp, SSet.homologyMap_comp]
  let r := (reducedSingularHomologyTopCatSphereIso intCoeffs 1).inv
  let t := (reducedSingularHomologyι intCoeffs 1).app (TopCat.diskBoundary.{0} 2)
  change (r ≫ t) ≫ f₁ ≫ g₁ ≫ c = r ≫ t ≫
    SSet.homologyMap (TopCat.toSSet.map (f ≫ g)) intCoeffs 1 ≫ c
  exact (Category.assoc r t (f₁ ≫ g₁ ≫ c)).trans
    (congrArg (fun u => r ≫ t ≫ u) ((Category.assoc f₁ g₁ c).symm.trans
      (congrArg (· ≫ c) hcomp.symm)))

end JainFirst
