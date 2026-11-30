module

public import JainFirst.DiscLocalHomology
public import JainFirst.MayerVietorisRelative
public import JainFirst.TrineSphereHomology
import Mathlib.Tactic.FinCases

/-!
# The sphere orientation in local homology at the south pole

The suspension formula for the oriented sphere can be read in ordinary homology.
The Mayer–Vietoris comparison identifies its first step with passage to local
homology followed by excision and the connecting map of the punctured chart.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti WithLp
open scoped InnerProductSpace

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
local notation "S" => TopCat.of UnitSphere

private abbrev sphereBasis := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The north pole is the last member of the standard orthonormal basis. -/
@[expose]
def roundSphereNorth : UnitSphere :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ (Fin.last 2), by simp⟩

/-- The north pole has standard coordinates `(0, 0, 1)`. -/
theorem roundSphereNorth_coordinates : ofLp (roundSphereNorth : Vec3) = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [roundSphereNorth, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, Fin.last]

/-- The point at infinity is the north pole in the round model. -/
theorem roundSphereNorth_eq_homeomorphSphere_infty :
    roundSphereNorth = OnePoint.homeomorphSphere (OnePoint.infty : OnePoint ℂ) := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [roundSphereNorth_coordinates, OnePoint.coe_homeomorphSphere, ofLp_toLp,
    OnePoint.sphereCoords_infty]

/-- The origin of the affine chart is the south pole. -/
theorem affineRoundSphere_zero_eq_neg_roundSphereNorth :
    affineRoundSphere 0 = -roundSphereNorth := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  change ofLp (OnePoint.homeomorphSphere ((0 : ℂ) : OnePoint ℂ) : Vec3) =
    ofLp (-(roundSphereNorth : Vec3))
  rw [OnePoint.coe_homeomorphSphere, ofLp_toLp, OnePoint.sphereCoords_coe,
    ofLp_neg, roundSphereNorth_coordinates]
  ext i
  fin_cases i <;> norm_num

/-- The affine chart avoids the north pole. -/
theorem affineRoundSphere_ne_roundSphereNorth (z : ℂ) :
    affineRoundSphere z ≠ roundSphereNorth := by
  rw [roundSphereNorth_eq_homeomorphSphere_infty]
  intro h
  have e : (z : OnePoint ℂ) = OnePoint.infty := OnePoint.homeomorphSphere.injective h
  exact OnePoint.coe_ne_infty z e

/-- The sphere with the north pole deleted, relative to the sphere with both poles
deleted. -/
abbrev roundSpherePuncturedPair : TopPair.{0} :=
  TopCat.openCoverLeftPair (X := S) {roundSphereNorth}ᶜ {-roundSphereNorth}ᶜ

/-- The sphere relative to the complement of the south pole. -/
abbrev roundSphereSouthLocalPair : TopPair.{0} :=
  TopPair.ofSubset ({-roundSphereNorth}ᶜ : Set S)

/-- The inclusion from the punctured chart into the local pair of the sphere. -/
abbrev roundSphereSouthExcisionMap : roundSpherePuncturedPair ⟶ roundSphereSouthLocalPair :=
  TopCat.openCoverLeftExcisionMap _ _

/-- The unit sphere in the plane orthogonal to the north pole. -/
abbrev roundSphereEquator := sphere (0 : (ℝ ∙ (roundSphereNorth : Vec3))ᗮ) 1

/-- Radial projection from the sphere with both poles deleted to the equator. -/
abbrev roundSphereToEquator : C(roundSpherePuncturedPair.snd, roundSphereEquator) :=
  (equatorHomotopyEquiv roundSphereNorth).toFun

private theorem poles_compl_cover :
    ({roundSphereNorth}ᶜ : Set UnitSphere) ∪ {-roundSphereNorth}ᶜ = univ := by
  rw [← compl_inter, singleton_inter_of_notMem, compl_empty]
  intro h
  have h' := congrArg (fun p : UnitSphere => (ofLp (p : Vec3)) 2) (mem_singleton_iff.mp h)
  change (ofLp (roundSphereNorth : Vec3)) 2 = (ofLp (-(roundSphereNorth : Vec3))) 2 at h'
  rw [ofLp_neg, roundSphereNorth_coordinates] at h'
  norm_num at h'

/-- Excision at the south pole in degree two. -/
def roundSphereSouthExcision :
    roundSpherePuncturedPair.singularHomology intCoeffs 2 ≅
      roundSphereSouthLocalPair.singularHomology intCoeffs 2 :=
  TopCat.openCoverLeftHomologyIso intCoeffs isOpen_compl_singleton isOpen_compl_singleton
    poles_compl_cover 2

/-- Forward excision is the map induced by the inclusion into the local pair. -/
theorem roundSphereSouthExcision_hom : roundSphereSouthExcision.hom =
    TopPair.singularHomologyMap roundSphereSouthExcisionMap intCoeffs 2 := by
  unfold roundSphereSouthExcision
  exact TopCat.openCoverLeftHomologyIso_hom _ _ _ _ _

private abbrev reduced₁ := reducedSingularHomologyFunctor intCoeffs 1
private abbrev comparison₁ := reducedSingularHomologySuccIso intCoeffs 0

/-- The integral degree on the equator, oriented by the first two basis vectors. -/
def roundSphereEquatorHomologyIso :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj intCoeffs).obj
      (TopCat.of roundSphereEquator) ≅ intCoeffs :=
  (comparison₁.app _).symm ≪≫
    reducedSingularHomologySphereIso intCoeffs sphereBasis.orthogonalLast

/-- The equator degree is the reduced sphere degree for the induced equatorial basis. -/
theorem roundSphereEquatorHomologyIso_hom : roundSphereEquatorHomologyIso.hom =
    ((reducedSingularHomologySuccIso intCoeffs 0).app (TopCat.of roundSphereEquator)).inv ≫
      (reducedSingularHomologySphereIso intCoeffs
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthogonalLast).hom := by
  unfold roundSphereEquatorHomologyIso
  exact Iso.trans_hom _ _

/-- The map on integral first homology induced by radial projection to the equator. -/
abbrev roundSphereEquatorHomologyMap :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom roundSphereToEquator)) intCoeffs 1

private theorem sphereAbsoluteDegree_eq_mayerVietoris :
    sphereTwoHomologyIso.hom =
      TopCat.mayerVietorisδ intCoeffs isOpen_compl_singleton isOpen_compl_singleton
        poles_compl_cover 2 1 ≫ roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
  let f := TopCat.ofHom roundSphereToEquator
  let X := TopCat.of roundSpherePuncturedPair.snd
  let Y := TopCat.of roundSphereEquator
  have hn : roundSphereEquatorHomologyMap ≫ (comparison₁.app Y).inv =
      (comparison₁.app X).inv ≫ reduced₁.map f :=
    comparison₁.inv.naturality f
  have hm : TopCat.reducedMayerVietorisδ intCoeffs isOpen_compl_singleton
      isOpen_compl_singleton poles_compl_cover 1 =
      TopCat.mayerVietorisδ intCoeffs isOpen_compl_singleton isOpen_compl_singleton
        poles_compl_cover 2 1 ≫ (comparison₁.app X).inv :=
    ((comparison₁.app X).eq_comp_inv).2 (by
      erw [Iso.app_hom, reducedSingularHomologySuccIso_hom]
      exact TopCat.reducedMayerVietorisδ_comp_ι intCoeffs isOpen_compl_singleton
        isOpen_compl_singleton poles_compl_cover 1)
  rw [sphereTwoHomologyIso, Iso.trans_hom, reducedSingularHomologySphereIso_succ,
    Iso.trans_hom, reducedSingularHomologySphereSuccIso_hom,
    roundSphereEquatorHomologyIso, Iso.trans_hom]
  simp only [Iso.symm_hom, Category.assoc]
  erw [← reducedSingularHomologySuccIso_hom intCoeffs 1, ← Iso.app_hom, Iso.inv_hom_id_assoc, hm]
  have he := congrArg (fun h => h ≫
    (reducedSingularHomologySphereIso intCoeffs sphereBasis.orthogonalLast).hom) hn
  erw [Category.assoc, Category.assoc] at he
  erw [Category.assoc, Category.assoc, ← he]
  rfl

/-- The absolute sphere degree is computed by localizing at the south pole and taking
the oriented boundary degree on the equator. -/
theorem sphereTwoHomologyIso_hom_eq_local :
    sphereTwoHomologyIso.hom = roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2 ≫
      roundSphereSouthExcision.inv ≫ roundSpherePuncturedPair.singularHomologyδ intCoeffs 2 1 ≫
      roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
  rw [sphereAbsoluteDegree_eq_mayerVietoris, TopCat.mayerVietorisδ_eq_relativeδ]
  unfold roundSphereSouthExcision
  erw [Category.assoc, Category.assoc]

private theorem isIso_sphereSouth_singularHomologyπ :
    IsIso (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2) := by
  let : ContractibleSpace roundSphereSouthLocalPair.snd :=
    contractibleSpace_sphere_compl_singleton (-roundSphereNorth)
  exact TopPair.isIso_singularHomologyπ_of_contractibleSpace roundSphereSouthLocalPair intCoeffs 1

/-- The local sphere degree at the south pole, normalized by the absolute sphere degree. -/
def roundSphereSouthLocalHomologyIso :
    roundSphereSouthLocalPair.singularHomology intCoeffs 2 ≅ intCoeffs :=
  (@asIso _ _ _ _ (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2)
    isIso_sphereSouth_singularHomologyπ).symm ≪≫ sphereTwoHomologyIso

/-- The local degree agrees with the absolute sphere degree after localization. -/
theorem singularHomologyπ_comp_roundSphereSouthLocalHomologyIso :
    roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2 ≫
      roundSphereSouthLocalHomologyIso.hom = sphereTwoHomologyIso.hom := by
  let : IsIso (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2) :=
    isIso_sphereSouth_singularHomologyπ
  let e := asIso (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2)
  unfold roundSphereSouthLocalHomologyIso
  change e.hom ≫ e.inv ≫ sphereTwoHomologyIso.hom = _
  exact e.hom_inv_id_assoc _

/-- The local degree is given by excision, the boundary map, and the oriented equator. -/
theorem roundSphereSouthLocalHomologyIso_hom :
    roundSphereSouthLocalHomologyIso.hom =
      roundSphereSouthExcision.inv ≫ roundSpherePuncturedPair.singularHomologyδ intCoeffs 2 1 ≫
        roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
  let : IsIso (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2) :=
    isIso_sphereSouth_singularHomologyπ
  apply (cancel_epi (roundSphereSouthLocalPair.singularHomologyπ intCoeffs 2)).mp
  exact singularHomologyπ_comp_roundSphereSouthLocalHomologyIso.trans
    sphereTwoHomologyIso_hom_eq_local

/-- On the punctured chart pair, the local sphere degree is the boundary degree on the equator. -/
@[reassoc]
theorem roundSphereSouthExcision_hom_comp_localDegree :
    TopPair.singularHomologyMap roundSphereSouthExcisionMap intCoeffs 2 ≫
      roundSphereSouthLocalHomologyIso.hom =
        roundSpherePuncturedPair.singularHomologyδ intCoeffs 2 1 ≫
          roundSphereEquatorHomologyMap ≫ roundSphereEquatorHomologyIso.hom := by
  rw [← roundSphereSouthExcision_hom, roundSphereSouthLocalHomologyIso_hom,
    Iso.hom_inv_id_assoc]

end JainFirst
