module

public import JainFirst.TrineSphereLocalDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The orientation of the equator map of the affine sphere chart

Scaling the complex boundary circle by a negative real number, applying the
round sphere chart, and retracting to the equator reflects the first basis
vector. The reflection reverses the oriented reduced first homology generator.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti
open scoped EuclideanSpace

namespace JainFirst

local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The ordered orthonormal basis of the sphere's north-pole equator. -/
abbrev roundSphereEquatorBasis := (b).orthogonalLast

private abbrev diskBasis := (EuclideanSpace.basisFun (ULift.{0} (Fin 2)) ℝ).reindex Equiv.ulift

private def diskToEquatorLinear := diskBasis.equiv roundSphereEquatorBasis (Equiv.refl (Fin 2))

private def equatorReflection :=
  (ℝ ∙ roundSphereEquatorBasis 0)ᗮ.reflection

/-- The standard disk boundary mapped into the round sphere's equator with its first
coordinate reflected. -/
def trineEquatorReflectionMap : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of roundSphereEquator :=
  TopCat.ofHom ((diskBoundaryHomeomorph 2).toHomotopyEquiv.toFun) ≫
    TopCat.ofHom ⟨diskToEquatorLinear.toLinearIsometry.unitSphereMap,
      diskToEquatorLinear.toLinearIsometry.continuous_unitSphereMap⟩ ≫
    TopCat.ofHom ⟨equatorReflection.toLinearIsometry.unitSphereMap,
      equatorReflection.toLinearIsometry.continuous_unitSphereMap⟩

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₁" => reducedSingularHomologyFunctor Zₘ 1

/-- Following the reflected equator map by its oriented coordinate gives the negative of
the standard disk boundary coordinate. -/
theorem trineEquatorReflectionMap_homology :
    (H₁).map trineEquatorReflectionMap ≫
      (reducedSingularHomologySphereIso Zₘ roundSphereEquatorBasis).hom =
        -(reducedSingularHomologyTopCatSphereIso Zₘ 1).hom := by
  have hd : Module.finrank ℝ (ℝ ∙ (roundSphereNorth : Vec3))ᗮ = 1 + 1 := by
    exact (Module.finrank_eq_card_basis roundSphereEquatorBasis.toBasis).trans (by decide)
  have hne : roundSphereEquatorBasis 0 ≠ 0 := by
    intro h
    have hn := roundSphereEquatorBasis.norm_eq_one 0
    simp [h] at hn
  unfold trineEquatorReflectionMap
  erw [Functor.map_comp, Functor.map_comp,
    reducedSingularHomologyFunctor_map_reflection_unitSphereMap Zₘ hd hne]
  have hn := reducedSingularHomologySphereIso_hom_naturality Zₘ diskBasis roundSphereEquatorBasis
    diskToEquatorLinear.toLinearIsometry (fun i =>
      OrthonormalBasis.equiv_apply_basis diskBasis roundSphereEquatorBasis (Equiv.refl _) i)
  have hsign {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ Zₘ) :
      (f ≫ g ≫ (-𝟙 _)) ≫ h = -(f ≫ g ≫ h) := by
    simp [Category.assoc]
  erw [hsign, hn, reducedSingularHomologyTopCatSphereIso_hom]
  rfl

private theorem diskToEquatorLinear_apply (w : TopCat.diskBoundary.{0} 2) :
    diskToEquatorLinear (diskBoundaryHomeomorph 2 w) =
      (sphereOneIsoCircleUnlifted.hom w : ℂ).re • roundSphereEquatorBasis 0 +
      (sphereOneIsoCircleUnlifted.hom w : ℂ).im • roundSphereEquatorBasis 1 := by
  unfold diskToEquatorLinear
  erw [OrthonormalBasis.equiv_apply, Fin.sum_univ_two, sphereOneIsoCircleUnlifted_hom_apply,
    EuclideanSpace.coe_sphereHomeomorphCircle_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  simp only [Equiv.refl_apply, OrthonormalBasis.repr_reindex, EuclideanSpace.basisFun_repr,
    Equiv.ulift_symm_apply, coe_diskBoundaryHomeomorph_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_add, mul_one, add_zero, sub_zero]
  rfl

private theorem equatorReflection_apply_first :
    equatorReflection (roundSphereEquatorBasis 0) = -roundSphereEquatorBasis 0 :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

private theorem equatorReflection_apply_second :
    equatorReflection (roundSphereEquatorBasis 1) = roundSphereEquatorBasis 1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact roundSphereEquatorBasis.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

private theorem trineEquatorReflectionMap_coe (w : TopCat.diskBoundary.{0} 2) :
    ((trineEquatorReflectionMap w : (ℝ ∙ (roundSphereNorth : Vec3))ᗮ) : Vec3) =
      -(sphereOneIsoCircleUnlifted.hom w : ℂ).re • b 0 +
      (sphereOneIsoCircleUnlifted.hom w : ℂ).im • b 1 := by
  unfold trineEquatorReflectionMap
  erw [TopCat.comp_app, TopCat.comp_app]
  change (equatorReflection.toLinearIsometry.unitSphereMap
    (diskToEquatorLinear.toLinearIsometry.unitSphereMap
      ((diskBoundaryHomeomorph 2).toHomotopyEquiv.toFun w))).val.val = _
  erw [LinearIsometry.coe_unitSphereMap_apply equatorReflection.toLinearIsometry,
    LinearIsometry.coe_unitSphereMap_apply diskToEquatorLinear.toLinearIsometry]
  change ((equatorReflection (diskToEquatorLinear (diskBoundaryHomeomorph 2 w)) :
    (ℝ ∙ (roundSphereNorth : Vec3))ᗮ) : Vec3) = _
  rw [diskToEquatorLinear_apply, map_add, map_smul, map_smul,
    equatorReflection_apply_first, equatorReflection_apply_second]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg,
    OrthonormalBasis.coe_orthogonalLast_apply]
  rw [smul_neg, neg_smul]
  rfl

/-- The equator retraction of the negatively scaled affine boundary is the reflected
standard equator map. -/
theorem affineRoundSphere_negScale_equator (a : ℝ) (ha : a < 0)
    (w : TopCat.diskBoundary.{0} 2)
    (p : ({roundSphereNorth}ᶜ ∩ {-roundSphereNorth}ᶜ : Set UnitSphere))
    (hp : (p : UnitSphere) = affineRoundSphere ((a : ℂ) * (sphereOneIsoCircleUnlifted.hom w : ℂ))) :
    roundSphereToEquator p = trineEquatorReflectionMap w := by
  let z := sphereOneIsoCircleUnlifted.hom w
  let k : ℝ := -(2 * a) / (1 + a ^ 2)
  let d : ℝ := (a ^ 2 - 1) / (1 + a ^ 2)
  let y : (ℝ ∙ (roundSphereNorth : Vec3))ᗮ := trineEquatorReflectionMap w
  have hk : 0 < k := by
    dsimp [k]
    exact div_pos (by linarith) (by positivity)
  have hz : Complex.normSq (z : ℂ) = 1 := by simp [← Complex.sq_norm]
  have haz : Complex.normSq ((a : ℂ) * (z : ℂ)) = a ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, hz, mul_one, pow_two]
  have hvec : ((p : UnitSphere) : Vec3) = k • (y : Vec3) + d • (roundSphereNorth : Vec3) := by
    rw [hp]
    change (OnePoint.homeomorphSphere (((a : ℂ) * (z : ℂ) : ℂ) : OnePoint ℂ) : Vec3) = _
    rw [OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe, haz]
    change _ = k • ((trineEquatorReflectionMap w : (ℝ ∙ (roundSphereNorth : Vec3))ᗮ) : Vec3) + _
    rw [trineEquatorReflectionMap_coe]
    ext i
    fin_cases i <;>
      simp [k, d, z, roundSphereNorth, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
        Fin.last, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  apply Subtype.ext
  apply Subtype.ext
  change ((equatorHomotopyEquiv roundSphereNorth p : (ℝ ∙ (roundSphereNorth : Vec3))ᗮ) : Vec3) =
    (y : Vec3)
  rw [coe_equatorHomotopyEquiv_apply, hvec, map_add, map_smul, map_smul,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero,
    Submodule.starProjection_mem_subspace_eq_self, NormedSpace.normalize_smul_of_pos hk]
  apply NormedSpace.normalize_eq_self_of_norm_eq_one
  change ‖y‖ = 1
  rw [← dist_zero_right]
  exact (trineEquatorReflectionMap w).property

/-- A negative real scaling of the affine disk boundary has degree minus one under the
oriented equator comparison. -/
theorem affineRoundSphere_negScale_equator_homology (a : ℝ) (ha : a < 0)
    (g : TopCat.diskBoundary.{0} 2 ⟶ roundSpherePuncturedPair.snd)
    (hg : ∀ w, (g w : ({roundSphereNorth}ᶜ ∩ {-roundSphereNorth}ᶜ : Set UnitSphere)).val =
      affineRoundSphere ((a : ℂ) * (sphereOneIsoCircleUnlifted.hom w : ℂ))) :
    (H₁).map (g ≫ TopCat.ofHom roundSphereToEquator) ≫
      (reducedSingularHomologySphereIso Zₘ roundSphereEquatorBasis).hom =
        -(reducedSingularHomologyTopCatSphereIso Zₘ 1).hom := by
  have h : g ≫ TopCat.ofHom roundSphereToEquator = trineEquatorReflectionMap := by
    apply TopCat.ext
    intro w
    exact affineRoundSphere_negScale_equator a ha w (g w) (hg w)
  rw [h, trineEquatorReflectionMap_homology]

set_option maxHeartbeats 600000 in
/-- A negative real scaling of the affine disk boundary sends its oriented first homology
generator to minus the oriented generator of the equator. -/
theorem affineRoundSphere_negScale_equator_degree (a : ℝ) (ha : a < 0)
    (g : TopCat.diskBoundary.{0} 2 ⟶ roundSpherePuncturedPair.snd)
    (hg : ∀ w, (g w : ({roundSphereNorth}ᶜ ∩ {-roundSphereNorth}ᶜ : Set UnitSphere)).val =
      affineRoundSphere ((a : ℂ) * (sphereOneIsoCircleUnlifted.hom w : ℂ))) :
    (reducedSingularHomologyTopCatSphereIso Zₘ 1).inv ≫
      (reducedSingularHomologyι Zₘ 1).app (TopCat.diskBoundary.{0} 2) ≫
      SSet.homologyMap (TopCat.toSSet.map (g ≫ TopCat.ofHom roundSphereToEquator)) Zₘ 1 ≫
      roundSphereEquatorHomologyIso.hom = -𝟙 _ := by
  let cmp := reducedSingularHomologySuccIso Zₘ 0
  let f := g ≫ TopCat.ofHom roundSphereToEquator
  let D := TopCat.diskBoundary.{0} 2
  let Y := TopCat.of roundSphereEquator
  let I := (reducedSingularHomologySphereIso Zₘ roundSphereEquatorBasis).hom
  let G := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
  have hn : (cmp.app D).hom ≫ G.map f = (H₁).map f ≫ (cmp.app Y).hom :=
    (cmp.hom.naturality f).symm
  have hnn : (cmp.app D).hom ≫ G.map f ≫ (cmp.app Y).inv ≫ I = (H₁).map f ≫ I := by
    erw [reassoc_of% hn, Iso.hom_inv_id_assoc]
  have hF : SSet.homologyMap (TopCat.toSSet.map (g ≫ TopCat.ofHom roundSphereToEquator)) Zₘ 1 =
      G.map f := rfl
  have hIn : (reducedSingularHomologyι Zₘ 1).app (TopCat.diskBoundary.{0} 2) =
      (cmp.app D).hom :=
    congrArg (fun α => α.app D) (reducedSingularHomologySuccIso_hom Zₘ 0).symm
  have hOut : roundSphereEquatorHomologyIso.hom = (cmp.app Y).inv ≫ I :=
    roundSphereEquatorHomologyIso_hom
  erw [hIn, hF, hOut, hnn, affineRoundSphere_negScale_equator_homology a ha g hg,
    Preadditive.comp_neg, Iso.inv_hom_id]

end JainFirst
