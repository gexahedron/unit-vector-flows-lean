module

public import JainFirst.EquatorRelativeArea
import all JainFirst.EquatorRelativeArea
import all JainFirst.RelativeArea
import all JainFirst.EquatorTorusHomology
import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
import Mathlib.Tactic.FinCases

/-!
# Interchanging the hemisphere periods

The reciprocal Möbius transformation is unitary and interchanges the two
complex-oriented standard discs. Its action on the smooth relative chain
complex preserves the area cochain.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Matrix TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "ℤₘ" => ModuleCat.of ℤ ℤ
local notation "ℝₘ" => ModuleCat.of ℤ ℝ
local notation "Iℝ" => 𝓘(ℝ, ℂ)

private def reciprocalMatrix : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

private def reciprocal (x : OnePoint ℂ) : OnePoint ℂ := reciprocalMatrix • x

private theorem reciprocal_apply_coe (z : ℂ) :
    reciprocal (z : OnePoint ℂ) = OnePoint.invChart.symm z :=
  (OnePoint.invChart_symm_eq_smul z).symm

private theorem smooth_reciprocal : ContMDiff Iℝ Iℝ ∞ reciprocal :=
  contMDiff_const_smul reciprocalMatrix

private theorem reciprocal_preserves_fubiniStudy :
    mpullback Iℝ Iℝ reciprocal OnePoint.fubiniStudyForm.val = OnePoint.fubiniStudyForm.val := by
  rw [← SmoothForm.coe_mpullback reciprocal smooth_reciprocal OnePoint.fubiniStudyForm]
  have h : SmoothForm.mpullback reciprocal smooth_reciprocal OnePoint.fubiniStudyForm =
      OnePoint.fubiniStudyForm := by
    apply (OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_exists_star_mul_self_eq_scalar
      reciprocalMatrix).2
    refine ⟨1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reciprocalMatrix, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg Subtype.val h

private def roundReciprocal : UnitSphere → UnitSphere :=
  roundRiemannSphere ∘ reciprocal ∘ roundRiemannSphere.symm

private theorem smooth_roundReciprocal : ContMDiff (𝓡 2) (𝓡 2) ∞ roundReciprocal :=
  (roundRiemannSphere.contMDiff.of_le le_top).comp
    (smooth_reciprocal.comp (roundRiemannSphere.symm.contMDiff.of_le le_top))

private theorem smooth_circleInv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle ↦ w⁻¹) := by
  have he : (fun w : Circle ↦ w⁻¹) = (conjSphere : Circle → Circle) := by
    funext w
    exact Subtype.ext ((Circle.coe_inv_eq_conj w).trans (coe_conjSphere w).symm)
  rw [he]
  exact contMDiff_conjSphere

private theorem roundReciprocal_circle (w : Circle) :
    roundReciprocal (roundCircleInclusion w) = roundCircleInclusion w⁻¹ := by
  simp [roundReciprocal, roundCircleInclusion, reciprocal_apply_coe,
    OnePoint.invChart_symm_of_ne_zero (Circle.coe_ne_zero w)]

private theorem roundReciprocal_preserves_area :
    mpullback (𝓡 2) (𝓡 2) roundReciprocal sphereAreaForm.val = sphereAreaForm.val := by
  have hf := roundRiemannSphere.contMDiff.mdifferentiable (by simp)
  have hg := roundRiemannSphere.symm.contMDiff.mdifferentiable (by simp)
  have hr := smooth_reciprocal.mdifferentiable (by simp)
  have hR : roundReciprocal = (roundRiemannSphere ∘ reciprocal) ∘ roundRiemannSphere.symm := rfl
  rw [hR, mpullback_comp hg (hf.comp hr), mpullback_comp hr hf,
    mpullback_roundRiemannSphere_sphereAreaForm]
  change mpullback (𝓡 2) Iℝ roundRiemannSphere.symm
    (mpullback Iℝ Iℝ reciprocal ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)) = _
  rw [mpullback_smul, reciprocal_preserves_fubiniStudy]
  change mpullback (𝓡 2) Iℝ roundRiemannSphere.symm
    ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).val = _
  rw [← mpullback_roundRiemannSphere_sphereAreaForm, ← mpullback_comp hg hf]
  rw [show (roundRiemannSphere ∘ roundRiemannSphere.symm : UnitSphere → UnitSphere) = id
    from funext roundRiemannSphere.apply_symm_apply, mpullback_id]

private def reciprocalPairMap : roundCirclePair ⟶ roundCirclePair :=
  TopPair.ofHom (TopCat.ofHom ⟨roundReciprocal, smooth_roundReciprocal.continuous⟩)
    (TopCat.ofHom ⟨fun w : Circle ↦ w⁻¹, smooth_circleInv.continuous⟩)
    (TopCat.ext fun w ↦ (roundReciprocal_circle w).symm)

private abbrev S := smoothRelativePair smooth_roundCircleInclusion embedding_roundCircleInclusion

private def reciprocalSmoothPairMap : S ⟶ S :=
  SSetPair.homMk
    (smoothSingularSubcomplexMap _ smooth_circleInv)
    (smoothSingularSubcomplexMap _ smooth_roundReciprocal) (by
      change smoothSingularSubcomplexMap _ smooth_circleInv ≫
        smoothSingularSubcomplexMap _ smooth_roundCircleInclusion =
        smoothSingularSubcomplexMap _ smooth_roundCircleInclusion ≫
          smoothSingularSubcomplexMap _ smooth_roundReciprocal
      rw [← smoothSingularSubcomplexMap_comp, ← smoothSingularSubcomplexMap_comp]
      congr 1
      exact funext fun w ↦ (roundReciprocal_circle w).symm)

private theorem invariant_relativeHomologyFunctional (P : SSetPair.{0}) (F : P ⟶ P)
    (c : (P.right.chainComplex ℤₘ).X 2 ⟶ ℝₘ)
    (hsub : (SSet.chainComplexMap P.hom ℤₘ).f 2 ≫ c = 0)
    (hclosed : (P.right.chainComplex ℤₘ).d 3 2 ≫ c = 0)
    (hF : (SSet.chainComplexMap F.right ℤₘ).f 2 ≫ c = c) :
    SSetPair.homologyMap F ℤₘ 2 ≫ relativeHomologyFunctional P 2 c hsub hclosed =
      relativeHomologyFunctional P 2 c hsub hclosed := by
  have hπ := congrArg (fun q ↦ q.f 2) (SSetPair.chainComplexπ_naturality ℤₘ F)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hπ
  have he : (SSetPair.chainComplexMap F ℤₘ).f 2 ≫ relativeCochain P 2 c hsub =
      relativeCochain P 2 c hsub := by
    apply (cancel_epi ((P.chainComplexπ ℤₘ).f 2)).mp
    rw [← Category.assoc, ← hπ, Category.assoc, chainComplexπ_comp_relativeCochain, hF]
  apply (cancel_epi ((P.chainComplex ℤₘ).homologyπ 2)).mp
  change (P.chainComplex ℤₘ).homologyπ 2 ≫ homologyMap (SSetPair.chainComplexMap F ℤₘ) 2 ≫ _ = _
  rw [homologyπ_naturality_assoc, homologyπ_comp_relativeHomologyFunctional,
    cyclesMap_i_assoc, he]

private theorem reciprocal_preserves_relative_area :
    TopPair.singularHomologyMap reciprocalPairMap ℤₘ 2 ≫ roundArea = roundArea := by
  let cmp : S.homology ℤₘ 2 ≅ roundCirclePair.singularHomology ℤₘ 2 :=
    smoothRelativeHomologyIso smooth_roundCircleInclusion embedding_roundCircleInclusion
  let F := reciprocalSmoothPairMap
  have hc : SSetPair.homologyMap F ℤₘ 2 ≫ cmp.hom =
      cmp.hom ≫ TopPair.singularHomologyMap reciprocalPairMap ℤₘ 2 := by
    change SSetPair.homologyMap F ℤₘ 2 ≫ SSetPair.homologyMap
        (smoothRelativeForgetful smooth_roundCircleInclusion embedding_roundCircleInclusion) ℤₘ 2 =
      SSetPair.homologyMap
        (smoothRelativeForgetful smooth_roundCircleInclusion embedding_roundCircleInclusion) ℤₘ 2 ≫
        SSetPair.homologyMap (TopPair.toSSetPair.map reciprocalPairMap) ℤₘ 2
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]
    congr 1
    apply SSetPair.forget.map_injective
    apply Arrow.hom_ext
    · exact smoothSingularSubcomplexMap_ι smooth_circleInv
    · exact smoothSingularSubcomplexMap_ι smooth_roundReciprocal
  apply (cancel_epi cmp.hom).mp
  rw [← Category.assoc, ← hc, Category.assoc]
  change _ ≫ (smoothRelativeHomologyIso _ _).hom ≫ relativeArea _ _ _ _ _ =
    (smoothRelativeHomologyIso _ _).hom ≫ relativeArea _ _ _ _ _
  rw [smoothRelativeHomologyIso_hom_comp_relativeArea]
  unfold smoothRelativeArea
  apply invariant_relativeHomologyFunctional
  change (SSet.chainComplexMap (smoothSingularSubcomplexMap _ smooth_roundReciprocal) ℤₘ).f 2 ≫
    integrationIntCochain sphereAreaForm.val = _
  rw [integrationIntCochain_naturality smooth_roundReciprocal, roundReciprocal_preserves_area]

/-- The two positive hemisphere classes have equal relative area. -/
theorem equatorRelativeArea_hemisphere_symmetry :
    equatorRelativeArea (EquatorDisc.standard false 1).relClass =
      equatorRelativeArea (EquatorDisc.standard true 1).relClass := by
  let f := (EquatorDisc.standard false 1).pairMap ≫ roundCirclePairIso.hom
  let g := (EquatorDisc.standard true 1).pairMap ≫ roundCirclePairIso.hom
  have he : f ≫ reciprocalPairMap = g := by
    apply TopPair.hom_ext_of_fst
    ext z
    simp only [f, g, TopPair.Hom.fst_comp, TopCat.comp_app, roundCirclePairIso_hom_fst,
      EquatorDisc.pairMap_fst_apply, EquatorDisc.standard_apply, Circle.coe_one, one_mul]
    change roundReciprocal (OnePoint.homeomorphSphere
      ((hemisphereChart false).symm (diskComplexParameter z))) =
      OnePoint.homeomorphSphere ((hemisphereChart true).symm (diskComplexParameter z))
    simp [roundReciprocal, hemisphereChart, reciprocal_apply_coe]
  have h := congrArg (fun a ↦ (a ≫ roundArea) complexOrientedDiskClass)
    (TopPair.singularHomologyMap_comp f ℤₘ reciprocalPairMap 2)
  rw [he, Category.assoc, reciprocal_preserves_relative_area] at h
  simpa only [equatorRelativeArea, EquatorDisc.relClass, f, g,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply] using h.symm

/-- The round relative area is (2\pi) times the sum of the two hemisphere degrees. -/
theorem equatorRelativeArea_eq_hemisphereDegrees
    (a : ↥(equatorSpherePair.singularHomology ℤₘ 2)) :
    equatorRelativeArea a =
      2 * Real.pi * ((hemisphereDegree false a : ℝ) + (hemisphereDegree true a : ℝ)) :=
  equatorRelativeArea_eq_of_hemisphere_symmetry equatorRelativeArea_hemisphere_symmetry a

/-- Relative area for the sum of the round forms on the product. -/
def equatorTorusRelativeArea (n : ℕ) : (equatorTorusPair n).singularHomology ℤₘ 2 ⟶ ℝₘ :=
  ModuleCat.ofHom (∑ i : Fin n, equatorRelativeArea.hom.comp
    (TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2).hom)

/-- In the product the relative area is the sum of the hemisphere areas with multiplicity. -/
theorem equatorTorusRelativeArea_eq_sum {n : ℕ} (a : EquatorTorusH₂ n) :
    equatorTorusRelativeArea n a =
      2 * Real.pi * ∑ v : Fin n × Bool, (torusHemisphereDegree v a : ℝ) := by
  let f (i : Fin n) : EquatorTorusH₂ n →ₗ[ℤ] ℝ :=
    equatorRelativeArea.hom.comp
      (TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2).hom
  change (∑ i, f i) a =
    (2 * Real.pi) * ∑ v : Fin n × Bool, (torusHemisphereDegree v a : ℝ)
  rw [LinearMap.sum_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b : ↥(equatorSpherePair.singularHomology ℤₘ 2) :=
    TopPair.singularHomologyMap (equatorTorusProjection i) ℤₘ 2 a
  rw [Fintype.sum_bool]
  change equatorRelativeArea b =
    2 * Real.pi * ((hemisphereDegree true b : ℝ) + (hemisphereDegree false b : ℝ))
  simpa only [add_comm (hemisphereDegree false b : ℝ) (hemisphereDegree true b : ℝ)]
    using equatorRelativeArea_eq_hemisphereDegrees b

end JainFirst
