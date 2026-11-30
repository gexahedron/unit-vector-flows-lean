module

public import JainFirst.EquatorTorusHomology
public import JainFirst.RelativeAreaValues
public import JainFirst.RiemannSphereRoundTangent
import all JainFirst.RelativeAreaValues
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# The relative round area of the equator

Transport the integration pairing for the smooth circle embedding to
the Riemann sphere pair. The ambient sphere class is the sum of the two
positive hemisphere classes. Its checked smooth representative fixes the
sum of the two periods.
-/

public noncomputable section

open CategoryTheory Metric Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "ℤₘ" => ModuleCat.of ℤ ℤ
local notation "ℝₘ" => ModuleCat.of ℤ ℝ
local notation "Iℝ" => 𝓘(ℝ, ℂ)

private def roundCircleInclusion (w : Circle) : UnitSphere := OnePoint.homeomorphSphere (w : ℂ)

private theorem smooth_roundCircleInclusion : ContMDiff (𝓡 1) (𝓡 2) ∞ roundCircleInclusion := by
  have h : ContMDiff Iℝ Iℝ ∞ ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hcoe : ContMDiff (𝓡 1) Iℝ ∞ (fun w : Circle ↦ (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have he : roundCircleInclusion = roundRiemannSphere ∘
      (((↑) : ℂ → OnePoint ℂ) ∘ fun w : Circle ↦ (w : ℂ)) := by
    funext w
    exact (roundRiemannSphere_apply ((w : ℂ) : OnePoint ℂ)).symm
  rw [he]
  exact (roundRiemannSphere.contMDiff.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).comp (h.comp hcoe)

private theorem embedding_roundCircleInclusion : Topology.IsEmbedding roundCircleInclusion :=
  OnePoint.homeomorphSphere.isEmbedding.comp (
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.comp Topology.IsEmbedding.subtypeVal)

private abbrev roundCirclePair : TopPair.{0} :=
  TopPair.of (X := TopCat.of UnitSphere) (A := TopCat.of Circle)
    (TopCat.ofHom ⟨roundCircleInclusion, smooth_roundCircleInclusion.continuous⟩)
    embedding_roundCircleInclusion

private def roundCirclePairIso : equatorSpherePair ≅ roundCirclePair := by
  refine (TopPair.ofSubsetIso (X := TopCat.of (OnePoint ℂ)) (Y := TopCat.of UnitSphere)
    (B := sphereEquator) (B' := Set.range roundCirclePair.map) OnePoint.homeomorphSphere ?_) ≪≫
    (TopPair.isoOfSubsetRange roundCirclePair).symm
  intro x
  change (∃ w : Circle, ((w : ℂ) : OnePoint ℂ) = x) ↔
    ∃ w : Circle, OnePoint.homeomorphSphere ((w : ℂ) : OnePoint ℂ) = OnePoint.homeomorphSphere x
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, congrArg OnePoint.homeomorphSphere hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, OnePoint.homeomorphSphere.injective hw⟩⟩

private theorem roundCirclePairIso_hom_fst :
    TopPair.Hom.fst roundCirclePairIso.hom =
      TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)) := by
  unfold roundCirclePairIso
  erw [Iso.trans_hom, TopPair.Hom.fst_comp, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst]
  change TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)) ≫
    TopPair.Hom.fst roundCirclePair.isoOfSubsetRange.inv = _
  rw [TopPair.isoOfSubsetRange_inv_fst]
  exact Category.comp_id (TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)))

private theorem circle_pullback_area :
    mpullback (𝓡 1) (𝓡 2) roundCircleInclusion sphereAreaForm.val = 0 := by
  funext w
  apply ContinuousAlternatingMap.eq_zero_of_finrank_lt
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < Fintype.card (Fin 2)
  simp

private theorem sphere_area_closed : mextDeriv sphereAreaForm.val = 0 :=
  mextDeriv_eq_zero_of_finrank_le (by simp) _

private abbrev roundArea :
    roundCirclePair.singularHomology ℤₘ 2 ⟶ ℝₘ :=
  relativeArea smooth_roundCircleInclusion embedding_roundCircleInclusion sphereAreaForm
    sphere_area_closed circle_pullback_area

/-- Integration of the round form on the sphere relative to its equator. -/
def equatorRelativeArea : equatorSpherePair.singularHomology ℤₘ 2 ⟶ ℝₘ :=
  TopPair.singularHomologyMap roundCirclePairIso.hom ℤₘ 2 ≫ roundArea

/-- The positive sphere generator, transported to the Riemann sphere. -/
def equatorRiemannSphereClass : IntegralSecondHomology (OnePoint ℂ) :=
  ContinuousMap.singularHomologyMap ℤ 2 (OnePoint.homeomorphSphere.symm :
    C(UnitSphere, OnePoint ℂ)) (sphereTwoHomologyIso.inv 1)

private theorem round_homology_riemannSphereClass :
    ContinuousMap.singularHomologyMap ℤ 2 (OnePoint.homeomorphSphere :
        C(OnePoint ℂ, UnitSphere)) equatorRiemannSphereClass = sphereTwoHomologyIso.inv 1 := by
  unfold equatorRiemannSphereClass
  rw [← ContinuousMap.singularHomologyMap_comp]
  have h : (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)).comp
      (OnePoint.homeomorphSphere.symm : C(UnitSphere, OnePoint ℂ)) = ContinuousMap.id _ :=
    ContinuousMap.ext OnePoint.homeomorphSphere.apply_symm_apply
  rw [h, ContinuousMap.singularHomologyMap_id]

/-- The two complex-oriented hemisphere classes add up to the positive sphere class. -/
theorem standardHemisphere_sum_eq_sphereImage :
    (EquatorDisc.standard false 1).relClass + (EquatorDisc.standard true 1).relClass =
      equatorSpherePair.singularHomologyπ ℤₘ 2 equatorRiemannSphereClass := by
  apply hemisphereDegree_ext
  intro b
  rw [map_add, hemisphereDegree_absolute, round_homology_riemannSphereClass,
    Iso.inv_hom_id_apply]
  cases b <;> erw [EquatorDisc.hemisphereDegree_standard, EquatorDisc.hemisphereDegree_standard] <;>
    simp

private theorem roundArea_sphereClass :
    roundArea (roundCirclePair.singularHomologyπ ℤₘ 2 (sphereTwoHomologyIso.inv 1)) =
      4 * Real.pi := by
  obtain ⟨z, hz, hi⟩ := exists_smoothSphereCycle_area
  have h := relativeArea_singularHomologyπ_map_of_smooth_cycle
    smooth_roundCircleInclusion embedding_roundCircleInclusion sphereAreaForm
    sphere_area_closed circle_pullback_area (B := 𝓡 2) (g := id) contMDiff_id z
  rw [hz] at h
  have h' : roundArea (roundCirclePair.singularHomologyπ ℤₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.id _) (sphereTwoHomologyIso.inv 1))) =
      integrationIntCochain (mpullback (𝓡 2) (𝓡 2) id sphereAreaForm.val) _ := h
  rw [ContinuousMap.singularHomologyMap_id, mpullback_id, hi] at h'
  exact h'

/-- The periods of the two positive hemisphere classes sum to the normalized sphere area. -/
theorem equatorRelativeArea_sum :
    equatorRelativeArea (EquatorDisc.standard false 1).relClass +
      equatorRelativeArea (EquatorDisc.standard true 1).relClass = 4 * Real.pi := by
  rw [← map_add, standardHemisphere_sum_eq_sphereImage, equatorRelativeArea,
    ← ConcreteCategory.comp_apply, ← Category.assoc, ← TopPair.singularHomologyπ_naturality,
    roundCirclePairIso_hom_fst, Category.assoc, ConcreteCategory.comp_apply]
  change roundArea (roundCirclePair.singularHomologyπ ℤₘ 2
    (ContinuousMap.singularHomologyMap ℤ 2 (OnePoint.homeomorphSphere :
      C(OnePoint ℂ, UnitSphere)) equatorRiemannSphereClass)) = _
  rw [round_homology_riemannSphereClass, roundArea_sphereClass]

/-- The relative area formula follows once the two hemisphere periods are identified
by equatorial symmetry. -/
theorem equatorRelativeArea_eq_of_hemisphere_symmetry
    (hsym : equatorRelativeArea (EquatorDisc.standard false 1).relClass =
      equatorRelativeArea (EquatorDisc.standard true 1).relClass)
    (a : ↥(equatorSpherePair.singularHomology ℤₘ 2)) :
    equatorRelativeArea a =
      2 * Real.pi * ((hemisphereDegree false a : ℝ) + (hemisphereDegree true a : ℝ)) := by
  have ha := equatorRelativeArea_sum
  have h₀ : equatorRelativeArea (EquatorDisc.standard false 1).relClass = 2 * Real.pi := by
    linarith
  have h₁ : equatorRelativeArea (EquatorDisc.standard true 1).relClass = 2 * Real.pi := by
    linarith
  conv_lhs =>
    rw [eq_hemisphereDegree_zsmul_standard a, map_add, map_zsmul, map_zsmul, h₀, h₁,
      ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [smul_eq_mul]
  ring

end JainFirst
