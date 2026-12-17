module

public import JainFirst.Pairwise.TrineNativeClassArea
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.Native.BlockC2RelativeLinearity
public import JainFirst.EquatorAreaSymmetry
public import JainFirst.StripPrismRelativeArea
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineNativeClassArea
import all JainFirst.Pairwise.StripNativeLabelledClass
import all JainFirst.EquatorRelativeArea
import all JainFirst.TrineRelativeArea
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Relative periods on the literal native trine labels

The native labelled area restricts to the trine relative integration pairing
and to the sum of the three round equator pairings. Thus every relative disc
on either actual label has area in `2πℤ`. The equator comparison uses smooth
projections of the literal pair; it does not identify a class by its area.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "T" => (Circle × (Circle × Circle))
local notation "W" => (EuclideanSpace ℝ (Fin 1) ×
  (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
local notation "IW" => 𝓘(ℝ, W)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩

local instance : ChartedSpace W T :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) T)

local instance : SigmaCompactSpace globalEquators := by
  have : CompactSpace globalEquators := isCompact_iff_compactSpace.mp isCompact_globalEquators
  infer_instance

private theorem nativeClassUnrelabel_disc_trine
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine).singularHomology Zₘ 2)) :
    nativeClassUnrelabel globalTrine globalEquators
        (PolygonClass.disc (X := TopCat.of TrineProduct)
          (stripLabels globalTrine globalEquators) false B) =
      PolygonClass.disc (X := TopCat.of TrineProduct)
        (nativeTwoLabels globalTrine globalEquators) 0 B := by
  rw [nativeClassUnrelabel, polygonClass_map_disc]
  have hpair : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id TrineProduct))
      (nativeClassUnrelabel_mapsTo globalTrine globalEquators false) =
        𝟙 (TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine) :=
    TopPair.ofSubsetMap_id _
  erw [hpair, TopPair.singularHomologyMap_id]
  rfl

private theorem nativeClassUnrelabel_disc_equator
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2)) :
    nativeClassUnrelabel globalTrine globalEquators
        (PolygonClass.disc (X := TopCat.of TrineProduct)
          (stripLabels globalTrine globalEquators) true B) =
      PolygonClass.disc (X := TopCat.of TrineProduct)
        (nativeTwoLabels globalTrine globalEquators) 1 B := by
  rw [nativeClassUnrelabel, polygonClass_map_disc]
  have hpair : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id TrineProduct))
      (nativeClassUnrelabel_mapsTo globalTrine globalEquators true) =
        𝟙 (TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators) :=
    TopPair.ofSubsetMap_id _
  erw [hpair, TopPair.singularHomologyMap_id]
  rfl

/-- Restriction to the literal lower label is the actual trine relative area. -/
theorem trineNativeClassArea_disc_trine
    (B : IntegralTrineRelativeSecondHomology) :
    trineNativeClassArea (PolygonClass.disc (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) false B) = trineRelativeArea B := by
  let := trineLabelCharts
  let := trineLabel_isManifold
  let := trineLabel_sigmaCompact
  unfold trineNativeClassArea nativeClassArea
  rw [LinearMap.comp_apply, nativeClassUnrelabel_disc_trine, PolygonClass.areaEvaluation_disc]
  rfl

private theorem globalEquatorParam_eq_roundCircle (w : Circle) :
    globalEquatorParam w = roundCircleInclusion w⁻¹ := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [roundCircleInclusion, OnePoint.coe_homeomorphSphere, ofLp_toLp,
    OnePoint.sphereCoords_coe]
  ext i
  fin_cases i <;>
    norm_num [globalEquatorParam, equatorialLinearIsometry, Circle.normSq_coe] <;> ring

private def equatorFactor (i : Fin 3) : TrineProduct → UnitSphere :=
  ![Prod.fst, Prod.fst ∘ Prod.snd, Prod.snd ∘ Prod.snd] i

private theorem equatorFactor_smooth (i : Fin 3) :
    ContMDiff I₃ (𝓡 2) ∞ (equatorFactor i) := by
  fin_cases i
  · exact contMDiff_fst
  · exact contMDiff_fst.comp contMDiff_snd
  · exact contMDiff_snd.comp contMDiff_snd

private def equatorCircle (i : Fin 3) (p : globalEquators) : Circle := by
  let := globalEquatorCharts
  exact (![Prod.fst, Prod.fst ∘ Prod.snd, Prod.snd ∘ Prod.snd] i
    (torusLabelDiffeomorph.symm p))⁻¹

private theorem equatorCircle_smooth (i : Fin 3) :
    letI := globalEquatorCharts
    ContMDiff Iₜ (𝓡 1) ∞ (equatorCircle i) := by
  let := globalEquatorCharts
  have := isManifold_torus
  have h (i : Fin 3) : ContMDiff IW (𝓡 1) ∞
      (![Prod.fst, Prod.fst ∘ Prod.snd, Prod.snd ∘ Prod.snd] i : T → Circle) := by
    rw [← productTorusModel_eq]
    fin_cases i
    · exact contMDiff_fst
    · exact contMDiff_fst.comp contMDiff_snd
    · exact contMDiff_snd.comp contMDiff_snd
  exact ((h i).comp torusLabelDiffeomorph.symm.contMDiff).inv

private theorem equator_factor_square (i : Fin 3) :
    equatorFactor i ∘ (Subtype.val : globalEquators → TrineProduct) =
      roundCircleInclusion ∘ equatorCircle i := by
  let := globalEquatorCharts
  rw [globalEquator_val_eq]
  funext p
  fin_cases i <;>
    simp [equatorFactor, equatorCircle, globalTorusParam, globalEquatorParam_eq_roundCircle]

private def equatorFactorForm (i : Fin 3) : SmoothTwoForm I₃ TrineProduct :=
  SmoothForm.mpullback (equatorFactor i) (equatorFactor_smooth i) sphereAreaForm

private theorem equatorFactorForm_closed (i : Fin 3) :
    mextDeriv (equatorFactorForm i).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    (isSymplectic_sphereAreaForm.isClosed.mpullback _ (equatorFactor_smooth i))

private theorem equatorFactorForm_vanish (i : Fin 3) :
    letI := globalEquatorCharts
    mpullback Iₜ I₃ (Subtype.val : globalEquators → TrineProduct)
      (equatorFactorForm i).val = 0 := by
  let := globalEquatorCharts
  rw [equatorFactorForm, SmoothForm.coe_mpullback,
    ← mpullback_comp (globalEquator_val_isSmoothEmbedding.contMDiff.mdifferentiable (by simp))
      ((equatorFactor_smooth i).mdifferentiable (by simp)), equator_factor_square,
    mpullback_comp ((equatorCircle_smooth i).mdifferentiable (by simp))
      (smooth_roundCircleInclusion.mdifferentiable (by simp)),
    circle_pullback_area, mpullback_zero]

private theorem equatorFactorForm_sum :
    equatorFactorForm 0 + equatorFactorForm 1 + equatorFactorForm 2 = trineProductForm := by
  rw [trineProductForm, SmoothTwoForm.prod_def, SmoothTwoForm.prod_def, map_add,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  exact add_assoc _ _ _

/-- Actual integration on the native upper label with its product circle atlas. -/
def nativeEquatorRelativeArea :
    ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2) →ₗ[ℤ] ℝ := by
  let := globalEquatorCharts
  let := globalEquatorCharts_isManifold
  let := trineLabel_sigmaCompact 1
  exact (relativeArea globalEquator_val_isSmoothEmbedding.contMDiff Topology.IsEmbedding.subtypeVal
    trineProductForm trineProductForm_closed globalEquator_val_mpullback_eq_zero).hom

private def equatorFactorPair (i : Fin 3) :
    TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators ⟶ roundCirclePair := by
  let := globalEquatorCharts
  exact continuousRelativePairMap globalEquator_val_isSmoothEmbedding.contMDiff
    Topology.IsEmbedding.subtypeVal smooth_roundCircleInclusion embedding_roundCircleInclusion
    (equatorFactor_smooth i) (equatorCircle_smooth i) (equator_factor_square i)

private theorem equator_factor_area (i : Fin 3)
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2)) :
    letI := globalEquatorCharts
    letI := globalEquatorCharts_isManifold
    letI := trineLabel_sigmaCompact 1
    relativeArea globalEquator_val_isSmoothEmbedding.contMDiff Topology.IsEmbedding.subtypeVal
      (equatorFactorForm i) (equatorFactorForm_closed i) (equatorFactorForm_vanish i) B =
      roundArea (TopPair.singularHomologyMap (equatorFactorPair i) Zₘ 2 B) := by
  let := globalEquatorCharts
  let := globalEquatorCharts_isManifold
  let := trineLabel_sigmaCompact 1
  have h := relativeArea_naturality globalEquator_val_isSmoothEmbedding.contMDiff
    Topology.IsEmbedding.subtypeVal smooth_roundCircleInclusion embedding_roundCircleInclusion
    (equatorFactor_smooth i) (equatorCircle_smooth i) (equator_factor_square i)
    (equatorFactorForm i) (equatorFactorForm_closed i) (equatorFactorForm_vanish i)
    sphereAreaForm sphere_area_closed circle_pullback_area (by
      rw [equatorFactorForm, SmoothForm.coe_mpullback])
  exact (ConcreteCategory.congr_hom h B).symm

/-- The native equator relative pairing is the sum of its three actual projected pairings. -/
private theorem nativeEquatorRelativeArea_sum
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2)) :
    nativeEquatorRelativeArea B =
      ∑ i : Fin 3, roundArea (TopPair.singularHomologyMap (equatorFactorPair i) Zₘ 2 B) := by
  let := globalEquatorCharts
  let := globalEquatorCharts_isManifold
  let := trineLabel_sigmaCompact 1
  have hc01 : mextDeriv (equatorFactorForm 0 + equatorFactorForm 1).val = 0 :=
    (SmoothForm.isClosed_def _).mp
      (((SmoothForm.isClosed_def _).mpr (equatorFactorForm_closed 0)).add
        ((SmoothForm.isClosed_def _).mpr (equatorFactorForm_closed 1)))
  have hv01 : mpullback Iₜ I₃ (Subtype.val : globalEquators → TrineProduct)
      (equatorFactorForm 0 + equatorFactorForm 1).val = 0 := by
    rw [SmoothForm.add_toRoughForm, mpullback_add,
      equatorFactorForm_vanish 0, equatorFactorForm_vanish 1, add_zero]
  unfold nativeEquatorRelativeArea
  simp only [← equatorFactorForm_sum]
  rw [relativeArea_add _ _ _ _ hc01 (equatorFactorForm_closed 2) hv01
    (equatorFactorForm_vanish 2),
    relativeArea_add _ _ _ _ (equatorFactorForm_closed 0) (equatorFactorForm_closed 1)
      (equatorFactorForm_vanish 0) (equatorFactorForm_vanish 1)]
  rw [equator_factor_area, equator_factor_area, equator_factor_area, Fin.sum_univ_three]

private theorem roundArea_period (B : ↥(roundCirclePair.singularHomology Zₘ 2)) :
    ∃ k : ℤ, roundArea B = (2 * Real.pi) * k := by
  let a := TopPair.singularHomologyMap roundCirclePairIso.inv Zₘ 2 B
  have ha : equatorRelativeArea a = roundArea B := by
    change roundArea (TopPair.singularHomologyMap roundCirclePairIso.hom Zₘ 2
      (TopPair.singularHomologyMap roundCirclePairIso.inv Zₘ 2 B)) = _
    apply congrArg roundArea
    rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
      TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  refine ⟨hemisphereDegree false a + hemisphereDegree true a, ?_⟩
  rw [← ha, equatorRelativeArea_eq_hemisphereDegrees, Int.cast_add]

/-- The literal native equator has the round hemisphere period `2π`. -/
theorem nativeEquatorRelativeArea_period
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2)) :
    ∃ k : ℤ, nativeEquatorRelativeArea B = (2 * Real.pi) * k := by
  choose k hk using fun i : Fin 3 ↦
    roundArea_period (TopPair.singularHomologyMap (equatorFactorPair i) Zₘ 2 B)
  refine ⟨∑ i, k i, ?_⟩
  rw [nativeEquatorRelativeArea_sum]
  simp only [hk, Int.cast_sum, Finset.mul_sum]

/-- Restriction to the literal upper label is its actual product equator area. -/
theorem trineNativeClassArea_disc_equator
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators).singularHomology Zₘ 2)) :
    trineNativeClassArea (PolygonClass.disc (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) true B) = nativeEquatorRelativeArea B := by
  let := trineLabelCharts
  let := trineLabel_isManifold
  let := trineLabel_sigmaCompact
  unfold trineNativeClassArea nativeClassArea
  rw [LinearMap.comp_apply, nativeClassUnrelabel_disc_equator, PolygonClass.areaEvaluation_disc]
  rfl

/-- Every relative class on either actual native label has area in `2πℤ`. -/
theorem trineNativeClassArea_disc_period (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators j)).singularHomology Zₘ 2)) :
    ∃ k : ℤ, trineNativeClassArea (PolygonClass.disc (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) j B) = (2 * Real.pi) * k := by
  cases j
  · refine ⟨∑ i, trineIntersection B i, ?_⟩
    rw [trineNativeClassArea_disc_trine, trineRelativeArea_eq_intersection_sum, Int.cast_sum]
  · rw [trineNativeClassArea_disc_equator]
    exact nativeEquatorRelativeArea_period B

end JainFirst.Pairwise.TrineAmbient
