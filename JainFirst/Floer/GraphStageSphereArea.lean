module

public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.J0TriangleSphereArea
import all JainFirst.J0TriangleSphereArea
import all JainFirst.RelativeAreaValues
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport

/-!
# Actual sphere periods from the original graph-stage area pairing

Integrate the original smooth sphere against a normalized smooth integral
source cycle and pass its actual absolute class to any original stage pair.
The previously proved stage integration formula computes the same physical
area. At the all-antidiagonal stage its degrees are even, giving the `4π`
sphere period and the sharp tame sphere gap without a Chern calibration.
-/

public noncomputable section

open CategoryTheory Classical Complex Filter Function HomologicalComplex Manifold
open MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial Topology TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.GraphCoefficients.NativeStageSupport
open JainFirst.Pairwise.GraphCoefficients.NativeStageArea
open JainFirst.SphereAreaComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E]
  {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

/-- The physical area of the original sphere equals the actual stage
area pairing of its original absolute class mapped into the stage pair.
The smooth representative alone supplies this identity. -/
theorem graphStageSphere_area_eq_absolute_relativeArea (s : Finset E)
    (u : HolomorphicSphere J) :
    ∃ a : IntegralSecondHomology (Dart E → UnitSphere),
      u.area (sphereProductForm (Dart E)) =
        nativeStageSupportArea s ((stagePair s).singularHomologyπ Zₘ 2 a) := by
  have : IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := inferInstance
  let := nativeStageSupportCharts s
  let := nativeStageSupport_isManifold s
  let := nativeStageSupport_sigmaCompactSpace s
  obtain ⟨z, hz⟩ := exists_normalized_cycle
  let a := ContinuousMap.singularHomologyMap ℤ 2 ⟨u.val, u.property.1.continuous⟩
    ((smoothSingularHomologyIso 𝓘(ℝ, ℂ) (OnePoint ℂ) Zₘ 2).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, ℂ) (OnePoint ℂ) : SSet).chainComplex Zₘ).homologyπ 2 z))
  refine ⟨a, ?_⟩
  rw [HolomorphicSphere.area,
    ← integral_eq_affine_area (sphereProductForm (Dart E)) u.property.1]
  have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
    (support_inclusion_smooth s) Topology.IsEmbedding.subtypeVal
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero s) u.property.1 z
  change nativeStageSupportArea s ((stagePair s).singularHomologyπ Zₘ 2 a) = _ at hperiod
  rw [hperiod]
  simpa only [SmoothForm.coe_mpullback] using
    integral_eq_cycle z hz (SmoothForm.mpullback u.val u.property.1 (sphereProductForm (Dart E)))

/-- The original round-product sphere area is an integer multiple of
`4π`, by the actual all-antidiagonal stage integration pairing. -/
theorem graphStageSphere_area_mem_four_pi (u : HolomorphicSphere J) :
    ∃ n : ℤ, u.area (sphereProductForm (Dart E)) = (4 * Real.pi) * (n : ℝ) := by
  obtain ⟨a, ha⟩ := graphStageSphere_area_eq_absolute_relativeArea Finset.univ u
  let B := (stagePair (Finset.univ : Finset E)).singularHomologyπ Zₘ 2 a
  refine ⟨∑ e : E, stageDiagonalDegree Finset.univ e (Finset.mem_univ e) B, ?_⟩
  rw [ha, nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees]
  simp_rw [graphStageDegrees_of_mem Finset.univ _ (Finset.mem_univ _)]
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- Any nonconstant sphere for any tame structure on the original
graph product has physical area at least `4π`. -/
theorem graphStageSphere_four_pi_le_area_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (u : HolomorphicSphere J) (hu : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area (sphereProductForm (Dart E)) := by
  obtain ⟨n, hn⟩ := graphStageSphere_area_mem_four_pi u
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos u hJ hu
  rw [hn] at hp ⊢
  have hnR : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right hp (by positivity)
  have hnI : (0 : ℤ) < n := by exact_mod_cast hnR
  have hge : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  nlinarith [Real.pi_pos]

end JainFirst.Floer.V4
