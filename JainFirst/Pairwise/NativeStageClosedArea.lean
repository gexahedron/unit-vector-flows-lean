module

public import JainFirst.Pairwise.NativeStageActualArea
public import JainFirst.Pairwise.NativeGraphBackground
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
import JainFirst.StripCompactnessRelativeCyclesCore
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Actual area and integral degree on closed labelled compact-stage classes

The actual native support atlases define product-form area on finite families of compact stage
labels. The existing graph branes give their original integer degrees. Derived individual-label
integration and the closed-class disc decomposition prove the total formula; the vertex,
planar, image and energy-family attachments remain separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Pairwise.GraphCoefficients.NativeStageArea

open Floer NativeStageSupport
open JainFirst.Unconditional.Extraction.EnergyArea
open scoped BigOperators ContDiff Manifold

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (stages : ι → Finset E)

/-- Literal compact-stage supports, keeping distinct source labels distinct. -/
def compactStageLabels (j : ι) : Set (Ambient E) := edgeStage (stages j)

/-- Actual integration of the original product form on the actual native
labelled stages, using the product atlas constructed from each native carrier. -/
def compactStageFamilyArea :
    PolygonClass (TopCat.of (Ambient E)) (compactStageLabels stages) →ₗ[ℤ] ℝ := by
  letI (j : ι) :
      ChartedSpace
        (ModelProd (ModelPi fun _ : (↑(stages j) : Type) ↦ EuclideanSpace ℝ (Fin 2))
          (ModelPi fun _ : StageEquatorDart (stages j) ↦ EuclideanSpace ℝ (Fin 1)))
        (compactStageLabels stages j) := nativeStageSupportCharts (stages j)
  letI (j : ι) : IsManifold (nativeStageModel (stages j)) ∞
      (compactStageLabels stages j) := nativeStageSupport_isManifold (stages j)
  letI (j : ι) : SigmaCompactSpace (compactStageLabels stages j) :=
    nativeStageSupport_sigmaCompactSpace (stages j)
  exact areaEvaluationFamily (compactStageLabels stages) (fun j ↦ nativeStageModel (stages j))
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (fun j ↦ support_inclusion_smooth (stages j))
    (fun j ↦ support_form_zero (stages j))

/-- Restriction of the already chosen graph background branes. No integer is
selected from an area value and no independent lift is chosen. -/
def compactStageFamilyDegrees :
    PolygonClass (TopCat.of (Ambient E)) (compactStageLabels stages) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (compactStageLabels stages) (fun j ↦ branes G φ (some (stages j)))

def compactStageFamilyTotalDegree :
    PolygonClass (TopCat.of (Ambient E)) (compactStageLabels stages) →ₗ[ℤ] ℤ :=
  (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ)).comp
    (compactStageFamilyDegrees G φ stages)

omit [DecidableEq E] [Fintype ι] in
theorem compactStageFamilyDegrees_disc (j : ι)
    (B : ↥((stagePair (stages j)).singularHomology Zₘ 2)) :
    compactStageFamilyDegrees G φ stages
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (compactStageLabels stages) j B) =
        stageDegrees (stages j) B := by
  rw [compactStageFamilyDegrees, PolygonClass.evaluate_disc]
  exact branes_evaluate G φ (some (stages j)) B

omit [DecidableEq E] [Fintype ι] in
theorem compactStageFamilyTotalDegree_disc (j : ι)
    (B : ↥((stagePair (stages j)).singularHomology Zₘ 2)) :
    compactStageFamilyTotalDegree G φ stages
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (compactStageLabels stages) j B) =
        ∑ e : E, stageDegrees (stages j) B e := by
  change (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ))
    (compactStageFamilyDegrees G φ stages _) = _
  rw [compactStageFamilyDegrees_disc, LinearMap.sum_apply]
  rfl

omit [Fintype ι] in
/-- The single-label normalization is derived from actual form integration and
the actual native parametrizations, rather than supplied as a certificate. -/
theorem compactStageFamilyArea_disc (j : ι)
    (B : ↥((stagePair (stages j)).singularHomology Zₘ 2)) :
    compactStageFamilyArea stages
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (compactStageLabels stages) j B) =
      (2 * Real.pi) * ((∑ e : E, stageDegrees (stages j) B e : ℤ) : ℝ) := by
  let (j : ι) :
      ChartedSpace
        (ModelProd (ModelPi fun _ : (↑(stages j) : Type) ↦ EuclideanSpace ℝ (Fin 2))
          (ModelPi fun _ : StageEquatorDart (stages j) ↦ EuclideanSpace ℝ (Fin 1)))
        (compactStageLabels stages j) := nativeStageSupportCharts (stages j)
  let (j : ι) : IsManifold (nativeStageModel (stages j)) ∞
      (compactStageLabels stages j) := nativeStageSupport_isManifold (stages j)
  let (j : ι) : SigmaCompactSpace (compactStageLabels stages j) :=
    nativeStageSupport_sigmaCompactSpace (stages j)
  rw [compactStageFamilyArea, areaEvaluationFamily_disc]
  exact nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees (stages j) B

omit [Fintype E] [DecidableEq E] in
/-- The actual dart-sphere ambient is simply connected, including an empty dart type. -/
theorem compactStageAmbient_simplyConnected : SimplyConnectedSpace (Ambient E) := by
  let : SimplyConnectedSpace UnitSphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  apply (simply_connected_iff_unique_homotopic (Dart E → UnitSphere)).2
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  let : Subsingleton (Path.Homotopic.Quotient x y) :=
    ⟨fun p q ↦ by
      rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
      congr 1
      funext d
      exact Subsingleton.elim _ _⟩
  exact ⟨uniqueOfSubsingleton ⟦Path.pi (fun d ↦ PathConnectedSpace.somePath (x d) (y d))⟧⟩

/-- Every closed actual labelled compact-stage class has physical area `2π`
times its already chosen native total degree. The only class hypothesis is
zero complete boundary; no holomorphic representative is needed. -/
theorem compactStageFamilyArea_eq_two_pi_mul_totalDegree (j₀ : ι)
    (a : PolygonClass (TopCat.of (Ambient E)) (compactStageLabels stages))
    (ha : PolygonClass.boundary (X := TopCat.of (Ambient E))
      (compactStageLabels stages) a = 0) :
    compactStageFamilyArea stages a =
      (2 * Real.pi) * (compactStageFamilyTotalDegree G φ stages a : ℝ) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of (Ambient E)) (compactStageLabels stages)
    (fun _ ↦ NativeTorusWeights.nativePole false) j₀ a ha
  rw [hz, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [compactStageFamilyTotalDegree_disc]
  exact compactStageFamilyArea_disc stages j (z j)

/-- In particular, equal complete native boundary chains give the exact
degree formula for the physical area difference on this same stage family. -/
theorem compactStageFamilyArea_sub_eq_two_pi_mul_degree_sub (j₀ : ι)
    (a b : PolygonClass (TopCat.of (Ambient E)) (compactStageLabels stages))
    (hab : PolygonClass.boundary (X := TopCat.of (Ambient E)) (compactStageLabels stages) a =
      PolygonClass.boundary (X := TopCat.of (Ambient E)) (compactStageLabels stages) b) :
    compactStageFamilyArea stages a - compactStageFamilyArea stages b =
      (2 * Real.pi) *
        ((compactStageFamilyTotalDegree G φ stages a -
          compactStageFamilyTotalDegree G φ stages b : ℤ) : ℝ) := by
  have hz : PolygonClass.boundary (X := TopCat.of (Ambient E))
      (compactStageLabels stages) (a-b) = 0 := by rw [map_sub, hab, sub_self]
  simpa only [map_sub] using
    compactStageFamilyArea_eq_two_pi_mul_totalDegree G φ stages j₀ (a-b) hz

end JainFirst.Pairwise.GraphCoefficients.NativeStageArea
