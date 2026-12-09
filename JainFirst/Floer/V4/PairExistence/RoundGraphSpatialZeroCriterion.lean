module

public import JainFirst.Floer.V4.PairExistence.SpatialStripZeroOfEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReferenceZero
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Native strips with a regional tube map give zeros of the actual completed section. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

variable (A : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E)))
  {input output : HamiltonianChord (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) A (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (v : Floer.Strip (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) A
    (L₀ := V2.decoratedLabels G X) (L₁ := V2.decoratedLabels G Y) input output)

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
    (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v)))
  {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v) T))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D
local notation "u" => HeightGraphStripMap.ofStrip G X Y (P₀ := A) v

/-- Native smoothness recovers the true coordinate value and the native
physical equation then forces the same completed section to vanish. -/
theorem roundGraph_spatialSection_zero_of_native_map
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hmap : S.map 0 = v.map)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (hδ : 0 ≤ δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4) (hb : b ∈ S.region)
    (w : Floer.Strip A input output) (hw : w.map = S.map b) :
    b ∈ S.core ∧ S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF b = 0 := by
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip := by
    rw [← hw]
    exact w.smooth
  have hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip :=
    fun z hz ↦ roundGraphSpatialTube_fullBoundedValue_contDiffWithinAt G φ u T S hTube hb hz
      (hSmooth z hz)
  have hzero := roundGraphSpatial_reference_zero G φ A v T S hTube hmap hHeight
    background hJet U hF hbackground
  refine ⟨S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ, ?_⟩
  refine S.spatialSection_eq_zero_of_stripResidual A background U hU
    (roundGraphSpatialPrincipal G φ u A.complexStructure)
    (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF hδ hbackground hzero
    ?_ ?_ b hb hξ ?_
  · intro z hz x hx
    rw [hJet z (Ioo_subset_Icc_self hz)]
    exact roundGraphSpatialPrincipal_eq_pair G φ u T S hTube A z (Ioo_subset_Icc_self hz) x hx
      (roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube z x hx)
  · intro z hz x hx
    rw [hJet z (Ioo_subset_Icc_self hz)]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight z hz x hx
      (roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube z x hx)
  · intro z hz
    rw [← hw]
    exact w.equation z hz

end JainFirst.Floer.V4
