module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroClosed
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReferenceZero
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Actual smooth-core membership and physical equations for completed graph-strip zeros. -/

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

/-- Every actual completed zero lies in the original represented core and
solves the physical Hamiltonian strip equation, without a smoothness premise. -/
theorem roundGraph_spatialSection_zero_core_and_equation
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
    (hsection : S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF b = 0) :
    b ∈ S.core ∧ ∀ z ∈ openStrip, stripResidual A (S.map b) z = 0 := by
  have hξ := (roundGraph_spatialSection_zero_smooth_closedStrip G φ A v T S hTube hmap
    hHeight hδ background hJet U hU hG hF hbackground b hb hsection).1
  have hzero := roundGraphSpatial_reference_zero G φ A v T S hTube hmap hHeight
    background hJet U hF hbackground
  refine ⟨S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ, ?_⟩
  apply S.spatialSection_zero_stripResidual_of_contDiffOn A background U hU
    (roundGraphSpatialPrincipal G φ u A.complexStructure)
    (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF hδ hbackground hzero
    ?_ ?_ b hb hsection hξ
  · intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialPrincipal_eq_pair G φ u T S hTube A w (Ioo_subset_Icc_self hw) x hx
      (roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w x hx)
  · intro w hw x hx
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight w hw x hx
      (roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w x hx)

end JainFirst.Floer.V4
