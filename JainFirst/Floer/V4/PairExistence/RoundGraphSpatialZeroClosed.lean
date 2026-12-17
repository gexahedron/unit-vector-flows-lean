module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroInterior
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReferenceZero
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Closed-strip smoothness of all completed graph-strip zeros

The central residual vanishes on the exact background jet. Interior and
both adapted-edge arguments apply to the same continuous native state.
-/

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

/-- Every zero in the completed chart region has its true smooth
representative and physical map on the entire closed strip. -/
theorem roundGraph_spatialSection_zero_smooth_closedStrip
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
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip := by
  let g := roundGraphSpatialPrincipal G φ u A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ u A.complexStructure
  have hzero := roundGraphSpatial_reference_zero G φ A v T S hTube hmap hHeight
    background hJet U hF hbackground
  have hWeak := S.spatialSection_zero_isWeakCauchyRiemannOn background U hU g f hG hF
    hδ hbackground hzero b hb hsection
  have hboundary := roundGraphSpatial_weak_smooth_at_boundary G φ u T S hTube A hHeight
    hδ background hJet b hb hWeak
  have hinterior := roundGraph_spatialSection_zero_smooth_interior G φ A v T S hTube
    hmap hHeight hδ background hJet U hU hG hF hbackground b hb hsection
  have h (w : Point) (hw : w ∈ closedStrip) :
      ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip w ∧
        ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip w := by
    rcases w with ⟨s, t⟩
    change 0 ≤ t ∧ t ≤ 1 at hw
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · subst t
      exact hboundary false s
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · subst t
      exact hboundary true s
    have hw : (s, t) ∈ openStrip := ⟨h0, h1⟩
    have ho : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
    exact ⟨((hinterior.1 _ hw).contDiffAt (ho.mem_nhds hw)).contDiffWithinAt,
      ((hinterior.2 _ hw).contMDiffAt (ho.mem_nhds hw)).contMDiffWithinAt⟩
  exact ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩

end JainFirst.Floer.V4
