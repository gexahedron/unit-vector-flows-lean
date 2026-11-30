module

public import JainFirst.Floer.V4.PairExistence.SpatialStripInteriorRegularity
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialJetRegularity
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Interior smoothness for the actual selected graph-strip section

The genuine feature jet supplies the smooth background, the geometric tube
supplies the coefficient domain and almost-complex identity, and the central
strip equation supplies the vanishing reference residual. Thus each completed
zero has both smooth coordinate values and a smooth physical map in the interior.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block (closedStrip_subset_closure)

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
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "L" Z => V2.decoratedLabels G Z
local notation "σ" => sphereProductForm D
local notation "u" => HeightGraphStripMap.ofStrip G X Y (P₀ := A) v

/-- Every zero of the actual geometric section is smooth in the strip
interior, in both its native coordinate and physical target. -/
theorem roundGraph_spatialSection_zero_smooth_interior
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
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) openStrip := by
  let g := roundGraphSpatialPrincipal G φ u A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ u A.complexStructure
  have h0 : EqOn (fun z ↦ f (background z, 0)) (fun _ ↦ 0) openStrip := by
    intro w hw
    change roundGraphSpatialZerothResidual G φ u A.complexStructure (background w, 0) = 0
    rw [hJet w (Ioo_subset_Icc_self hw)]
    have hc := roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w 0
      (mem_ball_self S.radius_pos)
    exact (roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight w hw 0
      (mem_ball_self S.radius_pos) hc).trans
        (S.pairZerothResidualInFrame_eq_zero_of_strip A v hmap hw)
  have hfcont : ContinuousOn (fun z ↦ f (background z, 0)) closedStrip :=
    hF.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hbackground (subset_closure (mem_range_self _)), mem_ball_self S.radius_pos⟩)
  have hzero : ∀ z ∈ closedStrip, f (background z, 0) = 0 :=
    h0.of_subset_closure hfcont continuousOn_const (fun _ hz ↦ Ioo_subset_Icc_self hz)
      closedStrip_subset_closure
  have hvalue := S.spatialSection_zero_contDiffOn_interior background U hU g f hG hF
    hδ hbackground (contDiffOn_roundGraphSpatialJetBackground_open G φ u T background hJet)
    hzero b hb hsection (fun w hw ↦
      roundGraphSpatialPrincipal_fullBoundedValue_sq G φ u T S hTube A background hJet hb w
        (Ioo_subset_Icc_self hw))
  refine ⟨hvalue, ?_⟩
  have hc := S.tube_smooth.comp
    ((contDiff_id.contDiffOn.prodMk hvalue).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) openStrip
      (closedStrip ×ˢ ball (0 : Fibre) S.radius) from
        fun w hw ↦ ⟨Ioo_subset_Icc_self hw, S.value_ball hb (closedStripValuePoint w)⟩)
  apply hc.congr
  intro w hw
  change stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w)
  rw [S.stripMap_eq_tube hb (Ioo_subset_Icc_self hw), S.fullBoundedValue_apply]
  exact congrArg (fun x ↦ S.tube (w, S.value b x))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm

end JainFirst.Floer.V4
