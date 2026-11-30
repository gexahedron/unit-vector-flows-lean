module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# The actual central graph-strip residual on the closed strip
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

/-- The actual finite-jet residual vanishes at the central strip, with its
exact value at both edges supplied by continuity. -/
theorem roundGraphSpatial_reference_zero
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hmap : S.map 0 = v.map)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (U : Set Jets)
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U) :
    ∀ w ∈ closedStrip, roundGraphSpatialZerothResidual G φ u A.complexStructure (background w, 0) = 0 := by
  let f := roundGraphSpatialZerothResidual G φ u A.complexStructure
  have h0 : EqOn (fun w ↦ f (background w, 0)) (fun _ ↦ 0) openStrip := by
    intro w hw
    change roundGraphSpatialZerothResidual G φ u A.complexStructure (background w, 0) = 0
    rw [hJet w (Ioo_subset_Icc_self hw)]
    have hc := roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w 0
      (mem_ball_self S.radius_pos)
    exact (roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight w hw 0
      (mem_ball_self S.radius_pos) hc).trans
        (S.pairZerothResidualInFrame_eq_zero_of_strip A v hmap hw)
  have hfcont : ContinuousOn (fun w ↦ f (background w, 0)) closedStrip :=
    hF.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hbackground (subset_closure (mem_range_self _)), mem_ball_self S.radius_pos⟩)
  exact h0.of_subset_closure hfcont continuousOn_const (fun _ hw ↦ Ioo_subset_Icc_self hw)
    closedStrip_subset_closure

end JainFirst.Floer.V4
