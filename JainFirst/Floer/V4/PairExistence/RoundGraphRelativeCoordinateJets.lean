module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeChordStratum
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoordinateJets
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialAmbientJetBound
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.Strip

/-! The actual off-center coordinate in the selected relative strip witness. -/

public noncomputable section

open Function Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  {A : RoundGraphRelativeHilbertPair G φ X Y Collar} {a : HilbertParameters}
  {input output : HamiltonianChord (A.data a) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {u : Strip (A.data a) input output} {δ : ℝ}
  (r : RoundGraphRelativeStripRegular G φ A a u δ)

local notation "v" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y r.reference
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "ι" => sphereProductInclusion (Dart E)
local notation "ξ" => r.chart.tube.fullBoundedValue r.coordinate

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- In the original chart supplied by generic regularity, the actual
off-center coordinate is smooth up to the edges and has bounded first
derivative. The second background is the exact one for the current strip. -/
theorem RoundGraphRelativeStripRegular.exists_coordinateFirstJet_bound
    (T' : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z) :
    ContDiffOn ℝ ∞ ξ closedStrip ∧
      ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C := by
  have hs := contDiffOn_roundGraphSpatial_fullBoundedValue
    G φ v₀ r.chart.transport r.chart.tube r.coordinate r.coordinate_core
  obtain ⟨M, hM, hB⟩ := exists_roundGraphSpatial_centreAmbient_deriv_bound G φ v T' background' hJet'
  have hCurrent : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap (r.chart.tube.map r.coordinate)) closedStrip z‖ ≤ M := by
    rw [r.actual_map]
    exact hB
  exact ⟨hs, exists_roundGraphSpatial_fullBoundedValue_deriv_bound
    G φ v₀ r.chart.transport r.chart.tube r.coordinate r.coordinate_core r.chart.tube_literal
    r.chart.background r.chart.background_jet r.chart.features r.chart.background_mem
    r.chart.domain M hM hCurrent⟩

end JainFirst.Floer.V4
