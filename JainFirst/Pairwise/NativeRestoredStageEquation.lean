module

public import JainFirst.Pairwise.NativeRestoredStageRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceInteriorRealization
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes

/-! The original physical equation of the same restored stage correction. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Iₛ" => sphereProductModel Dt

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

private theorem interior_recovery
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    ContDiffOn ℝ ∞ (B.coefficientSection.tube.fullBoundedValue b : Point → Fibre) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (B.nativeChart.map b)) Floer.openStrip ∧
      ∀ z ∈ Floer.openStrip, stripResidual (P.data stage) (B.nativeChart.map b) z = 0 := by
  have hbg := background_smooth G B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport
    B.coefficientSection.background B.coefficientSection.background_eq
  exact B.coefficientSection.tube.spatialOffsetSection_zero_actual_equation
    B.coefficientSection.background B.coefficientSection.domain B.coefficientSection.domain_open
    _ _ B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth
    (P.data stage) hδ.le B.offset B.offset_ae B.coefficientSection.background_mem
    (hbg.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)) B.coefficientSection.coefficients hb hz

/-- The literal same regional zero satisfies the original equation at
every point of the open strip, including its nonzero restored offset. -/
theorem restoredPreglue_zero_physical_equation
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    ∀ z ∈ Floer.openStrip, stripResidual (P.data stage) (B.nativeChart.map b) z = 0 :=
  (interior_recovery G φ B hδ b hb hz).2.2

/-- Every supplied zero of the retained family satisfies the same original
physical equation, with its datum, neck, frame, weight and map unchanged. -/
theorem retainedFrames_zero_physical_equation
    {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (R : ℝ) (hR : W.frames.start ≤ R)
    (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (hb : b ∈ (W.restored R hR).nativeChart.region)
    (hz : (W.restored R hR).nativeChart.sectionMap b = 0) :
    ∀ z ∈ Floer.openStrip,
      stripResidual (P.data stage) ((W.restored R hR).nativeChart.map b) z = 0 :=
  restoredPreglue_zero_physical_equation G φ (W.restored R hR) hw.1 b hb hz

end JainFirst.Pairwise.NativeRestoredStage
