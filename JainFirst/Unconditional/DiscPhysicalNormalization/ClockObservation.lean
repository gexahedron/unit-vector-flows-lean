module

public import JainFirst.Unconditional.DiscPhysicalNormalization.MovingClockWindow
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockContinuity
public import JainFirst.Unconditional.DiscScaleFrames.Main

/-!
# The selected physical position and scale normalizations

Each normalization retains two compact moments against the actual node and scale
velocities. Their physical domain consists of maps with a continuous
inverse field in the original full tube. Their exact pullbacks are
continuous linear maps on the original measured source. The same chosen
reference window is physically dilated with the disc scale at every
positive scale and for every original face.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace
open JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Pos" => Ioi (0 : ℝ)

section Observations

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) {node : ℝ} (C : DiscClockCutoff side node)

/-- The two original physical moments, with the position row first and
the scale row second. -/
def discPhysicalObservation (hεL : 0 < εL) (hπ : εL < Real.pi) (a : Pos) :
    C₀(ClosedStripDomain, Fibre) →L[ℝ] (ℝ × ℝ) :=
  clockObservation discClockHilbertEmbedding
    (movingCompactDiscClock C R hεL hπ a 0)
    (movingCompactDiscClock C R hεL hπ a 1)

/-- Continuity uses a common compact bound for the moving test regions;
it holds on the entire positive scale axis. -/
theorem continuous_discPhysicalObservation (hεL : 0 < εL) (hπ : εL < Real.pi) :
    Continuous (discPhysicalObservation R C hεL hπ) := by
  apply continuous_clockObservation discClockHilbertEmbedding
    (fun a : Pos ↦ movingCompactDiscClock C R hεL hπ a 0)
    (fun a : Pos ↦ movingCompactDiscClock C R hεL hπ a 1)
    (discClockWindowBound node) (discClockWindowBound_compact node)
  · intro a
    exact movingDiscClock_uniformSupport C R a 0
  · intro a
    exact movingDiscClock_uniformSupport C R a 1
  · exact continuous_movingDiscClock C R hεL hπ 0
  · exact continuous_movingDiscClock C R hεL hπ 1

end Observations

section OriginalW

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (hεL : 0 < εL) (hπ : εL < Real.pi)
  (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
  (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ)

/-- The retained physical observation for the literal original W row. -/
def trineObservation (a : Pos) : C₀(ClosedStripDomain, Fibre) →L[ℝ] (ℝ × ℝ) :=
  discPhysicalObservation (W.trineFrames x side b) (discClockCutoff side node) hεL hπ a

/-- The exact pullback to the original measured source. -/
def trineNormalization (a : Pos) :
    FaceConformalW1p side node a.val δ
      (W.trineMeasured x side b node a.val a.property).native.chart.planes →L[ℝ] (ℝ × ℝ) :=
  pullback (W.trineMeasured x side b node a.val a.property)
    (trineObservation W hεL hπ x side b node a)

/-- This same kernel, with the inherited source norm, is the one retained
for all later inverse, correction and approaching-strip statements. -/
def trineNormalizationKernel (a : Pos) :
    Submodule ℝ (FaceConformalW1p side node a.val δ
      (W.trineMeasured x side b node a.val a.property).native.chart.planes) :=
  (trineNormalization W hεL hπ x side b node a).ker

theorem trineNormalizationKernel_closed (a : Pos) :
    IsClosed (trineNormalizationKernel W hεL hπ x side b node a :
      Set (FaceConformalW1p side node a.val δ
        (W.trineMeasured x side b node a.val a.property).native.chart.planes)) :=
  (trineNormalization W hεL hπ x side b node a).isClosed_ker

/-- The physical normalization is defined on physical maps by their
unique original inverse field, without a completed source preimage. -/
def trinePhysicalNormalization (a : Pos) :
    physicalDomain (W.trineMeasured x side b node a.val a.property).native.tube → ℝ × ℝ :=
  physicalPhase (W.trineMeasured x side b node a.val a.property).native.tube
    (trineObservation W hεL hπ x side b node a)

/-- Exact equality for every state in W's original full region. -/
theorem trinePhysicalNormalization_pullback (a : Pos)
    (u : FaceConformalW1p side node a.val δ
      (W.trineMeasured x side b node a.val a.property).native.chart.planes)
    (hu : u ∈ (W.trineMeasured x side b node a.val a.property).region) :
    trinePhysicalNormalization W hεL hπ x side b node a
      ⟨(W.trineMeasured x side b node a.val a.property).map u,
        measuredMap_mem_physicalDomain
          (W.trineMeasured x side b node a.val a.property) u hu⟩ =
      trineNormalization W hεL hπ x side b node a u :=
  physicalPhase_map (W.trineMeasured x side b node a.val a.property)
    (trineObservation W hεL hπ x side b node a) u hu

theorem trineNormalizationKernel_iff_physical_zero
    (a : Pos)
    (u : FaceConformalW1p side node a.val δ
      (W.trineMeasured x side b node a.val a.property).native.chart.planes)
    (hu : u ∈ (W.trineMeasured x side b node a.val a.property).region) :
    u ∈ trineNormalizationKernel W hεL hπ x side b node a ↔
      trinePhysicalNormalization W hεL hπ x side b node a
        ⟨(W.trineMeasured x side b node a.val a.property).map u,
          measuredMap_mem_physicalDomain
            (W.trineMeasured x side b node a.val a.property) u hu⟩ = 0 :=
  mem_pullback_ker_iff_physicalPhase_zero (W.trineMeasured x side b node a.val a.property)
    (trineObservation W hεL hπ x side b node a) u hu

/-- Operator-norm continuity under precisely the original local source
identifications, at an arbitrary strictly positive base scale. -/
theorem continuous_trineNormalization (hδ : 0 ≤ δ) (a₀ : Pos) :
    Continuous (fun a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood ↦
      (trineNormalization W hεL hπ x side b node a.val).comp
        (W.trineSourceMap x side b node hεL hπ a₀ hδ a).toContinuousLinearMap) := by
  exact continuous_varying_pullback_source
    (fun a : Pos ↦ W.trineMeasured x side b node a.val a.property) a₀
    (DiscScaleFrames.trineFrames W hδ hεL hπ x side b node a₀)
    (trineObservation W hεL hπ x side b node)
    (continuous_discPhysicalObservation (W.trineFrames x side b)
      (discClockCutoff side node) hεL hπ)

end OriginalW

end JainFirst.Unconditional.DiscPhysicalNormalization
