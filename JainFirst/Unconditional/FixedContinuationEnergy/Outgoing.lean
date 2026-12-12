module

public import JainFirst.Unconditional.FixedContinuationEnergy.FlowCalibration
public import JainFirst.Unconditional.FixedContinuationEnergy.Stage
public import JainFirst.Pairwise.OutgoingEdgeHamiltonian
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.NativeInterface.V2.Data

/-! The upper endpoint of the trace uses the given rotation followed by
the inverse shear. The equality holds on the entire stage embedding. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Target" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "ωD" => sphereProductForm Dt
local notation "hωD" => sphereProductForm_isSymplectic Dt
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex

open ContinuationWeight

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
  (P : StripData (sphereProductForm (Dart E)))

theorem outgoing_eq (s : Finset E) :
    nativeTraceEndStageBrane hR hsmall e (s,true) =
      chordFinalLowerBrane (inverseShearLift e P hR hsmall)
        (chordFinalLowerBrane (rotationLift e P hR hsmall) (nativeStageBrane s)) := by
  have he : nativeTraceEdgeEndMap hR hsmall e =
      chordFlow (inverseShearLift e P hR hsmall) 0 1 ∘
        chordFlow (rotationLift e P hR hsmall) 0 1 := by
    funext x
    exact ((edgeLift_homotopy e P hR hsmall 1 x).trans
      (nativeTraceEdgeEndHomotopy_one hR hsmall e x)).symm
  unfold nativeTraceEndStageBrane nativeTraceEndStageParam
  simp only [he]
  rfl

include G φ P in
theorem trace_calibrated (i : Finset E × Bool) :
    Calibrated (nativeTraceEndStageBrane hR hsmall e i) := by
  rcases i with ⟨s,_|_⟩
  · exact stage_calibrated G φ s
  rw [outgoing_eq hR hsmall e P s]
  let T := rotationLift e P hR hsmall
  let h := nativeStageBrane_valid s
  exact flow_calibrated _ _ (moving_valid T _ h 1)
    (flow_calibrated T _ h (stage_calibrated G φ s))

end JainFirst.Unconditional.FixedContinuationEnergy
