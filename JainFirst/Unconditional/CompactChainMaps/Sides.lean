module
public import JainFirst.Unconditional.CompactChainMaps.Wind
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Pairwise.GraphVertexNativeMaslov
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Pairwise.MixedStageMaslovSections

public import JainFirst.Unconditional.FixedContinuationEnergy.FlowCalibration
public import JainFirst.Unconditional.FixedContinuationEnergy.Stage
public import JainFirst.Pairwise.OutgoingEdgeHamiltonian
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.NativeInterface.V2.Data

/-! The two embedded supports used by every compact comparison have even winding. -/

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


theorem vertex_even : EvenWinding Vertex := by
  apply winding_of_support (hL := ContinuationChordEnds.vertexBrane_support_eq (G := G) (φ := φ))
    (hU := graphBranes_valid G φ Floer.V2.Label.vertex)
  intro z
  exact graphVertexNativeMaslov_even G φ z

include G φ in
theorem stage_even (s : Finset E) : EvenWinding (nativeStageBrane s) := by
  apply winding_of_support (hL := nativeStageBrane_support s) (hU := nativeStageBrane_valid s)
  intro z
  change Even (mixedStageDiscMaslov G φ (some s) z)
  rw [mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]
  exact even_two_mul _
include G φ P in
theorem trace_even (i : Finset E × Bool) :
    EvenWinding (nativeTraceEndStageBrane hR hsmall e i) := by
  rcases i with ⟨s,_|_⟩
  · exact stage_even G φ s
  rw [outgoing_eq hR hsmall e P s]
  let T := rotationLift e P hR hsmall
  let h := nativeStageBrane_valid s
  exact flow_even_winding _ _ (moving_valid T _ h 1)
    (flow_even_winding T _ h (stage_even G φ s))

end JainFirst.Unconditional.FixedContinuationEnergy
