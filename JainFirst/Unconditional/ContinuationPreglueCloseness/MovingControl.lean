module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement
public import JainFirst.Unconditional.ContinuationChordMatching.Cylindrical

/-! The selected original moving cylindrical member supplies compact
endpoint targets, exact physical collars, the original escaping limits
and finite complete endpoint-chord sets. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer Floer.V4 NativeInterface.V2 Analysis _root_.JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge
  hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- Both-sign confinement for the original selected moving member. -/
def MovingBreakingConfinement (K : CylFamily) (c : HilbertParameters) : Prop :=
  NativeBreakingConfinement (K.family.data c) Lret (fun _ ↦ Uret)
    (fun _ ↦ Aret) (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret)

/-- Reuse the original cylindrical endpoint compactness and chord
theorems on the exact selected member and its prescribed moving track. -/
theorem movingBreakingConfinement (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret) :
    MovingBreakingConfinement hQ W s p b K c := by
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  refine nativeBreakingConfinement_of_originalEnds hf (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
    (fun _ ↦ Bret) hLLE
    (fun _ ↦ NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
    (fun input output positive ↦ ?_) (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
  · obtain ⟨δ,hδ,h⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c positive
    refine ⟨δ,hδ,?_⟩
    intro w a' ha A hA
    obtain ⟨σ,Z,v,hσ,-,-,hconc,hlim⟩ := h hδ le_rfl w a' ha hA
    exact ⟨σ,Z,v,hσ,hconc,hlim⟩
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c false
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c true

end JainFirst.Unconditional.ContinuationPreglueCloseness
