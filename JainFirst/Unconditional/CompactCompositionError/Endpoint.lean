module

public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! Transversality at the matched full chord suffices for the compact composition estimate. The two tails are compared on a fixed central window, where the original weight is bounded for any fixed positive exponent. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {E : Type} [Fintype E]
  {B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  (m : NondegenerateEnd B L₀ L₁)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

include m in
theorem rate_of_transverse : EndpointRateSupplier B L₀ L₁ 0 := by
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  intro K out s hExact lower upper i o hl hu u g hg
  obtain ⟨p,q,hp,hq,⟨W⟩⟩ :=
    exists_finalFrameWitness hσ B m.low m.high m.low_support m.high_support
      m.nondegenerate g out
  have hj := exists_compactContinuation_endJets_of_witness hσ m.low_support m.high_support
    m.nondegenerate.1 m.nondegenerate.2.1 out hExact hl hu u g hg hp hq W
  exact ⟨W.rate,W.rate_pos,W.rate_pos,hj.2⟩

theorem coordinates_exist (x : HamiltonianChord B L₀ L₁) :
    Nonempty (ChordFlowCoordinates B L₀ L₁ x.val
      (BoundaryCoordinates (Module.finrank ℝ m.low.modelSpace))) := by
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  exact nonempty_chordFlowCoordinates_of_nondegeneratePair B hσ m.nondegenerate
    m.low_support m.high_support x

/-- Fix this chart once at the matched chord, before choosing a neck or a strip. -/
def coordinates (x : HamiltonianChord B L₀ L₁) :
    ChordFlowCoordinates B L₀ L₁ x.val (BoundaryCoordinates (Module.finrank ℝ m.low.modelSpace)) :=
  Classical.choice (coordinates_exist m x)

end JainFirst.Unconditional.CompactCompositionError
