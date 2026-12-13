module

public import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
public import JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Unconditional.ContinuationWeight.Interfaces

/-!
# An autonomous level on the outgoing compact middle datum

For a completed physical strip, use its actual input and output in the
transported ordinary spectral problem. The original signed square and both
flow keys are read at the very same index as its autonomous state derivative.
There is no assertion about an independently supplied chart or index.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.OrdinaryStage
  JainFirst.Validation.OriginalCompactOutgoingUpper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (edge : E) (stage : {s : Finset E // edge ∉ s})
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P₀ : OrdinaryStageFamily G φ axes F aL)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "OutTag" => (endIndex edge (Subtype.val stage) 0)
local notation "Vertex" => (graphBranes G φ Floer.V2.Label.vertex)
local notation "Upper" => (nativeTraceEndStageBrane hR small edge OutTag)
local notation "Middle" =>
  (JainFirst.Unconditional.CompactCompositionFrames.imageDatum G φ edge hR P₀ (Subtype.val stage))
local notation "Rails" => (stripLabels (BraneData.support Vertex) (BraneData.support Upper))

/-- The measured representative uses the negative output key first and
the positive input key second, for this same physical autonomous strip. -/
theorem outgoing_middle_autonomous_member {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    {i o : HamiltonianChord Middle G.vertexConstraint (Upper).support}
    (u : Strip Middle i o) :
    ∃ k : ℤ, AutonomousAt Vertex Upper δ u k ∧
      Represents Vertex Upper (endKey Middle o.val) (endKey Middle i.val)
        (signedSquareClass Rails false true u.map
          (fun t ↦ (graphBranes_support G φ Floer.V2.Label.vertex).symm.subset (u.atLower t))
          (fun t ↦ u.atUpper t)) k := by
  let _ : Nonempty (Dart E) := ⟨(edge, false)⟩
  let _ : (Vertex).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier :=
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
  let _ : (Upper).model.Boundaryless :=
    inferInstanceAs (nativeStageModel (insert edge stage.val)).Boundaryless
  let _ : IsManifold (Upper).model ∞ (Upper).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge OutTag).1
  have ends := outgoing_upper_spectra_and_jets G φ hR small edge stage.val P₀ hOrd
  obtain ⟨_, _, _, hp, _, hSp⟩ := ends.1 i
  obtain ⟨_, _, _, hm, _, hSm⟩ := ends.1 o
  obtain ⟨k, hk⟩ := autonomous_at Vertex Upper (P := Middle) (i := i) (o := o) (δ := δ)
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1
    (nativeTraceEndStageBrane_valid hR small edge OutTag).2.1
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl hp hm hSp hSm ends.2 u
  exact ⟨k, hk, autonomous_member Vertex Upper u
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl hk⟩

/-- info: 'JainFirst.Unconditional.FixedContinuationChain.Compact.outgoing_middle_autonomous_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_middle_autonomous_member

end JainFirst.Unconditional.FixedContinuationChain.Compact
