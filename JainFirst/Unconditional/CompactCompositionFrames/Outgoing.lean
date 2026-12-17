module

public import JainFirst.Unconditional.CompactCompositionFrames.ImageEnd
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application

/-! The actual outgoing middle problem has the transported ordinary Hamiltonian, the original lower graph and the full physical outgoing upper brane. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Floer.V4 JainFirst.Floer.V4.UpperTransport JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Unconditional.OrdinaryStage JainFirst.NativeInterface.V2

set_option synthInstance.maxHeartbeats 260000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (e : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "i₀" => (insert e s,true)
local notation "A" => outgoingIsotopy hR small e (P.data (insert e s))
local notation "Y" => nativeTraceEndStageBrane hR small e (insert e s,true)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

def imageDatum := upperFrameData A (P.data (insert e s)) hσ

theorem upper_embedding :
    (Y).embedding = chordFlow A 0 1 ∘ (nativeStageBrane (insert e s)).embedding := by
  have he : chordFlow A 0 1 = ⇑(nativeTraceEdgeEndHomeomorph hR small e) :=
    congrArg (fun i : (Dart E → UnitSphere) ≃ₜ (Dart E → UnitSphere) ↦ ⇑i)
      (outgoingIsotopy_homeomorph hR small e (P.data (insert e s)))
  rw [he]
  rfl

theorem outgoing_transverse :
    NondegeneratePair (I₀ := (B₀).model) (I₁ := (Y).model)
      (imageDatum G φ e hR P s) (hσ).isNondegenerate (B₀).embedding (Y).embedding
      (chordFlow (imageDatum G φ e hR P s) 0) := by
  have hL : (hσ).isNondegenerate.IsLagrangianEmbedding (Y).model (Y).embedding :=
    nativeTraceEndStageParam_isLagrangianEmbedding hR small e i₀
  rw [upper_embedding G φ e hR P s] at hL ⊢
  exact image_nondegenerate A (P.data (insert e s)) hσ
    (stage_nondegeneratePair G φ P (insert e s)) hL

def outgoing_end :
    NondegenerateEnd (imageDatum G φ e hR P s) G.vertexConstraint (Y).support where
  low := B₀
  high := Y
  low_boundaryless := ContinuationChordEnds.vertexBrane_boundaryless (G := G) (φ := φ)
  high_boundaryless := ContinuationChordEnds.traceBrane_boundaryless (hR := hR) (edge := e) i₀
  low_manifold := ContinuationChordEnds.vertexBrane_isManifold (G := G) (φ := φ)
  high_manifold := ContinuationChordEnds.traceBrane_isManifold (hR := hR) (edge := e) i₀
  low_support := ContinuationChordEnds.vertexBrane_support_eq
  high_support := rfl
  nondegenerate := outgoing_transverse G φ e hR P s

end JainFirst.Unconditional.CompactCompositionFrames
