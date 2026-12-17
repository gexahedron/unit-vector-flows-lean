module
public import JainFirst.Unconditional.CompactChainMaps.Counts
public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactOrdinary
public import JainFirst.Pairwise.UpperHamiltonianStrips
public import JainFirst.Unconditional.CompactChainMaps.Upper
public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
public import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus

public import JainFirst.Unconditional.CompactCompositionFrames.ImageEnd
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application

/-! Finiteness of the actual isolated orbits after the outgoing upper-boundary isotopy. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option quotPrecheck false
set_option Elab.async false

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

open CompactCompositionFrames ContinuationWeight Analysis Native.StripAnalysis
  Pairwise.NativeBaseStage OrdinaryStage SelectedWeight StageRegularity
  RelativeIdentityRegularity Validation.OriginalCompactOutgoingUpper

open ContinuationEndpointCompactness

omit [DecidableEq E] in
theorem upper_orbit_finite (B P' : StripData (sphereProductForm (Dart E)))
    {L₀ L₁ : Set (Dart E → UnitSphere)} (h : OrbitFinite P' L₀ L₁) :
    OrbitFinite (upperFrameData B P' hσ) L₀ (chordFlow B 0 1 '' L₁) := by
  intro i o
  obtain ⟨i,rfl⟩ := (upperChordEquiv B P' hσ (L₀ := L₀) (L₁ := L₁)).surjective i
  obtain ⟨o,rfl⟩ := (upperChordEquiv B P' hσ (L₀ := L₀) (L₁ := L₁)).surjective o
  exact (upper_finite_isolated_iff B hσ).mp (h i o)

theorem ordinary_orbit_finite
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P δ) (hReg : AllStripsRegular G φ P hw) :
    OrbitFinite (P.data s) G.vertexConstraint (edgeStage s) :=
  (fixedCompact_ordinary_endpoint_finite G φ P hw
    (fun t ht i o u _ ↦ hReg t ht i o u) hPacket s).2

theorem image_orbit_finite
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P δ) (hReg : AllStripsRegular G φ P hw) :
    OrbitFinite (imageDatum G φ e hR P s) G.vertexConstraint (Y).support := by
  rw [← outgoing_upper_brane G φ hR small e s P,
    chordFinalLowerBrane_support, nativeStageBrane_support]
  exact upper_orbit_finite A (P.data (insert e s))
    (ordinary_orbit_finite G φ P (insert e s) hPacket hw hReg)

end JainFirst.Unconditional.CompactChainMaps
