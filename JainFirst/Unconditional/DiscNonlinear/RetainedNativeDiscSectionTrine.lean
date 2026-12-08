module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePhysicalPacket
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore

/-! The fixed-scale local-S entry of the candidate retained disc family:
the original marked disc, original local packet, and actual tube. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open Analysis Pairwise.NativeBaseStage

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 55000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal original local-S evaluation fibre, expanded at the
published determinant Maslov rather than using a different class map. -/
abbrev RetainedOriginalTrineFaceFibre {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL)
    (a : HilbertParameters) (x : HamiltonianChord (F.data a) globalTrine globalEquators)
    (upper : Bool) :=
  TrineFace.Fibre F a x upper (trineNativeBoundaryMaslov upper)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}

/-- Keep the local S section and its actual compact tube identity
in the chosen literal trine transport. -/
abbrev RetainedTrineDiscEntry (b : RetainedOriginalTrineFaceFibre F a x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :=
  let f := TrineFace.preglue b node hε
  {Q : RetainedNativeDiscSection (F.data a) x (trineArcBrane false) (trineArcBrane true) f δ //
    ∃ T : StripProductTransport (trineSpatialIndexedMap f),
      Q.tube.compactTube = trineSpatialCompactTube f T}

/-- Keep the exact original local S section, tube, regional equation,
and derivative on the published original trine carrier. -/
theorem exists_retained_native_trine_disc_section
    {hεL : 0 < εL} {hπ : εL < Real.pi} {rate δ : ℝ}
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F a)
    (b : RetainedOriginalTrineFaceFibre F a x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RetainedTrineDiscEntry b node hε δ) := by
  let f := TrineFace.preglue b node hε
  obtain ⟨T⟩ := exists_trineSpatialTransport f (TrineFace.preglue_smooth b node hε)
  obtain ⟨c, -, hz, hm, hEnds, hBdry, hReal, -, -, -, ⟨L, hL⟩,
    S, hRegion, hCore, hMap, hFrame, hTube, hWeak⟩ :=
    TrineFace.exists_completed_trine_disc_face_physical_packet_with_weak_readback_using_transport
      b node hε hPacket T
  refine ⟨⟨{
    chart := c
    tube := S
    region_eq := hRegion
    core_eq := hCore
    map_eq := hMap
    frame_eq := hFrame
    zero_core := hz
    centre_eq := hm
    ends := hEnds
    original_boundary := ?_
    realized := hReal
    weak_section := hWeak
    linearization := L
    linearization_eq := hL }, ?_⟩⟩
  · intro b₁ hb side q
    cases side
    · exact hBdry b₁ hb false q
    · exact hBdry b₁ hb true q
  · exact ⟨T, hTube⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_native_trine_disc_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_native_trine_disc_section

end JainFirst.Unconditional.DiscNonlinear
