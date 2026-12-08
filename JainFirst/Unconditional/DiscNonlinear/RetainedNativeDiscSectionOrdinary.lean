module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePhysicalPacketAxes
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePhysicalPacketTrace
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeakRegionReadback
import all JainFirst.Unconditional.DiscNonlinear.CompletedFacePhysicalPacket
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes

/-! The actual retained fixed-scale completed data on each original
ordinary face, with the literal moving-plane tube and original coefficients. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 45000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := Fibre) 4
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- Keep the selected native section together with the identity of its
actual compact tube in original stage geometry. -/
abbrev RetainedOrdinaryDiscEntry (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :=
  let axis := if s = ∅ then baseAxes G φ εL else axes
  let m := ordinaryDiscFaceCore a node hε
  {Q : RetainedNativeDiscSection (P.data s) x B₀ (nativeStageBrane s)
      (ordinaryPreglue a node hε) δ //
    ∃ T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m axis),
      Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axis m T}

/-- Keep the same original ordinary chart, spatial tube and operator
that were obtained at the actual face; transfer neither the representative
nor the original weight. This includes the empty stage. -/
theorem exists_retained_native_ordinary_disc_section {δ : ℝ}
    (hw : StageWeight G φ P δ) (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RetainedOrdinaryDiscEntry a node hε δ) := by
  obtain ⟨T, C, e, he, hReal, hCentre, hEnds, hDeriv⟩ :=
    exists_ordinary_disc_face_physical_packet_all_stages a node hε hw
  let axis := if s = ∅ then baseAxes G φ εL else axes
  let m := ordinaryDiscFaceCore a node hε
  refine ⟨⟨{
    chart := C.chart x x e
    tube := C.tube
    region_eq := rfl
    core_eq := rfl
    map_eq := rfl
    frame_eq := fun _ _ _ ↦ rfl
    zero_core := C.tube.zero_mem_core
    centre_eq := hCentre
    ends := hEnds
    original_boundary := ?_
    realized := hReal
    weak_section := ?_
    linearization := C.tube.spatialLinearization C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axis m (P.data s).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axis m (P.data s).complexStructure)
      C.principal_smooth C.residual_smooth
    linearization_eq := hDeriv }, ?_⟩⟩
  · intro b hb side u
    have h := coefficientSection_native_regional_trace C hw.1.le hb side u
    exact h
  · intro b hb
    exact C.tube.spatialOffsetSection_ae_original_pair_coefficients
      (P.data s) C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axis m (P.data s).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axis m (P.data s).complexStructure)
      C.principal_smooth C.residual_smooth C.background_mem C.coefficients e he b hb
  · exact ⟨T, C.compactTube_eq⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_native_ordinary_disc_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_native_ordinary_disc_section

end JainFirst.Unconditional.DiscNonlinear
