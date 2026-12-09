module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceOffset
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePhysicalPacketTrace
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeakRegionReadback
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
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

omit [Fintype V] [Fintype E] in
/-- Readout axes of the original data, including the unchanged empty
product. These define the actual Hamiltonian of every stage with a face. -/
def retainedNativeDiscAxes (G' : Graph V E) (φ' : ∀ v, Fin 3 ≃ G'.Incident v)
    (axes' : Dart E → Vec3) (eL : ℝ) (stage : Finset E) : Dart E → Vec3 :=
  if stage = ∅ then baseAxes G' φ' eL else axes'

theorem retainedNativeDiscAxes_hamiltonian {δ : ℝ} (hw : StageWeight G φ P δ)
    (x : mixedStageChord G (P.data s) s) :
    (P.data s).hamiltonian =
      (mixedStageRoundData (retainedNativeDiscAxes G φ axes εL s)).hamiltonian := by
  by_cases hs : s = ∅
  · rw [retainedNativeDiscAxes, ite_eq_left hs, hs]
    exact base_height G φ P
  · rw [retainedNativeDiscAxes, ite_eq_right hs]
    apply P.height s
    refine ⟨hs, ?_⟩
    rintro ⟨rfl, hd⟩
    exact (hw.2.2 hd).false x

variable (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)

local notation "m" => ordinaryDiscFaceCore a node hε
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s

/-- Exact ordinary stage section carrying the given physical transport
chosen before constructing this chart. The stipulated transport feeds
the tube's literal compact formula and all its coefficient data. -/
theorem exists_retained_native_ordinary_disc_section_using_transport {δ : ℝ}
    (hw : StageWeight G φ P δ)
    (T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m Aₓ)) :
    ∃ Q : RetainedNativeDiscSection (P.data s) x B₀ (nativeStageBrane s)
      (ordinaryPreglue a node hε) δ,
      Q.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₓ m T ∧
      Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₓ m T := by
  obtain ⟨C⟩ := ordinary_disc_face_coefficient_section_of_transport hw.1.le
    (retainedNativeDiscAxes_hamiltonian hw x) a node hε T
  obtain ⟨e, he⟩ := exists_ordinary_disc_face_exact_offset a node hε C
  refine ⟨{
    chart := C.chart x x e
    tube := C.tube
    region_eq := rfl
    core_eq := rfl
    map_eq := rfl
    frame_eq := fun _ _ _ ↦ rfl
    zero_core := C.tube.zero_mem_core
    centre_eq := C.map_zero.trans (ordinaryDiscFaceCore_map a node hε)
    ends := ?_
    original_boundary := ?_
    realized := C.chart_realized x x hw.1 e he
    weak_section := ?_
    linearization := C.tube.spatialLinearization C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m (P.data s).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ m (P.data s).complexStructure)
      C.principal_smooth C.residual_smooth
    linearization_eq := C.equation_hasFDerivAt_zero e }, rfl, C.compactTube_eq⟩
  · intro b t
    exact ⟨(C.ends_fixed b t).1.trans ((ordinaryPreglue_geometry a node hε).2.1 t),
      (C.ends_fixed b t).2.trans ((ordinaryPreglue_geometry a node hε).2.2.1 t)⟩
  · intro b hb side q
    exact coefficientSection_native_regional_trace C hw.1.le hb side q
  · intro b hb
    exact C.tube.spatialOffsetSection_ae_original_pair_coefficients
      (P.data s) C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m (P.data s).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ m (P.data s).complexStructure)
      C.principal_smooth C.residual_smooth C.background_mem C.coefficients e he b hb

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_native_ordinary_disc_section_using_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_native_ordinary_disc_section_using_transport

end JainFirst.Unconditional.DiscNonlinear
