module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceOffset
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# Exact completed physical packets at the original ordinary disc faces

The source and target belong to the same original face, attachment
coordinate, positive scale and selected exponential weight. The offset
restores the genuine original Hamiltonian residual. The exact compactified
map retains both ends. The completed source is the original moving
Sobolev trace space; no uniform-in-scale norm statement is included.
-/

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

variable (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
local notation "m" => ordinaryDiscFaceCore a node hε
local notation "P₀[" k "]" => mixedStageCompatibleCoreSpatialPrincipal G φ k m (P.data s).complexStructure
local notation "R₀[" k "]" => mixedStageCompatibleCoreSpatialZerothResidual G φ k m (P.data s).complexStructure

/-- The exact full-state chart at the literal original fibre preglue. This
existential packet exposes its completed source, frame, coefficients and
weighted centre value without a second, parallel record of the same data. -/
def OrdinaryDiscFacePhysicalPacket (readAxes : Dart E → Vec3) (δ : ℝ) : Prop :=
  ∃ T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m readAxes),
    ∃ C : CoefficientSection G φ readAxes m T (P.data s) δ,
    ∃ e : Y, (e : Point → Fibre) =ᵐ[μ] (fun z ↦
      Real.exp (δ * |z.1|) • R₀[readAxes] (C.background z, 0)) ∧
    (C.chart x x e).SectionRealized (P.data s) x x B₀ (nativeStageBrane s) ∧
    C.tube.map 0 = ordinaryPreglue a node hε ∧
    (∀ b t, C.tube.map b (chordStart, t) = x.val t ∧
      C.tube.map b (chordFinish, t) = x.val t) ∧
    HasFDerivAt (C.equation e)
      (C.tube.spatialLinearization C.background C.domain C.domain_open
        P₀[readAxes] R₀[readAxes] C.principal_smooth C.residual_smooth) 0

/-- Construct the exact physical packet at the given original positive
scale and weight. The equality is for the datum's Hamiltonian itself. -/
theorem exists_ordinary_disc_face_physical_packet_of_hamiltonian
    {δ : ℝ} (hδ : 0 < δ) {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian) :
    OrdinaryDiscFacePhysicalPacket a node hε readAxes δ := by
  obtain ⟨T, ⟨C⟩⟩ :=
    exists_ordinary_disc_face_coefficient_section_of_hamiltonian hδ.le hH a node hε
  obtain ⟨e, he⟩ := exists_ordinary_disc_face_exact_offset a node hε C
  refine ⟨T, C, e, he, C.chart_realized x x hδ e he,
    C.map_zero.trans (ordinaryDiscFaceCore_map a node hε), ?_,
    C.equation_hasFDerivAt_zero e⟩
  intro b t
  exact ⟨(C.ends_fixed b t).1.trans ((ordinaryPreglue_geometry a node hε).2.1 t),
    (C.ends_fixed b t).2.trans ((ordinaryPreglue_geometry a node hε).2.2.1 t)⟩

/-- Every actual height-stage face, on its original common height datum. -/
theorem exists_ordinary_disc_face_physical_packet_height
    {δ : ℝ} (hw : StageWeight G φ P δ) (hs : HeightStage G s) :
    OrdinaryDiscFacePhysicalPacket a node hε axes δ :=
  exists_ordinary_disc_face_physical_packet_of_hamiltonian
    a node hε hw.1 (P.height s hs)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_disc_face_physical_packet_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_disc_face_physical_packet_height

end JainFirst.Unconditional.DiscNonlinear
