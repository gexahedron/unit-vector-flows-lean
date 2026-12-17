module

public import JainFirst.Pairwise.NativeRestoredStageEnergy
public import JainFirst.Floer.V4.PairExistence.SpatialStripRadialHomotopy
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.MixedStageSpatialPlanes
import all JainFirst.Floer.StripCore

/-!
# Native strips from the original restored ordinary-stage zeros

Every zero in the full original completed region has its literal native
strip, including the complete original chord paths and both curved branes.
The original weight, restored offset, chosen frame and radius are unchanged.
Radial contraction in that same tube preserves the signed integral class.
These are universal properties of supplied zeros; existence of a zero is
the separate nonlinear correction problem.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

local notation "Labels" => stripLabels G.vertexConstraint (edgeStage stage)

/-- Every state of the unchanged original region retains the two complete
curved boundary traces, even when the state is not a zero. -/
theorem restoredPreglue_region_boundary
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 ≤ δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (side : Bool) (c : ChordInterval) :
    B.nativeChart.map b (c, if side then chordFinish else chordStart) ∈ Labels side := by
  have hTrace (s : ℝ) :
      stripMap (B.nativeChart.map b) (s, if side then 1 else 0) ∈ Labels side := by
    apply B.coefficientSection.tube.stripMap_mem_originalTrace_of_region hδ hb Labels
    intro a r x _hx hPlane
    have h := trace G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport
      B.coefficientSection.tube B.coefficientSection.compactTube_eq a r x hPlane
    change _ ∈ (mixedStageBoundaryBrane G φ stage a).support at h
    cases a
    · change _ ∈ (graphBranes G φ Floer.V2.Label.vertex).support at h
      rw [graphBranes_support] at h
      exact h
    · change _ ∈ (nativeStageBrane stage).support at h
      rw [nativeStageBrane_support] at h
      exact h
  have hE := stripEndHomeomorph.apply_symm_apply c
  generalize he : stripEndHomeomorph.symm c = q at hE
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hE
    rw [← hE, (B.nativeChart_full_ends b _).1]
    cases side
    · exact output.property.1
    · exact output.property.2.1
  | top =>
    rw [stripEndHomeomorph_top] at hE
    rw [← hE, (B.nativeChart_full_ends b _).2]
    cases side
    · exact input.property.1
    · exact input.property.2.1
  | coe s =>
    rw [stripEndHomeomorph_coe] at hE
    rw [← hE]
    have ht : chordParameter (if side then (1 : ℝ) else 0) =
        (if side then chordFinish else chordStart) := by
      cases side <;> apply projIcc_of_mem
    simpa only [stripMap, ht] using hTrace s

/-- The literal native strip of every full-region zero of the original
restored equation. No native-strip or energy witness is supplied. -/
def restoredPreglue_nativeStrip
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) : Strip (P.data stage) input output where
  map := B.nativeChart.map b
  atOutput := fun t ↦ (B.nativeChart_full_ends b t).1
  atInput := fun t ↦ (B.nativeChart_full_ends b t).2
  atLower := restoredPreglue_region_boundary G φ B hδ.le b hb false
  atUpper := restoredPreglue_region_boundary G φ B hδ.le b hb true
  smooth := restoredPreglue_zero_smooth G φ B hδ hH b hb hz
  equation := restoredPreglue_zero_physical_equation G φ B hδ b hb hz
  finiteEnergy := restoredPreglue_zero_finiteEnergy G φ B hδ hH b hb hz

/-- The constructed strip has exactly the original completed physical map. -/
@[simp] theorem restoredPreglue_nativeStrip_map
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).map = B.nativeChart.map b := rfl

/-- The retained uniformly framed family supplies the Hamiltonian equality
itself, including its protected base-stage auxiliary axes. -/
def retainedFrames_nativeStrip
    {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (R : ℝ) (hR : W.frames.start ≤ R)
    (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (hb : b ∈ (W.restored R hR).nativeChart.region)
    (hz : (W.restored R hR).nativeChart.sectionMap b = 0) :
    Strip (P.data stage) input output :=
  restoredPreglue_nativeStrip G φ (W.restored R hR) hw.1 (by
    rw [(W.restored_framed R hR).1]
    exact W.hamiltonian_eq) b hb hz

@[simp] theorem retainedFrames_nativeStrip_map
    {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (R : ℝ) (hR : W.frames.start ≤ R)
    (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (hb : b ∈ (W.restored R hR).nativeChart.region)
    (hz : (W.restored R hR).nativeChart.sectionMap b = 0) :
    (retainedFrames_nativeStrip G φ W R hR b hb hz).map =
      (W.restored R hR).nativeChart.map b := rfl

/-- Radial contraction remains within the original coordinate region and
fixes both full chord paths and both original nonlinear boundary labels. -/
theorem restoredPreglue_region_relative_homotopy
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 ≤ δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region) :
    ∃ H : (B.nativeChart.map 0).Homotopy (B.nativeChart.map b),
      (∀ τ : unitInterval, (τ : ℝ) • b ∈ B.nativeChart.region) ∧
      (∀ (τ : unitInterval) (q : Square), H (τ, q) = B.nativeChart.map ((τ : ℝ) • b) q) ∧
      (∀ τ t, H (τ, (chordStart, t)) = output.val t) ∧
      (∀ τ t, H (τ, (chordFinish, t)) = input.val t) ∧
      ∀ τ side c, H (τ, (c, if side then chordFinish else chordStart)) ∈ Labels side := by
  obtain ⟨H, hRegion, hRead⟩ :=
    B.coefficientSection.tube.exists_spatialTube_radialHomotopy hb
  refine ⟨H, hRegion, hRead, ?_, ?_, ?_⟩
  · intro τ t
    rw [hRead]
    exact (B.nativeChart_full_ends _ t).1
  · intro τ t
    rw [hRead]
    exact (B.nativeChart_full_ends _ t).2
  · intro τ side c
    rw [hRead]
    exact restoredPreglue_region_boundary G φ B hδ _ (hRegion τ) side c

/-- Every state in the original region has the signed class of its
literal uncorrected preglue, with no smallness beyond that region. -/
theorem restoredPreglue_region_class_eq
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 ≤ δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region) :
    signedSquareClass Labels false true (B.nativeChart.map b)
      (restoredPreglue_region_boundary G φ B hδ b hb false)
      (restoredPreglue_region_boundary G φ B hδ b hb true) =
    signedSquareClass Labels false true B.map
      (B.construction.physical G φ P).2.2.2.1
      (B.construction.physical G φ P).2.2.2.2.1 := by
  obtain ⟨H, _, _, hO, hI, hB⟩ := restoredPreglue_region_relative_homotopy G φ B hδ b hb
  have h := signedSquareClass_eq_of_fixed_end_homotopy Labels false true
    (B.nativeChart.map 0) (B.nativeChart.map b)
    (restoredPreglue_region_boundary G φ B hδ 0 B.coefficientSection.tube.zero_mem_region false)
    (restoredPreglue_region_boundary G φ B hδ 0 B.coefficientSection.tube.zero_mem_region true)
    (restoredPreglue_region_boundary G φ B hδ b hb false)
    (restoredPreglue_region_boundary G φ B hδ b hb true)
    H output.val input.val (fun τ c ↦ hB τ false c) (fun τ c ↦ hB τ true c) hO hI
  simpa only [B.nativeChart_center] using h.symm

/-- The native recovery retains the same original signed preglue class. -/
theorem restoredPreglue_nativeStrip_class
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).polygonClass =
      signedSquareClass Labels false true B.map
        (B.construction.physical G φ P).2.2.2.1
        (B.construction.physical G φ P).2.2.2.2.1 := by
  rw [Strip.polygonClass_eq_signedSquareClass]
  exact restoredPreglue_region_class_eq G φ B hδ.le b hb

end JainFirst.Pairwise.NativeRestoredStage
