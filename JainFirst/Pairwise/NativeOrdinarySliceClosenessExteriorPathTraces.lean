module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorTraces
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesComponentFrames
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesRetained
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.NativeInterface.V2.Data

/-! True trace membership is transported from an original component to
the literal restored exterior fibre. The argument follows its radial
path inside the actual embedded brane, using full fibre injectivity and
the open image of the original boundary plane. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageRegularity
open Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "time" j => (ite (j = true) (1 : ℝ) 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Pt" => (Dart E → UnitSphere)

/-- A continuous inverse path beginning in the original trace plane
cannot leave it while it stays in the same original coordinate ball
and its physical fibre image stays on the actual edge brane. -/
theorem restored_trace_mem_of_fibre_path {R : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (j : Bool) (a : ℝ)
    (ξ : ChordInterval → Fibre) (hξ : Continuous ξ)
    (hBall : ∀ t, ξ t ∈ ball 0 B.coefficientSection.tube.radius)
    (hImage : ∀ t, B.coefficientSection.tube.tube ((a,time j),ξ t) ∈
      (mixedStageBoundaryBrane G φ s j).support)
    (hZero : ξ chordStart ∈ B.nativeChart.planes j a) :
    ξ chordFinish ∈ B.nativeChart.planes j a := by
  let T := B.coefficientSection.tube
  let Q := B.nativeChart.planes j a
  let Z := mixedStageBoundaryBrane G φ s j
  let w : Point := (a,time j)
  let f (z : Fibre) := T.tube (w,z)
  have hw : w ∈ Floer.closedStrip := by cases j <;> simp [w,Floer.closedStrip]
  have hf : ContMDiffOn 𝓘(ℝ,Fibre) (sphereProductModel (Dart E)) ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun z hz ↦ ⟨hw,hz⟩)
  have hSupport : ∀ z ∈ (Q:Set Fibre) ∩ ball 0 T.radius, f z ∈ Z.support := by
    intro z hz
    change T.tube (w,z) ∈ _
    rw [← T.compactTube_pullback,B.coefficientSection.compactTube_eq]
    have hq : (stripParameter w.1,chordParameter w.2) =
        (stripParameter a,if j then chordFinish else chordStart) := by
      cases j <;> simp [w,chordParameter]
    rw [hq]
    exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport j a z hz.1
  have hZ := mixedStageBoundaryBrane_valid G φ s j
  let : Z.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ s j
  let : IsManifold Z.model ∞ Z.carrier := hZ.1
  let : FiniteDimensional ℝ Z.modelSpace := Z.finiteDimension
  have hLocal (z : Fibre) (hz : z ∈ (Q:Set Fibre) ∩ ball 0 T.radius) :
      f '' ((Q:Set Fibre) ∩ ball 0 T.radius) ∈ 𝓝[Z.support] (f z) := by
    apply spatialFiberBoundary_image_mem_nhdsWithin Z hZ.2.1.isSmoothEmbedding
      f Q T.radius hf hSupport
      (mixedStageCompatibleCoreSpatialPlanes_finrank G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport j a) hz.1 hz.2
    intro z₁ z₂ hEq
    apply (T.tube_frame w z hz.2).symm.injective
    rw [T.tube_frame_symm w z hz.2 z₁,T.tube_frame_symm w z hz.2 z₂]
    exact hEq
  have hF : Continuous (f ∘ ξ) := hf.continuousOn.comp_continuous hξ hBall
  exact original_trace_mem_of_fibre_path Q T.radius f Z.support ξ hξ hF hBall
    hImage hZero (T.tube_injective w) hLocal

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_trace_mem_of_fibre_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_trace_mem_of_fibre_path
