module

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

section Generic
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]

/-- A continuous inverse path beginning in the trace plane cannot leave
it while its actual fibre image stays in the same embedded support. -/
theorem original_trace_mem_of_fibre_path
    (Q : Submodule ℝ E) (r : ℝ) (f : E → M) (S : Set M)
    (ξ : ChordInterval → E) (hξ : Continuous ξ) (hF : Continuous (f ∘ ξ))
    (hBall : ∀ t, ξ t ∈ ball 0 r) (hImage : ∀ t, f (ξ t) ∈ S)
    (hZero : ξ chordStart ∈ Q) (hInj : InjOn f (ball 0 r))
    (hLocal : ∀ x ∈ (Q : Set E) ∩ ball 0 r,
      f '' ((Q : Set E) ∩ ball 0 r) ∈ 𝓝[S] (f x)) :
    ξ chordFinish ∈ Q := by
  let A : Set ChordInterval := {t | ξ t ∈ Q}
  have hClosed : IsClosed A := (Q.isClosed_of_finiteDimensional).preimage hξ
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h := hLocal (ξ t) ⟨ht,hBall t⟩
    have hCont : Tendsto (f ∘ ξ) (𝓝 t) (𝓝[S] (f (ξ t))) :=
      tendsto_nhdsWithin_iff.2 ⟨hF.continuousAt,Eventually.of_forall hImage⟩
    filter_upwards [hCont.eventually_mem h] with z hz
    obtain ⟨x,hx,hEq⟩ := hz
    have he : x = ξ z := hInj hx.2 (hBall z) hEq
    change ξ z ∈ Q
    rw [← he]
    exact hx.1
  let : ConnectedSpace ChordInterval := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (show (0:ℝ) ≤ 1 from zero_le_one))
  have hAll : A = univ := IsClopen.eq_univ ⟨hClosed,hOpen⟩ ⟨chordStart,hZero⟩
  exact show chordFinish ∈ A from hAll.symm ▸ mem_univ _
end Generic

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

/-- A literal restored coordinate lies in its true edge plane when its
whole radial fibre path remains in the same physical edge support. -/
theorem restored_trace_mem_of_radial_image {R : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (j : Bool) (a : ℝ) (x : Fibre)
    (hx : x ∈ ball 0 B.coefficientSection.tube.radius)
    (hImage : ∀ t : ChordInterval,
      B.coefficientSection.tube.tube ((a,time j),(t.val:ℝ) • x) ∈
        (mixedStageBoundaryBrane G φ s j).support) :
    x ∈ B.nativeChart.planes j a := by
  let T := B.coefficientSection.tube
  let Q := B.nativeChart.planes j a
  let Z := mixedStageBoundaryBrane G φ s j
  let w : Point := (a,time j)
  let f (z : Fibre) := T.tube (w,z)
  let ξ (t : ChordInterval) : Fibre := (t.val:ℝ) • x
  have hw : w ∈ Floer.closedStrip := by cases j <;> simp [w,Floer.closedStrip]
  have hBall (t : ChordInterval) : ξ t ∈ ball 0 T.radius := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) t.property.2).trans_lt (mem_ball_zero_iff.mp hx)
  have hξ : Continuous ξ := continuous_subtype_val.smul continuous_const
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
  have hZero : ξ chordStart ∈ Q := by simp [ξ]
  have h := original_trace_mem_of_fibre_path Q T.radius f Z.support ξ hξ hF hBall
    hImage hZero (T.tube_injective w) hLocal
  simpa only [ξ,chordFinish,one_smul] using h

/-- Both original boundary planes of the fixed left component transfer
into the literal restored source plane on every retained left exterior.
The same common radius works before all neck lengths. -/
theorem restored_left_trace_of_component
    (W : RetainedFrames G φ hw u v) (R : NeckRay W) (j : Bool) (a : ℝ)
    (hleft : a-R.val ≤ -1) (x : Fibre) (hx : ‖x‖ < W.radius)
    (hPlane : leftComponentCoordinate W x ∈
      mixedStageCompatibleCoreSpatialPlanes G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G u) W.left j a) :
    cornerTwist (W.frames.transport R.val R.property) x ∈ literalPlanes W R j (a-R.val) := by
  let B := W.restored R.val R.property
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  have hxB : Θ x ∈ ball 0 B.coefficientSection.tube.radius := by
    rw [mem_ball_zero_iff,Θ.norm_map]
    exact hx.trans_le (W.restored_framed R.val R.property).2.1
  apply restored_trace_mem_of_radial_image B j (a-R.val) (Θ x) hxB
  intro t
  have hw : (a,time j) ∈ Floer.closedStrip := by cases j <;> simp [Floer.closedStrip]
  have he := restoredTube_left W R (a,time j) hw hleft ((t.val:ℝ) • x)
  have hShift : ((a,time j) : Point) - (R.val,0) = (a-R.val,time j) := by
    ext <;> simp
  rw [hShift,LinearIsometryEquiv.map_smul,leftTube_component] at he
  rw [show B.coefficientSection.tube.tube ((a-R.val,time j),(t.val:ℝ) • Θ x) =
      mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G u) W.left
        ((stripParameter a,chordParameter (time j)),leftComponentCoordinate W ((t.val:ℝ) • x)) from he]
  have hq : chordParameter (time j) = if j then chordFinish else chordStart := by
    cases j <;> simp [chordParameter]
  rw [hq,LinearIsometryEquiv.map_smul]
  exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G u) W.left j a _
      (Submodule.smul_mem _ _ hPlane)

/-- The right component's original transported edge plane transfers to
the literal restored source on its right exterior, with the original
output-to-middle bridge and common pre-neck coordinate radius. -/
theorem restored_right_trace_of_component
    (W : RetainedFrames G φ hw u v) (R : NeckRay W) (j : Bool) (a : ℝ)
    (hright : 1 ≤ a+R.val) (x : Fibre) (hx : ‖x‖ < W.radius)
    (hPlane : rightComponentCoordinate W x ∈
      mixedStageCompatibleCoreSpatialPlanes G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G v) W.right j a) :
    cornerTwist (W.frames.transport R.val R.property) x ∈ literalPlanes W R j (a+R.val) := by
  let B := W.restored R.val R.property
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  have hxB : Θ x ∈ ball 0 B.coefficientSection.tube.radius := by
    rw [mem_ball_zero_iff,Θ.norm_map]
    exact hx.trans_le (W.restored_framed R.val R.property).2.1
  apply restored_trace_mem_of_radial_image B j (a+R.val) (Θ x) hxB
  intro t
  have hw : (a,time j) ∈ Floer.closedStrip := by cases j <;> simp [Floer.closedStrip]
  have he := restoredTube_right W R (a,time j) hw hright ((t.val:ℝ) • x)
  have hShift : ((a,time j) : Point) - (-R.val,0) = (a+R.val,time j) := by
    ext <;> simp
  rw [hShift,LinearIsometryEquiv.map_smul,rightTube_component] at he
  rw [show B.coefficientSection.tube.tube ((a+R.val,time j),(t.val:ℝ) • Θ x) =
      mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G v) W.right
        ((stripParameter a,chordParameter (time j)),rightComponentCoordinate W ((t.val:ℝ) • x)) from he]
  have hq : chordParameter (time j) = if j then chordFinish else chordStart := by
    cases j <;> simp [chordParameter]
  rw [hq,LinearIsometryEquiv.map_smul]
  exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G v) W.right j a _
      (Submodule.smul_mem _ _ hPlane)

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.original_trace_mem_of_fibre_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.original_trace_mem_of_fibre_path

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_trace_mem_of_radial_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_trace_mem_of_radial_image

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_left_trace_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_left_trace_of_component

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_right_trace_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_right_trace_of_component
