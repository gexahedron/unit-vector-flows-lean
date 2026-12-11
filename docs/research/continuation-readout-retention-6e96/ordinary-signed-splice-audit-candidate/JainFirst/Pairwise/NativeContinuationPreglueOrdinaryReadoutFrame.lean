module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
public import JainFirst.Unconditional.SelectedSection.Planes
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame

/-!
# Actual original ordinary frames on physical coincidence regions

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The ordinary frame and reader are those of the original retained
CompletedPhysicalSection. Pointwise physical equality identifies both
uniformly bounded finite fields with opposite actual frame compositions.
For the literal stage branes this also identifies both trace planes,
including the translated source position. No endpoint operator, kernel,
index or phase functional is reconstructed or replaced.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance ordinaryFrameJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData σ} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Strip P i o) {δ : ℝ}
  {K : ContinuationData σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}
  {input output : C(ChordInterval, Pt)}
  (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)

private theorem ordinary_centre_domain (z : Point) :
    (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z, (0 : Fibre)) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) := by
  obtain ⟨U, ρ, _, hρ, hU, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  exact hProduct
    ⟨hU (mem_range_self (stripParameter z.1, chordParameter z.2)), mem_ball_self hρ⟩

private theorem ordinary_centre_geometry {z : Point} (hz : z ∈ closedStrip) :
    (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre) =
        C.tube.tube_frame z 0 (mem_ball_self C.tube.radius_pos) ∧
      C.tube.tube (z, 0) = stripMap u.map z := by
  have hzero : C.tube.value 0 ⟨z, hz⟩ = (0 : Fibre) := by
    simp only [map_zero, _root_.zero_apply]
  have hTube (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) (h0 : x = 0) :
      (C.tube.tube_frame z x hx : Fibre ≃L[ℝ] Fibre) =
        C.tube.tube_frame z 0 (mem_ball_self C.tube.radius_pos) := by
    subst x
    rfl
  refine ⟨(C.tube.frame_eq_tubeFrame C.tube.zero_mem_region hz).trans (hTube _ _ hzero), ?_⟩
  simpa [C.map_zero] using (C.tube.stripMap_eq_tube C.tube.zero_mem_region hz).symm

private theorem ordinary_vertical_atCentre {z : Point} (hz : z ∈ closedStrip) (v : Fibre) :
    fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z, 0) v =
      mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap u.map z) ((C.tube.frame 0 z).symm v) := by
  obtain ⟨hFrame, hCentre⟩ := ordinary_centre_geometry G φ axes u C hz
  rw [mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes (core u) C.frame C.tube
    C.compactTube_eq z 0 (mem_ball_self C.tube.radius_pos) v]
  simpa only [hFrame, hCentre, cobordismFixedBoundary_sphereProductInclusion,
    SmoothEmbedding.coe_ofIsSmoothEmbedding]

private theorem ordinary_reader_atCentre {z : Point} (hz : z ∈ closedStrip) (v : Fibre) :
    mixedStageCompatibleCoreSpatialRead G φ axes (core u)
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z, 0)
        (mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap u.map z) v) =
      C.tube.frame 0 z v := by
  obtain ⟨hFrame, hCentre⟩ := ordinary_centre_geometry G φ axes u C hz
  have h := mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes (core u) C.frame C.tube
    C.compactTube_eq z 0 (mem_ball_self C.tube.radius_pos)
    (ordinary_centre_domain G φ axes u C z) v
  simpa only [← hFrame, hCentre, cobordismFixedBoundary_sphereProductInclusion,
    SmoothEmbedding.coe_ofIsSmoothEmbedding] using h

variable {centre : C(Square, Pt)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- Physical coincidence identifies the ordinary-to-preglue finite field
with the two literal retained frames, using the translated ordinary centre. -/
theorem ordinaryToPreglueReadout_eq_frames
    (shift : ℝ) {z : Point} (hz : z ∈ closedStrip)
    (hPoint : stripMap u.map (z + (shift, 0)) = stripMap centre z) :
    ordinaryToPreglueReadout G φ axes u A C W shift z =
      (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
        (C.tube.frame 0 (z + (shift, 0)) : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  have hzShift : z + (shift, 0) ∈ closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  apply ContinuousLinearMap.ext
  intro v
  change cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative A.readout (stripMap W.features z, 0))
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), 0) v) =
    W.tube.frame 0 z ((C.tube.frame 0 (z + (shift, 0))).symm v)
  rw [ordinary_vertical_atCentre G φ axes u C hzShift v, hPoint]
  exact preglue_leftInverse_atCentre A W hz _

/-- The reverse field is the opposite literal frame composition at the
same physical point; no injectivity-only inverse inference is used. -/
theorem preglueToOrdinaryReadout_eq_frames
    (shift : ℝ) {z : Point} (hz : z ∈ closedStrip)
    (hPoint : stripMap u.map (z + (shift, 0)) = stripMap centre z) :
    preglueToOrdinaryReadout G φ axes u A C W shift z =
      (C.tube.frame 0 (z + (shift, 0)) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
        (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  have hzShift : z + (shift, 0) ∈ closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  apply ContinuousLinearMap.ext
  intro v
  change mixedStageCompatibleCoreSpatialRead G φ axes (core u)
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame (z + (shift, 0)), 0)
      (fiberDerivative A.readout (stripMap W.features z, 0) v) =
    C.tube.frame 0 (z + (shift, 0)) ((W.tube.frame 0 z).symm v)
  rw [preglue_vertical_atCentre A W hz v, ← hPoint]
  exact ordinary_reader_atCentre G φ axes u C hzShift _

/-- Both finite fields are mutual inverses on physical coincidence regions. -/
theorem preglue_ordinary_readout_inverse
    (shift : ℝ) {z : Point} (hz : z ∈ closedStrip)
    (hPoint : stripMap u.map (z + (shift, 0)) = stripMap centre z) (v : Fibre) :
    preglueToOrdinaryReadout G φ axes u A C W shift z
        (ordinaryToPreglueReadout G φ axes u A C W shift z v) = v ∧
      ordinaryToPreglueReadout G φ axes u A C W shift z
        (preglueToOrdinaryReadout G φ axes u A C W shift z v) = v := by
  rw [ordinaryToPreglueReadout_eq_frames G φ axes u A C W shift hz hPoint,
    preglueToOrdinaryReadout_eq_frames G φ axes u A C W shift hz hPoint]
  constructor
  · change C.tube.frame 0 (z + (shift, 0))
      ((W.tube.frame 0 z).symm
        (W.tube.frame 0 z ((C.tube.frame 0 (z + (shift, 0))).symm v))) = v
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  · change W.tube.frame 0 z
      ((C.tube.frame 0 (z + (shift, 0))).symm
        (C.tube.frame 0 (z + (shift, 0)) ((W.tube.frame 0 z).symm v))) = v
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

section StageBranes

variable
  (Wstage : FramedSectionAt K δ lower upper
    (fun _ ↦ mixedStageBoundaryBrane G φ stage false)
    (fun _ ↦ mixedStageBoundaryBrane G φ stage true) input output A centre)

/-- With the literal original stage branes, the forward field preserves
both trace planes at their correct shifted source positions. -/
theorem ordinaryToPreglueReadout_mem_stage_plane
    (shift s : ℝ) (side : Bool)
    (hPoint : stripMap u.map (s + shift, if side then 1 else 0) =
      stripMap centre (s, if side then 1 else 0)) (v : Fibre) :
    ordinaryToPreglueReadout G φ axes u A C Wstage shift
        (s, if side then 1 else 0) v ∈ Wstage.planes side s ↔
      v ∈ C.planes side (s + shift) := by
  have hz : (s, if side then (1 : ℝ) else 0) ∈ closedStrip := by
    cases side <;> norm_num [closedStrip]
  have hFrames := ordinaryToPreglueReadout_eq_frames G φ axes u A C Wstage shift hz
    (by simpa only [Prod.mk_add_mk, add_zero] using hPoint)
  simp only [Prod.mk_add_mk, add_zero] at hFrames
  rw [hFrames]
  change Wstage.tube.frame 0 (s, if side then 1 else 0)
      ((C.tube.frame 0 (s + shift, if side then 1 else 0)).symm v) ∈
      Wstage.planes side s ↔ v ∈ C.planes side (s + shift)
  have hSource := C.centre_boundaryPlanes side (s + shift)
    ((C.tube.frame 0 (s + shift, if side then 1 else 0)).symm v)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hSource
  rw [hPoint] at hSource
  cases side
  · have hTarget := Wstage.lower_tangent 0 Wstage.tube.zero_mem_core s
      ((C.tube.frame 0 (s + shift, 0)).symm v)
    rw [Wstage.centre_map] at hTarget
    exact hTarget.trans hSource.symm
  · have hTarget := Wstage.upper_tangent 0 Wstage.tube.zero_mem_core s
      ((C.tube.frame 0 (s + shift, 1)).symm v)
    rw [Wstage.centre_map] at hTarget
    exact hTarget.trans hSource.symm

/-- The reverse finite field preserves the same original stage traces. -/
theorem preglueToOrdinaryReadout_mem_stage_plane
    (shift s : ℝ) (side : Bool)
    (hPoint : stripMap u.map (s + shift, if side then 1 else 0) =
      stripMap centre (s, if side then 1 else 0)) (v : Fibre) :
    preglueToOrdinaryReadout G φ axes u A C Wstage shift
        (s, if side then 1 else 0) v ∈ C.planes side (s + shift) ↔
      v ∈ Wstage.planes side s := by
  have hz : (s, if side then (1 : ℝ) else 0) ∈ closedStrip := by
    cases side <;> norm_num [closedStrip]
  have hPlane := ordinaryToPreglueReadout_mem_stage_plane G φ axes u A C Wstage
    shift s side hPoint
    (preglueToOrdinaryReadout G φ axes u A C Wstage shift (s, if side then 1 else 0) v)
  rw [(preglue_ordinary_readout_inverse G φ axes u A C Wstage shift hz
    (by simpa only [Prod.mk_add_mk, add_zero] using hPoint) v).2] at hPlane
  exact hPlane.symm

end StageBranes

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
