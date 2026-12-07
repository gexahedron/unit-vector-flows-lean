module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceProjector
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageBoundaryRotation
import all JainFirst.Pairwise.MixedStageCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-! The smooth extension really projects onto the two literal restored
trace planes. No inversion of a varying frame on the full ambient
three-dimensional space, new chart, or regularity of moving chart
coordinates is used. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport (transpose_mem_of_mem)

set_option autoImplicit false
set_option pp.sorrySource true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Raw" => D → Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Rot" => D → M₃
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "SphereProduct" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => D → Vec3
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Feature" => Raw × Rot
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)
/-- Actual compactified coordinate of a literal boundary point. -/
def edgeSquarePoint (b : Bool) (t : ℝ) : Square :=
  (stripParameter t, if b then chordFinish else chordStart)

local notation "q" b:max t:max => (edgeSquarePoint b t)

section ActualPlanes

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (stage : Finset E) (b : Bool)

/-- Compatible ambient axes always yield tangents of the literal edge
brane, whose raw inclusion derivative is the actual cross product. -/
theorem exists_rawTangent_of_axis (y : SphereProduct)
    (hy : y ∈ (mixedStageBoundaryBrane G φ stage b).support) (a : Raw)
    (ha : a ∈ edgeAxisPlane G φ stage b) :
    ∃ w : TangentSpace Iₛ y, (mixedStageBoundaryBrane G φ stage b).TangentAt y w ∧
      dartRawTangent y w = rawAxisVelocity a (fun d ↦ ofLp (y d : Vec3)) := by
  let w := (sphereProductForm D).hamiltonianVectorField
    (sphereProductHeight (fun d ↦ toLp 2 (a d))) y
  refine ⟨w, ?_, ?_⟩
  · cases b
    · exact hamiltonianVectorField_mem_graphTangentAt_of_axis G φ .vertex y hy a ha
    · exact hamiltonianVectorField_mem_mixedStageTangentAt_of_axis stage y hy a ha
  · have h : graphAxisAmbientVelocity (sphereProductInclusion D y) a =
        mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y w := by
      rw [graphAxisAmbientVelocity_eq_heightField, spatialAmbientHeightField_eq]
    funext d
    have hd := congrArg (fun z : Ambient ↦ ofLp (z d)) h
    rw [sphereProductInclusion_mfderiv_apply] at hd
    exact hd.symm

/-- On an actual tangent, the two fixed-axis lifts are valid axes of the
corresponding brane, and evaluating their velocities recovers it. -/
theorem edgeAxisLift_of_tangent (y : SphereProduct) (w : TangentSpace Iₛ y)
    (hw : (mixedStageBoundaryBrane G φ stage b).TangentAt y w) :
    let yr : Raw := fun d ↦ ofLp (y d : Vec3)
    let w' := dartRawTangent y w
    edgeAxisLift G φ b yr w' ∈ edgeAxisPlane G φ stage b ∧
      rawAxisVelocity (edgeAxisLift G φ b yr w') yr = w' := by
  dsimp only
  constructor
  · cases b
    · exact graphBraneRotationAxis_compatible_of_tangentAt G φ .vertex y w hw
    · change (nativeStageBrane stage).TangentAt y w at hw
      obtain ⟨p, hp, hw'⟩ := hw
      subst y
      change w ∈ (mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p).range.map
        (LinearMap.id : Fibre →ₗ[ℝ] Fibre) at hw'
      rw [Submodule.map_id] at hw'
      obtain ⟨v, rfl⟩ := hw'
      exact mixedStageBoundaryAxes_compatible stage p v
  · funext d
    cases b
    · exact graphBraneRotationAxis_cross G φ .vertex y w d
    · change (ofLp (y d : Vec3) ⨯₃ dartRawTangent y w d) ⨯₃ ofLp (y d : Vec3) =
        dartRawTangent y w d
      simpa only [sphereRotationAxis, zero_smul, add_zero] using
        sphereRotationAxis_cross (ofLp (y d : Vec3)) (dartRawTangent y w d) 0
          (unitSphere_dotProduct_self (y d)) (sphereRawTangent_dotProduct (y d) (w d))

/-- If the model-to-physical reader is the actual orthogonal matrix
action and the fixed native injection, the displayed polynomial is an
exact projection, not merely an approximation to the tangent plane. -/
theorem featureProjector_fixes_iff (c y : SphereProduct)
    (hy : y ∈ (mixedStageBoundaryBrane G φ stage b).support)
    (L : Fibre ≃L[ℝ] TangentSpace Iₛ y) (A : Rot) (hA : ∀ d, A d ∈ SO₃)
    (hL : ∀ v : Fibre, dartRawTangent y (L v) = applyRawMatrices A (cornerRawInjection c v))
    (v : Fibre) :
    featureProjector G φ stage b c (fun d ↦ ofLp (y d : Vec3), A) v = v ↔
      (mixedStageBoundaryBrane G φ stage b).TangentAt y (L v) := by
  let yr : Raw := fun d ↦ ofLp (y d : Vec3)
  let a := edgeAxisProjector G φ stage b
    (edgeAxisLift G φ b yr (applyRawMatrices A (cornerRawInjection c v)))
  obtain ⟨w, hw, hr⟩ := exists_rawTangent_of_axis G φ stage b y hy a
    (edgeAxisProjector_mem G φ stage b _)
  let z := L.symm w
  have hLz : dartRawTangent y w = applyRawMatrices A (cornerRawInjection c z) := by
    simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using hL z
  have hz : featureProjector G φ stage b c (yr, A) v = z := by
    rw [featureProjector_apply]
    change cornerRawLeftInverse c
      (applyRawMatrices (fun d ↦ (A d)ᵀ) (rawAxisVelocity a yr)) = z
    rw [← hr, hLz, applyRawMatrices_transpose_apply A hA, cornerRawLeftInverse_cornerRawInjection]
  change featureProjector G φ stage b c (yr, A) v = v ↔ _
  constructor
  · intro hv
    rw [hz] at hv
    rw [← hv]
    simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using hw
  · intro hv
    have hl := edgeAxisLift_of_tangent G φ stage b y (L v) hv
    rw [featureProjector_apply]
    change cornerRawLeftInverse c
      (applyRawMatrices (fun d ↦ (A d)ᵀ)
        (rawAxisVelocity (edgeAxisProjector G φ stage b
          (edgeAxisLift G φ b yr (applyRawMatrices A (cornerRawInjection c v)))) yr)) = v
    rw [← hL v, edgeAxisProjector_apply_of_mem G φ stage b hl.1, hl.2, hL v,
      applyRawMatrices_transpose_apply A hA, cornerRawLeftInverse_cornerRawInjection]

/-- Every image of the projection is likewise a literal tangent. -/
theorem featureProjector_image (c y : SphereProduct)
    (hy : y ∈ (mixedStageBoundaryBrane G φ stage b).support)
    (L : Fibre ≃L[ℝ] TangentSpace Iₛ y) (A : Rot) (hA : ∀ d, A d ∈ SO₃)
    (hL : ∀ v : Fibre, dartRawTangent y (L v) = applyRawMatrices A (cornerRawInjection c v))
    (v : Fibre) :
    (mixedStageBoundaryBrane G φ stage b).TangentAt y
      (L (featureProjector G φ stage b c (fun d ↦ ofLp (y d : Vec3), A) v)) := by
  let yr : Raw := fun d ↦ ofLp (y d : Vec3)
  let a := edgeAxisProjector G φ stage b
    (edgeAxisLift G φ b yr (applyRawMatrices A (cornerRawInjection c v)))
  obtain ⟨w, hw, hr⟩ := exists_rawTangent_of_axis G φ stage b y hy a
    (edgeAxisProjector_mem G φ stage b _)
  let z := L.symm w
  have hLz : dartRawTangent y w = applyRawMatrices A (cornerRawInjection c z) := by
    simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using hL z
  have hz : featureProjector G φ stage b c (yr, A) v = z := by
    rw [featureProjector_apply]
    change cornerRawLeftInverse c
      (applyRawMatrices (fun d ↦ (A d)ᵀ) (rawAxisVelocity a yr)) = z
    rw [← hr, hLz, applyRawMatrices_transpose_apply A hA, cornerRawLeftInverse_cornerRawInjection]
  rw [show (fun d ↦ ofLp (y d : Vec3)) = yr from rfl, hz]
  simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using hw

end ActualPlanes

/-- Constant boundary rotation at the originally supplied height axes.
The construction is independent of every neck length and frame choice. -/
def edgeRotation (axes : D → Vec3) (b : Bool) (d : D) : SO₃ :=
  match b with
  | false => (1 : SO₃)
  | true => Floer.V4.sphereHeightRotation (axes d) (1 : ℝ)

section OriginalReader

variable {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ axes₀ (ε := ε) F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

variable (G φ)

local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "U" R:max => (MixedStageCompatibleCoreMap.straightened (neckCore W R) W.axes)
local notation "y" R:max b:max t:max => mixedStageCompatibleCoreSpatialEdgePoint G W.axes (neckCore W R) b t

/-- The matrix features from the literal retained compact frame. -/
def twistedEdgeMatrices (R : NeckRay W) (b : Bool) (t : ℝ) : Rot :=
  fun d ↦ (edgeRotation W.axes b d).val *
    ((T R).matrixMap (q b t) d * ((T R).matrixMap q₀ d)ᵀ)

theorem twistedEdgeMatrices_mem (R : NeckRay W) (b : Bool) (t : ℝ) (d : D) :
    twistedEdgeMatrices G φ W R b t d ∈ SO₃ := by
  exact (SO₃).mul_mem (edgeRotation W.axes b d).property
    ((SO₃).mul_mem (((T R).coords d).orthogonal (q b t))
      (transpose_mem_of_mem (((T R).coords d).orthogonal q₀)))

/-- The true edge frame preceded by the constant orthogonal twist. -/
def twistedEdgeFrame (R : NeckRay W) (b : Bool) (t : ℝ) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (y R b t) :=
  (cornerTwist (T R)).toContinuousLinearEquiv.trans
    (mixedStageCompatibleCoreSpatialEdgeFrame G W.axes (neckCore W R) (T R) b t)

theorem twistedEdgeFrame_read (R : NeckRay W) (b : Bool) (t : ℝ) (w : Fibre) :
    dartRawTangent (y R b t) (twistedEdgeFrame G φ W R b t w) =
      applyRawMatrices (twistedEdgeMatrices G φ W R b t)
        (cornerRawInjection (output.val chordStart) w) := by
  funext d
  let f := cornerTwist (T R) w
  have h (z : Square) : dartRawTangent ((U R) z) ((T R).tangentFromModel z f) d =
      (T R).matrixMap z d *ᵥ (((T R).matrixMap q₀ d)ᵀ *ᵥ
        cornerRawInjection (output.val chordStart) w d) := by
    rw [cornerRawInjection_apply]
    have hr := ambientTangentFrame_cornerTwist_apply (T R) z w d
    rw [neckCore_straightened_corner W R] at hr
    change ofLp (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) ((U R) z)
      ((T R).tangentFromModel z f) d) = _ at hr
    rwa [sphereProductInclusion_mfderiv_apply] at hr
  cases b
  · change dartRawTangent ((U R) (q false t)) ((T R).tangentFromModel (q false t) f) d =
        ((1 : M₃) * ((T R).matrixMap (q false t) d * ((T R).matrixMap q₀ d)ᵀ)) *ᵥ
          cornerRawInjection (output.val chordStart) w d
    rw [h, one_mul, Matrix.mulVec_mulVec]
  · let Q (d : D) := sphereHeightRotation (W.axes d) 1
    let x := (U R) (q true t)
    let z := (T R).tangentFromModel (q true t) f
    let L := (TiltedTorus.productRotation Q).mfderivToContinuousLinearEquiv (by simp) x
    have hL : L z = mfderiv Iₛ Iₛ (TiltedTorus.productRotation Q) x z :=
      DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ (by simp)) z
    change dartRawTangent (TiltedTorus.productRotation Q x) (L z) d = _
    rw [hL, dartRawTangent_productRotation, show dartRawTangent x z d = _ from h (q true t)]
    change (Q d).val *ᵥ ((T R).matrixMap (q true t) d *ᵥ
      (((T R).matrixMap q₀ d)ᵀ *ᵥ cornerRawInjection (output.val chordStart) w d)) =
        ((Q d).val * ((T R).matrixMap (q true t) d * ((T R).matrixMap q₀ d)ᵀ)) *ᵥ
          cornerRawInjection (output.val chordStart) w d
    simp only [Matrix.mulVec_mulVec]

/-- Actual features of the literal twisted plane, keeping the correct
top/bottom Hamiltonian boundary rotation. -/
def twistedEdgeFeature (R : NeckRay W) (b : Bool) (t : ℝ) : Feature :=
  (fun d ↦ ofLp ((y R b t) d : Vec3), twistedEdgeMatrices G φ W R b t)

def twistedEdgeProjector (R : NeckRay W) (b : Bool) (t : ℝ) : Endo :=
  featureProjector G φ stage b (output.val chordStart) (twistedEdgeFeature G φ W R b t)

theorem twistedEdgeProjector_fixes_iff (R : NeckRay W) (b : Bool) (t : ℝ) (w : Fibre) :
    twistedEdgeProjector G φ W R b t w = w ↔ w ∈ twistedPlanes W R b t := by
  rw [twistedPlanes, literalPlanes_eq_neckCore]
  change twistedEdgeProjector G φ W R b t w = w ↔
    cornerTwist (T R) w ∈ mixedStageCompatibleCoreSpatialPlanes G φ W.axes (neckCore W R) (T R) b t
  rw [mixedStageCompatibleCoreSpatialPlanes_mem]
  exact featureProjector_fixes_iff G φ stage b (output.val chordStart) (y R b t)
    (mixedStageCompatibleCoreSpatialEdgePoint_support G φ W.axes (neckCore W R) b t)
    (twistedEdgeFrame G φ W R b t) (twistedEdgeMatrices G φ W R b t)
    (twistedEdgeMatrices_mem G φ W R b t) (twistedEdgeFrame_read G φ W R b t) w

theorem twistedEdgeProjector_idempotent (R : NeckRay W) (b : Bool) (t : ℝ) :
    twistedEdgeProjector G φ W R b t * twistedEdgeProjector G φ W R b t =
      twistedEdgeProjector G φ W R b t := by
  apply ContinuousLinearMap.ext
  intro w
  change twistedEdgeProjector G φ W R b t (twistedEdgeProjector G φ W R b t w) =
    twistedEdgeProjector G φ W R b t w
  apply (twistedEdgeProjector_fixes_iff G φ W R b t _).2
  rw [twistedPlanes, literalPlanes_eq_neckCore]
  change cornerTwist (T R) (twistedEdgeProjector G φ W R b t w) ∈
    mixedStageCompatibleCoreSpatialPlanes G φ W.axes (neckCore W R) (T R) b t
  rw [mixedStageCompatibleCoreSpatialPlanes_mem]
  exact featureProjector_image G φ stage b (output.val chordStart) (y R b t)
    (mixedStageCompatibleCoreSpatialEdgePoint_support G φ W.axes (neckCore W R) b t)
    (twistedEdgeFrame G φ W R b t) (twistedEdgeMatrices G φ W R b t)
    (twistedEdgeMatrices_mem G φ W R b t) (twistedEdgeFrame_read G φ W R b t) w

end OriginalReader

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.twistedEdgeProjector_fixes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.twistedEdgeProjector_fixes_iff

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.twistedEdgeProjector_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.twistedEdgeProjector_idempotent
