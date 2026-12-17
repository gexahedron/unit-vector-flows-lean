module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-!
The moving native model frame is replaced using its already selected
constant exterior-corner twist. One auxiliary finite-feature formula
at a *fixed* reference neck reads every twisted tube exactly. Rebasing
a finite matrix is linear; therefore it applies to both derivative
slots with no additional strip derivative of the corner rebase.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport
  (transpose_mul_self_of_mem mul_transpose_self_of_mem)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)

section Algebra

variable {E : Type} [Fintype E]

local notation "D" => Dart E
local notation "Rot" => (D → M₃)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E

/-- Multiply only the matrix slot, pointwise on the actual darts. -/
def rightMultiplyFrameMatrices (C : Rot) : Rot →L[ℝ] Rot := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ Rot := inferInstance
  exact
    ({ toFun := fun M d ↦ M d * C d
       map_add' := fun M N ↦ by
         funext d
         exact Matrix.add_mul (M d) (N d) (C d)
       map_smul' := fun c M ↦ by
         funext d
         exact Matrix.smul_mul c (M d) (C d) } : Rot →ₗ[ℝ] Rot).toContinuousLinearMap

theorem rightMultiplyFrameMatrices_apply (C M : Rot) (d : D) :
    rightMultiplyFrameMatrices C M d = M d * C d := rfl

/-- Keep time and physical position, rebase only the transported frame. -/
def rightMultiplyFrameFeatures (C : Rot) : Features →L[ℝ] Features :=
  (ContinuousLinearMap.fst ℝ ℝ (_ × Rot)).prod
    (((ContinuousLinearMap.fst ℝ _ Rot).prod
      ((rightMultiplyFrameMatrices C).comp (ContinuousLinearMap.snd ℝ _ Rot))).comp
      (ContinuousLinearMap.snd ℝ ℝ (_ × Rot)))

theorem rightMultiplyFrameFeatures_apply (C : Rot) (p : Features) :
    rightMultiplyFrameFeatures C p =
      (p.1, p.2.1, fun d ↦ p.2.2 d * C d) := rfl

/-- The same linear rebase on all three original true feature slots. -/
def rightMultiplyFrameJets (C : Rot) : Jet →L[ℝ] Jet :=
  ((rightMultiplyFrameFeatures C).comp (ContinuousLinearMap.fst ℝ Features _)).prod
    ((((rightMultiplyFrameFeatures C).comp (ContinuousLinearMap.fst ℝ Features Features)).prod
      ((rightMultiplyFrameFeatures C).comp (ContinuousLinearMap.snd ℝ Features Features))).comp
      (ContinuousLinearMap.snd ℝ Features (Features × Features)))

theorem rightMultiplyFrameJets_apply (C : Rot) (p : Jet) :
    rightMultiplyFrameJets C p =
      (rightMultiplyFrameFeatures C p.1, rightMultiplyFrameFeatures C p.2.1,
        rightMultiplyFrameFeatures C p.2.2) := rfl

end Algebra

section Original

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Q" => (Features × Fibre)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "Θ" R:max => cornerTwist (T R)
local notation "Base" => ((stripTransportMidpoint, stripTransportMidpoint) : Square)
local notation "Out" => output.val chordStart

/-- The real product change between the original moving model and the
arbitrary but fixed reference's original model. Not a new frame choice. -/
def fixedReferenceEquiv (a R : NeckRay W) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  (Θ R).symm.trans (Θ a)

/-- Rebase arbitrary finite frame matrices to those used by the one
fixed-reference ambient formula. -/
def fixedReferenceMatrices (a R : NeckRay W) : Rot :=
  fun d ↦ ((T R).matrixMap q₀ d)ᵀ * (T a).matrixMap q₀ d

theorem continuous_fixedReferenceMatrices (hW : NeckContinuousFrames W) (a : NeckRay W) :
    Continuous (fixedReferenceMatrices W a) := by
  apply continuous_pi
  intro d
  exact ((hW.matrix d).eval continuous_const).matrix_transpose.mul continuous_const

theorem fixedReferenceEquiv_twist (a R : NeckRay W) (x : Fibre) :
    fixedReferenceEquiv W a R ((Θ R) x) = (Θ a) x := by
  simp [fixedReferenceEquiv]

/-- At every arbitrary raw matrix, the original native model direction
after its constant twist is read via the fixed output corner. -/
theorem arbitraryMatrix_direction_twist (R : NeckRay W) (M : Rot) (x : Fibre) (d : D) :
    mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R) M ((Θ R) x) d =
      M d *ᵥ (((T R).matrixMap q₀ d)ᵀ *ᵥ sphereRawTangent (Out d) (x d)) := by
  have he := ambientTangentFrame_cornerTwist_apply (T R) q₀ x d
  rw [neckCore_straightened_corner W R] at he
  rw [(T R).ambientTangentFrame_apply] at he
  let C := (T R).matrixMap q₀ d
  have hC : Cᵀ * C = 1 := transpose_mul_self_of_mem ((T R).coords d |>.orthogonal q₀)
  have hc := congrArg (fun w : Fin 3 → ℝ ↦ Cᵀ *ᵥ w) he
  change Cᵀ *ᵥ (C *ᵥ _) = Cᵀ *ᵥ (C *ᵥ _) at hc
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec, Matrix.one_mulVec] at hc
  change M d *ᵥ sphereRawTangent (((neckCore W R).straightened W.axes) Base d) ((Θ R) x d) = _
  rw [hc]

/-- The frame rebase is exact for all features, not an equality merely
on the given strip. This is what allows both Fréchet chain rules. -/
theorem arbitraryMatrix_direction_fixedReference (a R : NeckRay W) (M : Rot) (x : Fibre) :
    mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R) M x =
      mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W a)
        (rightMultiplyFrameMatrices (fixedReferenceMatrices W a R) M)
        (fixedReferenceEquiv W a R x) := by
  let y := (Θ R).symm x
  have hx : (Θ R) y = x := LinearIsometryEquiv.apply_symm_apply _ _
  rw [← hx, fixedReferenceEquiv_twist]
  funext d
  rw [arbitraryMatrix_direction_twist, arbitraryMatrix_direction_twist,
    rightMultiplyFrameMatrices_apply]
  have hC : (T a).matrixMap q₀ d * ((T a).matrixMap q₀ d)ᵀ = 1 :=
    mul_transpose_self_of_mem ((T a).coords d |>.orthogonal q₀)
  simp only [fixedReferenceMatrices, Matrix.mulVec_mulVec]
  simp only [mul_assoc, hC, mul_one]

/-- The precise finite feature reparametrization, independent of the
actual source state. It preserves time, so J is evaluated at the same time. -/
def fixedReferenceInput (a R : NeckRay W) : Q →L[ℝ] Q :=
  ((rightMultiplyFrameFeatures (fixedReferenceMatrices W a R)).comp
      (ContinuousLinearMap.fst ℝ Features Fibre)).prod
    ((fixedReferenceEquiv W a R).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ Features Fibre))

variable (φ)

theorem ambient_eq_fixedReference (a R : NeckRay W) :
    mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W R) =
      mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a) ∘
        fixedReferenceInput W a R := by
  funext q
  change mixedStageAmbientTube G φ W.axes q.1.1 q.1.2.1
      (mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R) q.1.2.2 q.2) =
    mixedStageAmbientTube G φ W.axes q.1.1 q.1.2.1
      (mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W a)
        (rightMultiplyFrameMatrices (fixedReferenceMatrices W a R) q.1.2.2)
        (fixedReferenceEquiv W a R q.2))
  rw [arbitraryMatrix_direction_fixedReference W a R q.1.2.2 q.2]

theorem fderiv_ambient_eq_fixedReference (a R : NeckRay W) (q : Q) :
    fderiv ℝ (mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W R)) q =
      (fderiv ℝ (mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a))
          (fixedReferenceInput W a R q)).comp (fixedReferenceInput W a R) := by
  rw [ambient_eq_fixedReference φ W a R]
  exact (((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a)).differentiable
    (by simp) _).hasFDerivAt.comp q (fixedReferenceInput W a R).hasFDerivAt).fderiv

theorem ambientVertical_eq_fixedReference (a R : NeckRay W) (q : Q) :
    fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W R)) q =
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W a))
          (fixedReferenceInput W a R q)).comp
        (fixedReferenceEquiv W a R).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [fiberDerivative, fderiv_ambient_eq_fixedReference φ W a R,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have h : fixedReferenceInput W a R (0, x) = (0, fixedReferenceEquiv W a R x) := by
    change ((rightMultiplyFrameFeatures (fixedReferenceMatrices W a R)) 0,
      fixedReferenceEquiv W a R x) = (0, fixedReferenceEquiv W a R x)
    rw [map_zero]
  rw [h, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

theorem ambientHorizontal_eq_fixedReference (a R : NeckRay W) (q : Q) :
    mixedStageCompatibleCoreSpatialHorizontal G φ W.axes (neckCore W R) q =
      (mixedStageCompatibleCoreSpatialHorizontal G φ W.axes (neckCore W a)
          (fixedReferenceInput W a R q)).comp
        (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mixedStageCompatibleCoreSpatialHorizontal, fderiv_ambient_eq_fixedReference φ W a R,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have h : fixedReferenceInput W a R (x, 0) =
      (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R) x, 0) := by
    change (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R) x,
      fixedReferenceEquiv W a R 0) = (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R) x, 0)
    rw [map_zero]
  rw [h]

end Original

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ambient_eq_fixedReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.ambient_eq_fixedReference
