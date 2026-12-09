module

public import JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
public import JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-!
# Exact model alignment of the retained rotation frames

The model comparison is fixed at one common physical point. If the two
families have the same relative rotation from that anchor, the very same
constant model isometry intertwines their ambient frames everywhere on the
component window. This uses the actual frames and does not choose another
trivialization. Continuation O3 identities supply the relative rotation law.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (transpose_mul_self_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

variable {D : Type} [Fintype D]
  {u v : C(Square, D → UnitSphere)}

local notation "Fibre" => D → Plane
local notation "Iₛ" => sphereProductModel D

/-- A retained rotation field preserves the original product model norm. -/
theorem norm_rotation_tangentFromModel
    (F : RotationField u) (q : Square) (x : Fibre) :
    ‖tangentSpaceCastModel Iₛ (u q) (F.tangentFromModel q x)‖ = ‖x‖ := by
  rw [F.tangentFromModel_apply]
  let a := (tangentSpaceCastModel Iₛ (u (mid, mid))).symm x
  let R := JainFirst.TiltedTorus.productRotation (F.rotations q)
  let y : Fibre := mfderiv Iₛ Iₛ R (u (mid, mid)) a
  change ‖y‖ = ‖x‖
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro d _
  apply Subtype.ext
  change ‖y d‖ = ‖x d‖
  have hd : y d = (mfderiv (𝓡 2) (𝓡 2)
      (JainFirst.TiltedTorus.sphereRotation (F.rotations q d))
      (u (mid, mid) d) (a d) : Plane) :=
    JainFirst.TiltedTorus.mfderiv_productRotation (F.rotations q) (u (mid, mid)) a d
  rw [hd]
  exact norm_cast_mfderiv_sphereRotation (F.rotations q d) (u (mid, mid) d) (a d)

/-- The literal native model reader of a given rotation frame. -/
def rotationModelRead (F : RotationField u) (q : Square) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  { ((F.tangentFromModel q).trans
      (tangentSpaceCastModel Iₛ (u q))).toLinearEquiv with
    norm_map' := norm_rotation_tangentFromModel F q }

/-- The native reader is exactly the original ambient rotation action. -/
theorem rotationModelRead_raw (F : RotationField u)
    (q : Square) (x : Fibre) (d : D) :
    sphereRawTangent (u q d) (rotationModelRead F q x d) =
      F.matrixMap q d *ᵥ sphereRawTangent (u (mid, mid) d) (x d) := by
  have h := F.ambient_apply q x d
  rw [sphereProductInclusion_mfderiv_apply] at h
  exact h

/-- Compare the original frames at one anchor. This is a constant
isometry of their original model fibres, canonically determined by the two
supplied frames at the fixed anchor. -/
def rotationModelComparison (A : RotationField u) (B : RotationField v)
    (q₀ r₀ : Square) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  (rotationModelRead A q₀).trans (rotationModelRead B r₀).symm

theorem rotationModelRead_comparison (A : RotationField u) (B : RotationField v)
    (q₀ r₀ : Square) (x : Fibre) :
    rotationModelRead B r₀ (rotationModelComparison A B q₀ r₀ x) =
      rotationModelRead A q₀ x :=
  (rotationModelRead B r₀).apply_symm_apply _

/-- At the same physical anchor, the comparison identifies the two actual
ambient tangent maps, with their original base points and model norms. -/
theorem ambient_rotationModelComparison (A : RotationField u) (B : RotationField v)
    (q₀ r₀ : Square) (hpoint : u q₀ = v r₀) (x : Fibre) :
    B.ambientFrame.matrix r₀ (rotationModelComparison A B q₀ r₀ x) =
      A.ambientFrame.matrix q₀ x := by
  funext d
  apply ofLp_injective (p := 2)
  change ofLp (continuationRetainedReadRotation (v (mid, mid) d)
      (B.matrixMap r₀ d) (rotationModelComparison A B q₀ r₀ x d)) =
    ofLp (continuationRetainedReadRotation (u (mid, mid) d) (A.matrixMap q₀ d) (x d))
  rw [continuationRetainedReadRotation_apply, continuationRetainedReadRotation_apply,
    ← rotationModelRead_raw B, ← rotationModelRead_raw A, hpoint]
  exact congrArg (sphereRawTangent (v r₀ d))
    (congrFun (rotationModelRead_comparison A B q₀ r₀ x) d)

private theorem relative_matrix_action
    (A₀ B₀ A B : M₃) (hA₀ : A₀ ∈ SO₃) (hB₀ : B₀ ∈ SO₃)
    (hratio : B * B₀ᵀ = A * A₀ᵀ) (x y : Fin 3 → ℝ)
    (hanchor : B₀ *ᵥ y = A₀ *ᵥ x) : B *ᵥ y = A *ᵥ x := by
  calc
    B *ᵥ y = (B * B₀ᵀ) *ᵥ (B₀ *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        transpose_mul_self_of_mem hB₀, Matrix.mul_one]
    _ = (A * A₀ᵀ) *ᵥ (A₀ *ᵥ x) := by rw [hratio, hanchor]
    _ = A *ᵥ x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        transpose_mul_self_of_mem hA₀, Matrix.mul_one]

/-- The same constant anchor comparison identifies the full ambient
frame on every point with the same relative rotation. The continuation
O3 formulas prove this hypothesis by cancelling each constant alignment. -/
theorem ambient_rotationModelComparison_of_ratio
    (A : RotationField u) (B : RotationField v)
    (q₀ r₀ q r : Square) (hpoint : u q₀ = v r₀)
    (hratio : ∀ d, B.matrix d r * (B.matrix d r₀)ᵀ =
      A.matrix d q * (A.matrix d q₀)ᵀ) (x : Fibre) :
    B.ambientFrame.matrix r (rotationModelComparison A B q₀ r₀ x) =
      A.ambientFrame.matrix q x := by
  have ha := ambient_rotationModelComparison A B q₀ r₀ hpoint x
  funext d
  apply ofLp_injective (p := 2)
  have hd := congrArg (fun a : D → Vec3 ↦ ofLp (a d)) ha
  change ofLp (continuationRetainedReadRotation (v (mid, mid) d)
      (B.matrixMap r₀ d) (rotationModelComparison A B q₀ r₀ x d)) =
    ofLp (continuationRetainedReadRotation (u (mid, mid) d)
      (A.matrixMap q₀ d) (x d)) at hd
  rw [continuationRetainedReadRotation_apply, continuationRetainedReadRotation_apply] at hd
  change ofLp (continuationRetainedReadRotation (v (mid, mid) d)
      (B.matrixMap r d) (rotationModelComparison A B q₀ r₀ x d)) =
    ofLp (continuationRetainedReadRotation (u (mid, mid) d) (A.matrixMap q d) (x d))
  rw [continuationRetainedReadRotation_apply, continuationRetainedReadRotation_apply]
  exact relative_matrix_action (A.matrix d q₀) (B.matrix d r₀)
    (A.matrix d q) (B.matrix d r) (A.orthogonal d q₀) (B.orthogonal d r₀)
    (hratio d) (sphereRawTangent (u (mid, mid) d) (x d))
      (sphereRawTangent (v (mid, mid) d) (rotationModelComparison A B q₀ r₀ x d)) hd

end JainFirst.Unconditional.ContinuationPhysicalPhase
