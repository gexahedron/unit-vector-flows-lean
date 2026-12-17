module

public import JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.TiltedTorusRotations

/-!
# Ambient transport of native round tangent vectors

The actual differential of a round rotation is matrix multiplication on
the physical tangent. It preserves the native model norm.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "R³" => (Fin 3 → ℝ)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- The ambient unweighted coordinate map of the actual round sphere is smooth. -/
theorem contMDiff_unitSphere_raw :
    ContMDiff (𝓡 2) 𝓘(ℝ, R³) ∞ (fun x : UnitSphere ↦ ofLp (x : Vec3)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The raw tangent readout is the derivative of the actual raw-coordinate map. -/
theorem sphereRawTangent_eq_mvfderiv (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    sphereRawTangent x v = mvfderiv (𝓡 2) (fun y : UnitSphere ↦ ofLp (y : Vec3)) x v := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hd := mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((contMDiff_coe_sphere (n := 2) (m := ∞) x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hd
  have h := DFunLike.congr_fun hd v
  exact h.symm

variable {A B N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace B]
  [TopologicalSpace N] [ChartedSpace B N] {I : ModelWithCorners ℝ A B}

/-- The ambient derivative of a composed sphere map reads its actual manifold derivative. -/
theorem sphereRawTangent_mfderiv (f : N → UnitSphere) (p : N)
    (hf : MDifferentiableAt I (𝓡 2) f p) (v : TangentSpace I p) :
    sphereRawTangent (f p) (mfderiv I (𝓡 2) f p v) =
      mvfderiv I (fun q ↦ ofLp (f q : Vec3)) p v := by
  let raw (x : UnitSphere) : R³ := ofLp (x : Vec3)
  have hd := mfderiv_comp p (g := raw) (contMDiff_unitSphere_raw.mdifferentiableAt (by simp)) hf
  rw [sphereRawTangent_eq_mvfderiv, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  exact (DFunLike.congr_fun hd v).symm

/-- An actual sphere rotation differentiates by its ambient matrix on the
native tangent. -/
theorem sphereRawTangent_sphereRotation (R : SO₃) (x : UnitSphere)
    (v : TangentSpace (𝓡 2) x) :
    sphereRawTangent (TiltedTorus.sphereRotation R x)
        (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation R) x v) =
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ sphereRawTangent x v := by
  let L := R.val.mulVecLin.toContinuousLinearMap
  let u (x : UnitSphere) : R³ := ofLp (x : Vec3)
  have h : u ∘ TiltedTorus.sphereRotation R = L ∘ u :=
    funext (TiltedTorus.sphereRotation_coordinates R)
  rw [sphereRawTangent_mfderiv _ _ ((TiltedTorus.sphereRotation R).contMDiff.mdifferentiableAt (by simp)),
    sphereRawTangent_eq_mvfderiv, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv (𝓡 2) 𝓘(ℝ, R³) (u ∘ TiltedTorus.sphereRotation R) x v =
    L (mfderiv (𝓡 2) 𝓘(ℝ, R³) u x v)
  rw [h, mfderiv_comp x L.differentiableAt.mdifferentiableAt
    (contMDiff_unitSphere_raw.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- Exact norm of the native tangent after round rotation. -/
theorem norm_cast_mfderiv_sphereRotation (R : SO₃) (x : UnitSphere)
    (v : TangentSpace (𝓡 2) x) :
    ‖tangentSpaceCastModel (𝓡 2) (TiltedTorus.sphereRotation R x)
        (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation R) x v)‖ =
      ‖tangentSpaceCastModel (𝓡 2) x v‖ := by
  let p := TiltedTorus.sphereRotation R x
  let w := mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation R) x v
  rw [← norm_mvfderiv_unitSphere_coe p w, ← norm_mvfderiv_unitSphere_coe x v]
  change ‖toLp 2 (sphereRawTangent p w)‖ = ‖toLp 2 (sphereRawTangent x v)‖
  rw [sphereRawTangent_sphereRotation]
  let O : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨R.val, R.property.1⟩
  have h := (Matrix.UnitaryGroup.toLinearIsometryEquiv O).norm_map
    (toLp 2 (sphereRawTangent x v))
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ofLp_toLp, O] using h

end JainFirst.Floer.V4
