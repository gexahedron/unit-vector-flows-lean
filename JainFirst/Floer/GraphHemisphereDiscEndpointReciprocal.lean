module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionSphere
public import JainFirst.Floer.RoundDiscProductEquatorCircleTangent
public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import all JainFirst.EquatorAreaSymmetry
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.NativeInterface.V2.Data

/-!
# Original scalar equator geometry under the reciprocal sphere rotation

The outer hemisphere uses the genuine round reciprocal rotation. Its
intrinsic circle inversion gives the same original equator presentation,
and the inverse physical differential preserves the actual tangent norm.
These are geometric statements about the frame already retained by the
graph factor, independent of any choice of endpoint chart.
-/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "B" => roundDiscEquatorEndpointBrane
local notation "R" => roundTorusMovingHemisphereDiscReciprocalRotation
local notation "φ" => TiltedTorus.sphereRotation R
local notation "tr" => roundDiscHamiltonianTransport_frame
local notation "trB" => roundDiscHamiltonianTransportBrane

private def graphHemisphereEndpointCircleInversion : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  contMDiff_toFun := smooth_circleInv
  contMDiff_invFun := smooth_circleInv

local notation "κ" => graphHemisphereEndpointCircleInversion

private theorem graphHemisphereEndpointReciprocal_reparametrized
    (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    (trB φ B).TangentAt x v ↔ (B).TangentAt x v := by
  let B' := trB φ B
  let b : Circle → UnitSphere := fun a ↦ (roundDiscSphereEquatorPoint a).val
  let b' : Circle → UnitSphere := φ ∘ b
  have h (a : Circle) : b' a = b (κ a) :=
    roundTorusMovingHemisphereDiscReciprocal_circle a
  have h' : b' = b ∘ κ := funext h
  have hB : ContMDiff (𝓡 1) (𝓡 2) ∞ b := contMDiff_roundDiscEquatorEndpointBrane
  have hd (a : Circle) :
      (mfderiv (𝓡 1) (𝓡 2) b' a : TangentSpace (𝓡 1) a →L[ℝ] F) =
        (mfderiv (𝓡 1) (𝓡 2) b (κ a)).comp (mfderiv (𝓡 1) (𝓡 1) κ a) := by
    rw [h', mfderiv_comp a (hB.mdifferentiable (by simp) _)
      ((κ).mdifferentiable (by simp) _)]
  constructor
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change Circle at a
    change TangentSpace (𝓡 1) a at w
    let w' := mfderiv (𝓡 1) (𝓡 1) κ a w
    have H : B'.embedding a = (B).embedding (κ a) := h a
    refine ⟨κ a, H.symm.trans ha, mfderiv (𝓡 1) (𝓡 2) b (κ a) w', ⟨w', rfl⟩, ?_⟩
    have he := DFunLike.congr_fun (hd a) w
    change (mfderiv (𝓡 1) (𝓡 2) b' a w : F) = mfderiv (𝓡 1) (𝓡 2) b (κ a) w' at he
    exact he.symm.trans (hw.trans hv)
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change Circle at a
    obtain ⟨a₀, rfl⟩ := (κ).surjective a
    change TangentSpace (𝓡 1) (κ a₀) at w
    let D := (κ).mfderivToContinuousLinearEquiv (by simp) a₀
    let w₀ := D.symm w
    have H := DFunLike.congr_fun ((κ).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := a₀)) w₀
    have hW : mfderiv (𝓡 1) (𝓡 1) κ a₀ w₀ = w :=
      H.symm.trans (D.apply_symm_apply w)
    have H' : B'.embedding a₀ = (B).embedding (κ a₀) := h a₀
    refine ⟨a₀, H'.trans ha, mfderiv (𝓡 1) (𝓡 2) b' a₀ w₀, ⟨w₀, rfl⟩, ?_⟩
    have he := DFunLike.congr_fun (hd a₀) w₀
    change (mfderiv (𝓡 1) (𝓡 2) b' a₀ w₀ : F) =
      mfderiv (𝓡 1) (𝓡 2) b (κ a₀) (mfderiv (𝓡 1) (𝓡 1) κ a₀ w₀) at he
    rw [hW] at he
    exact he.trans (hw.trans hv)

/-- The reciprocal map preserves the original smooth equator tangent
because its restriction is the actual intrinsic circle inversion. -/
theorem graphHemisphereEndpointReciprocal_tangentAt
    (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    (B).TangentAt (φ x) (mfderiv (𝓡 2) (𝓡 2) φ x v) ↔ (B).TangentAt x v :=
  (graphHemisphereEndpointReciprocal_reparametrized (φ x)
    (mfderiv (𝓡 2) (𝓡 2) φ x v)).symm.trans
      (roundDiscHamiltonianTransportBrane_tangentAt φ B
        contMDiff_roundDiscEquatorEndpointBrane x v)

private theorem graphHemisphereEndpointReciprocal_inverse_frame_read
    (x : UnitSphere) (v : TangentSpace (𝓡 2) (φ x)) :
    mfderiv (𝓡 2) (𝓡 2) φ x (((φ).mfderivToContinuousLinearEquiv (by simp) x).symm v) = v := by
  rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe φ (by simp)]
  exact ((φ).mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v

/-- The transported inverse frame reads the same raw boundary plane as
the original equator tangent at the literal rotated physical point. -/
theorem graphHemisphereEndpointReciprocal_frame_tangent
    (x : UnitSphere) (b : TangentSpace (𝓡 2) x ≃L[ℝ] F) (P : Submodule ℝ F)
    (h : ∀ w, b w ∈ P ↔ (B).TangentAt x w)
    (v : TangentSpace (𝓡 2) (φ x)) :
    tr φ b v ∈ P ↔ (B).TangentAt (φ x) v := by
  let w := ((φ).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv (𝓡 2) (𝓡 2) φ x w = v :=
    graphHemisphereEndpointReciprocal_inverse_frame_read x v
  rw [← hw, roundDiscHamiltonianTransport_frame_read, graphHemisphereEndpointReciprocal_tangentAt]
  exact h w

/-- The actual round isometry preserves both frame estimates with the
same constant, including the inverse estimate in the native sphere model. -/
theorem graphHemisphereEndpointReciprocal_frame_bounds
    (x : UnitSphere) (b : TangentSpace (𝓡 2) x ≃L[ℝ] F) (C : ℝ)
    (hb : ∀ w, ‖b w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) x w‖ ∧
      ‖tangentSpaceCastModel (𝓡 2) x w‖ ≤ C * ‖b w‖)
    (v : TangentSpace (𝓡 2) (φ x)) :
    ‖tr φ b v‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) (φ x) v‖ ∧
      ‖tangentSpaceCastModel (𝓡 2) (φ x) v‖ ≤ C * ‖tr φ b v‖ := by
  let w := ((φ).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv (𝓡 2) (𝓡 2) φ x w = v :=
    graphHemisphereEndpointReciprocal_inverse_frame_read x v
  have hn := norm_cast_mfderiv_sphereRotation R x w
  rw [hw] at hn
  change ‖b w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) (φ x) v‖ ∧
    ‖tangentSpaceCastModel (𝓡 2) (φ x) v‖ ≤ C * ‖b w‖
  rw [hn]
  exact hb w

end JainFirst.NativeInterface.V2
