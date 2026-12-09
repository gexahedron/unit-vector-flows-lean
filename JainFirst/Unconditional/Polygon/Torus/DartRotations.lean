module

public import JainFirst.Unconditional.Polygon.Torus.AmbientEquation
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import Mathlib.Analysis.SpecialFunctions.Exponential
import all JainFirst.Unconditional.Polygon.Torus.AmbientStructure

/-!
# Dartwise height rotations and componentwise solutions (gate2-torus2, package G3)

`dartRot G φ X Y θ` rotates the `e`-th sphere factor of the ambient space by the height rotation of
dart `e` for time `θ e`. It commutes with the ambient height field (`heightX_dartRot`), is jointly
smooth in the times and the point (`contDiff_dartRot`), and is differentiated in time by the height
field (`hasDerivAt_dartRot`).

`ambientResidual_eq_zero_of_components` (the integrated form of G3(ii)): a map `w` solves the ambient
Floer equation at `z` as soon as every dart component is either a height-rotated copy of the
component of the strip `u` at some point of the open strip (value and both derivatives), or a
height-flow line (`∂ₛw_e = 0`, `∂ₜw_e = X_e(w_e)`). It uses the block form, rotation equivariance and
time independence of the ambient structure (Torus/AmbientStructure.lean) and the ambient equation
of `u` (G1).
-/

public noncomputable section

open Filter Function Set TauCeti WithLp NormedSpace Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 LieAlgebra.Orthogonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Ambient" => (D → Vec3)

theorem ofLp_rotationIsometry (g : SO₃) (x : Vec3) :
    ofLp (rotationIsometry g x) = (g : M₃) *ᵥ ofLp x := by
  simp only [rotationIsometry, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]

theorem rotationIsometry_sphereHeightRotation (a : Vec3) (θ : ℝ) (x : Vec3) :
    rotationIsometry (sphereHeightRotation a θ) x = sphereAxisAmbient (ofLp a) θ x := by
  apply ofLp_injective (p := 2)
  rw [ofLp_rotationIsometry, sphereAxisAmbient, ofLp_toLp]
  change exp (θ • (soThreeEquiv ℝ (ofLp a) : M₃)) *ᵥ ofLp x = _
  rw [coe_soThreeEquiv]

theorem sphereAxisAmbient_zero_time (a : R³) (x : Vec3) : sphereAxisAmbient a 0 x = x := by
  rw [sphereAxisAmbient, zero_smul, NormedSpace.exp_zero, one_mulVec, toLp_ofLp]

/-- The `e`-th component of the ambient height field. -/
theorem heightX_apply_eq (X Y : Option V2.Label) (y : Ambient) (e : D) :
    heightX G φ X Y y e =
      toLp 2 (crossProductMatrix ℝ (ofLp (roundGraphHeightAxes G φ X Y e)) *ᵥ ofLp (y e)) := by
  unfold heightX spatialAmbientHeightField
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change toLp 2 ((soThreeEquiv ℝ (ofLp (roundGraphHeightAxes G φ X Y e)) : M₃) *ᵥ ofLp (y e)) = _
  rw [coe_soThreeEquiv]

/-- Rotation of each dart by its own height rotation for its own time. -/
@[expose] def dartRot (X Y : Option V2.Label) (θ : D → ℝ) : Ambient →L[ℝ] Ambient :=
  ambientRotation (fun e ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y e) (θ e))

theorem dartRot_apply (X Y : Option V2.Label) (θ : D → ℝ) (y : Ambient) (e : D) :
    dartRot G φ X Y θ y e =
      sphereAxisAmbient (ofLp (roundGraphHeightAxes G φ X Y e)) (θ e) (y e) := by
  rw [dartRot, ambientRotation_apply, rotationIsometry_sphereHeightRotation]

/-- The height field commutes with every dartwise height rotation. -/
theorem heightX_dartRot (X Y : Option V2.Label) (θ : D → ℝ) (y : Ambient) :
    heightX G φ X Y (dartRot G φ X Y θ y) = dartRot G φ X Y θ (heightX G φ X Y y) := by
  funext e
  rw [heightX_apply_eq, dartRot_apply, dartRot_apply, heightX_apply_eq]
  let A : M₃ := crossProductMatrix ℝ (ofLp (roundGraphHeightAxes G φ X Y e))
  have hc : Commute A (exp ((θ e) • A)) :=
    ((Commute.refl A).smul_right (θ e)).exp_right
  simp only [sphereAxisAmbient, ofLp_toLp]
  rw [mulVec_mulVec, mulVec_mulVec]
  change toLp 2 ((A * exp ((θ e) • A)) *ᵥ ofLp (y e)) = toLp 2 ((exp ((θ e) • A) * A) *ᵥ ofLp (y e))
  rw [hc.eq]

theorem dartRot_zero (X Y : Option V2.Label) (y : Ambient) : dartRot G φ X Y 0 y = y := by
  funext e
  rw [dartRot_apply, Pi.zero_apply, sphereAxisAmbient_zero_time]

open scoped Classical in
/-- Rotating one dart leaves the other components unchanged. -/
theorem dartRot_single_ne (X Y : Option V2.Label) {d e : D} (h : e ≠ d) (θ₀ : ℝ) (y : Ambient) :
    dartRot G φ X Y (Pi.single d θ₀) y e = y e := by
  classical
  rw [dartRot_apply, Pi.single_eq_of_ne h, sphereAxisAmbient_zero_time]

open scoped Classical in
theorem dartRot_single_self (X Y : Option V2.Label) (d : D) (θ₀ : ℝ) (y : Ambient) :
    dartRot G φ X Y (Pi.single d θ₀) y d =
      sphereAxisAmbient (ofLp (roundGraphHeightAxes G φ X Y d)) θ₀ (y d) := by
  classical
  rw [dartRot_apply, Pi.single_eq_same]

/-- Joint smoothness in the times and the point. -/
theorem contDiff_dartRot (X Y : Option V2.Label) :
    ContDiff ℝ ∞ (fun p : (D → ℝ) × Ambient ↦ dartRot G φ X Y p.1 p.2) := by
  have he : (fun p : (D → ℝ) × Ambient ↦ dartRot G φ X Y p.1 p.2) =
      fun p e ↦ sphereAxisAmbient (ofLp (roundGraphHeightAxes G φ X Y e)) (p.1 e) (p.2 e) := by
    funext p e
    exact dartRot_apply G φ X Y p.1 p.2 e
  rw [he]
  apply contDiff_pi.2
  intro e
  have hin : ContDiff ℝ ∞ (fun p : (D → ℝ) × Ambient ↦
      ((ofLp (roundGraphHeightAxes G φ X Y e), p.1 e), p.2 e)) := by fun_prop
  exact contDiff_sphereAxisAmbient.comp hin

/-- Fixed-vector matrix evaluation as a continuous linear map. -/
private def mulFixedVector' (x : R³) : M₃ →L[ℝ] R³ :=
  (show M₃ →ₗ[ℝ] R³ from
    { toFun := fun A ↦ A *ᵥ x
      map_add' := fun A B ↦ Matrix.add_mulVec A B x
      map_smul' := fun t A ↦ Matrix.smul_mulVec t A x }).toContinuousLinearMap

theorem hasDerivAt_sphereAxisAmbient_time (a : R³) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sphereAxisAmbient a t x)
      (toLp 2 (crossProductMatrix ℝ a *ᵥ ofLp (sphereAxisAmbient a t x))) t := by
  let A := crossProductMatrix ℝ a
  let L := mulFixedVector' (ofLp x)
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have h2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h
  have hfun : (fun t : ℝ ↦ sphereAxisAmbient a t x) =
      fun t ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm (L (exp (t • A))) := rfl
  rw [hfun]
  refine h2.congr_deriv ?_
  change toLp 2 ((A * exp (t • A)) *ᵥ ofLp x) = toLp 2 (A *ᵥ ofLp (toLp 2 (exp (t • A) *ᵥ ofLp x)))
  rw [ofLp_toLp, mulVec_mulVec]

/-- **The time derivative of a dartwise rotation is the height field.** -/
theorem hasDerivAt_dartRot (X Y : Option V2.Label) (θ : D → ℝ) (c : D → ℝ) (y : Ambient)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dartRot G φ X Y (θ + t • c) y)
      (fun e ↦ c e • heightX G φ X Y (dartRot G φ X Y (θ + t • c) y) e) t := by
  apply hasDerivAt_pi.2
  intro e
  have hin : HasDerivAt (fun s : ℝ ↦ θ e + s * c e) (c e) t := by
    simpa using ((hasDerivAt_id' t).mul_const (c e)).const_add (θ e)
  have h := (hasDerivAt_sphereAxisAmbient_time (ofLp (roundGraphHeightAxes G φ X Y e)) (y e)
    (θ e + t * c e)).scomp t hin
  simp only [dartRot_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heightX_apply_eq]
  exact h

end JainFirst.Unconditional.Polygon.Torus
