module

public import JainFirst.Pairwise.TrineEndpointFlow
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
public import JainFirst.TrineLagrangian
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Native tangent pairings at the four height chords

The pairing below uses the actual endpoint chart differential, the native
product symplectic form, and the differential of the actual reverse height
flow.  Its determinant has opposite signs under either endpoint involution.
The intrinsic Floer index-parity comparison is not asserted here.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem height_angleMap_derivative_zero : fderiv ℝ TrineAngles.angleMap 0 = 0 := by
  have hd := (TrineAngles.contDiffAt_angleMap
    (show (0 : ℝ × ℝ) ∈ TrineAngles.domain by
      norm_num [TrineAngles.domain, TrineAngles.discriminant])).differentiableAt (by simp)
  have he : (fun z : ℝ × ℝ ↦ TrineAngles.angleMap (-z)) = TrineAngles.angleMap :=
    funext TrineAngles.angleMap_even
  have h := HasFDerivAt.comp (f := fun z : ℝ × ℝ ↦ -z) (g := TrineAngles.angleMap) (0 : ℝ × ℝ) (by simpa using hd.hasFDerivAt) (hasFDerivAt_id (0 : ℝ × ℝ)).neg
  change HasFDerivAt (fun z : ℝ × ℝ ↦ TrineAngles.angleMap (-z)) _ _ at h
  rw [he] at h
  have hh := h.unique hd.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have hh' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L v) hh
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hh'
  apply Prod.ext
  · have hj := congrArg (fun z : ℝ × ℝ ↦ z.1) hh'
    change -((fderiv ℝ TrineAngles.angleMap 0) v).1 = ((fderiv ℝ TrineAngles.angleMap 0) v).1 at hj
    change ((fderiv ℝ TrineAngles.angleMap 0) v).1 = 0
    linarith
  · have hj := congrArg (fun z : ℝ × ℝ ↦ z.2) hh'
    change -((fderiv ℝ TrineAngles.angleMap 0) v).2 = ((fderiv ℝ TrineAngles.angleMap 0) v).2 at hj
    change ((fderiv ℝ TrineAngles.angleMap 0) v).2 = 0
    linarith
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
private theorem height_nativeAnglePoint_rotation (z : SphereCylinder.angleDomain) (hz : z.val.2 = 0) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, SphereCylinder.Plane) (𝓡 2) SphereCylinder.nativeAnglePoint z
      (v 2, v 0 * Real.sin z.val.1 - v 1 * Real.cos z.val.1) =
      sphereRotationAction (soThreeEquiv ℝ v) (SphereCylinder.nativeAnglePoint z) := by
  apply injective_mvfderiv_subtypeVal_sphere (SphereCylinder.nativeAnglePoint z)
  rw [SphereCylinder.nativeAnglePoint_ambient_derivative,
    mvfderiv_sphereRotationAction_apply, coe_soThreeEquiv, crossProductMatrix_mulVec]
  ext i
  fin_cases i <;>
    simp [SphereCylinder.angleDerivative_apply, SphereCylinder.nativeAnglePoint_coe,
      SphereCylinder.angleVector, SphereCylinder.radius, hz, crossProduct] <;> ring

/-- Coefficients of the three rotation directions in the actual endpoint chart. -/
def heightLowerCoordinates (input : Bool) (v : Fin 3 → ℝ) : Space :=
  let s := Real.cos (endAngle false input)
  ((v 2, 0), ((-s * (Real.sqrt 3 * v 0 + v 1) / 2, 0),
    (s * (Real.sqrt 3 * v 0 - v 1) / 2, 0)))

/-- The ordered three equatorial angle directions.  The chart on the other
component interchanges the last two physical sphere factors. -/
def heightUpperCoordinates (other : Bool) (v : Fin 3 → ℝ) : Space :=
  ((v 0, 0), ((0, (if other then v 2 else v 1) - v 0),
    (0, (if other then v 1 else v 2) - v 0)))

def heightLowerFrame (other input : Bool) (v : Fin 3 → ℝ) :
    TangentSpace I₃ (globalArcEndPoint other input) :=
  trineEndpointDerivative other input (heightLowerCoordinates input v)

def heightUpperFrame (other input : Bool) (v : Fin 3 → ℝ) :
    TangentSpace I₃ (globalArcEndPoint other input) :=
  trineEndpointDerivative other input (heightUpperCoordinates other v)

private theorem height_coordinates_derivative_axis (q : ℝ) :
    fderiv ℝ coordinates (axisPoint q) = linearCoordinates := by
  have hz : momenta (axisPoint q) ∈ TrineAngles.domain := (axisPoint q).property.1
  rw [(hasFDerivAt_coordinates hz).fderiv]
  have hm : momenta (axisPoint q) = 0 := by simp [momenta, axisPoint, aL, cL]
  rw [hm, height_angleMap_derivative_zero]
  simp

private theorem height_two_pi_thirds :
    Real.cos (2 * Real.pi / 3) = -1 / 2 ∧
      Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three]

private theorem height_lower_linear_coordinates (input : Bool) (v : Fin 3 → ℝ) :
    linearCoordinates (heightLowerCoordinates input v) =
      let q := endAngle false input
      ((v 2, v 0 * Real.sin q - v 1 * Real.cos q),
        ((v 2, v 0 * Real.sin (q + 2 * Real.pi / 3) -
          v 1 * Real.cos (q + 2 * Real.pi / 3)),
         (v 2, v 0 * Real.sin (q - 2 * Real.pi / 3) -
          v 1 * Real.cos (q - 2 * Real.pi / 3)))) := by
  obtain ⟨hc, hs⟩ := height_two_pi_thirds
  cases input <;> ext <;>
    simp [heightLowerCoordinates, linearCoordinates, qL, pL, aL, bL, cL, dL,
      endAngle, arcEnd, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub, hc, hs] <;> ring

private theorem height_ambientMap_lower_frame (input : Bool) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Space) I₃ ambientMap (axisPoint (endAngle false input))
      (heightLowerCoordinates input v) =
        trineRotationAction (soThreeEquiv ℝ v) (ambientMap (axisPoint (endAngle false input))) := by
  rw [ambientMap_derivative, height_coordinates_derivative_axis, height_lower_linear_coordinates]
  let z := axisPoint (endAngle false input)
  have h₁ : (firstAngle z).val = (endAngle false input, 0) := by
    change (coordinates z).1 = _
    rw [coordinates_axisPoint]
  have h₂ : (secondAngle z).val = (endAngle false input + 2 * Real.pi / 3, 0) := by
    change (coordinates z).2.1 = _
    rw [coordinates_axisPoint]
  have h₃ : (thirdAngle z).val = (endAngle false input - 2 * Real.pi / 3, 0) := by
    change (coordinates z).2.2 = _
    rw [coordinates_axisPoint]
  have r₁ := height_nativeAnglePoint_rotation (firstAngle z) (by rw [h₁]) v
  have r₂ := height_nativeAnglePoint_rotation (secondAngle z) (by rw [h₂]) v
  have r₃ := height_nativeAnglePoint_rotation (thirdAngle z) (by rw [h₃]) v
  rw [h₁] at r₁
  rw [h₂] at r₂
  rw [h₃] at r₃
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa only [trineRotationAction, InfinitesimalAction.prod_apply, ambientMap,
      Manifold.prodVectorField_fst, z, Prod.fst, Prod.snd] using r₁
  · simpa only [trineRotationAction, InfinitesimalAction.prod_apply, ambientMap,
      Manifold.prodVectorField_fst, Manifold.prodVectorField_snd, z, Prod.fst, Prod.snd] using r₂
  · simpa only [trineRotationAction, InfinitesimalAction.prod_apply, ambientMap,
      Manifold.prodVectorField_snd, z, Prod.fst, Prod.snd] using r₃

/-- The lower frame is the actual global diagonal rotation field, not merely a
coordinate frame with a chosen sign. -/
theorem heightLowerFrame_eq_rotation (other input : Bool) (v : Fin 3 → ℝ) :
    heightLowerFrame other input v =
      trineRotationAction (soThreeEquiv ℝ v) (globalArcEndPoint other input) := by
  unfold heightLowerFrame
  change (trineEndpointDerivative other input).toContinuousLinearMap _ = _
  have hD := (trineEndpointDerivative_eq_mfderiv other input).trans
    (trineArcChart_mfderiv_coe other false (axisPoint (endAngle false input)))
  rw [hD]
  cases other
  · exact height_ambientMap_lower_frame input v
  · change mfderiv 𝓘(ℝ, Space) I₃ (swapLast ∘ ambientMap)
      (axisPoint (endAngle false input)) _ = _
    rw [mfderiv_comp_apply _ (swapLast.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_ambientMap.mdifferentiableAt (by simp)),
      height_ambientMap_lower_frame, swapLast_derivative]
    apply Prod.ext
    · simp [trineRotationAction, InfinitesimalAction.prod_apply,
        Manifold.prodVectorField_fst, globalArcEndPoint, circleMap, otherAmbientMap]
    · apply Prod.ext <;> simp [trineRotationAction, InfinitesimalAction.prod_apply,
        Manifold.prodVectorField_fst, Manifold.prodVectorField_snd, globalArcEndPoint,
        circleMap, otherAmbientMap]

/-- The actual infinitesimal rotations of the three equatorial circle factors,
in their fixed physical order. -/
def heightTorusRotationFrame (p : TrineProduct) (v : Fin 3 → ℝ) : TangentSpace I₃ p :=
  (sphereRotationAction (soThreeEquiv ℝ ![0, 0, v 0]) p.1,
    (sphereRotationAction (soThreeEquiv ℝ ![0, 0, v 1]) p.2.1,
      sphereRotationAction (soThreeEquiv ℝ ![0, 0, v 2]) p.2.2))

private theorem height_upper_linear_coordinates (other : Bool) (v : Fin 3 → ℝ) :
    linearCoordinates (heightUpperCoordinates other v) =
      ((v 0, 0), ((if other then v 2 else v 1, 0),
        (if other then v 1 else v 2, 0))) := by
  cases other <;> ext <;>
    simp [heightUpperCoordinates, linearCoordinates, qL, pL, aL, bL, cL, dL]

private theorem height_ambientMap_upper_frame (input : Bool) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Space) I₃ ambientMap (axisPoint (endAngle false input))
      (heightUpperCoordinates false v) =
        heightTorusRotationFrame (ambientMap (axisPoint (endAngle false input))) v := by
  rw [ambientMap_derivative, height_coordinates_derivative_axis, height_upper_linear_coordinates]
  let z := axisPoint (endAngle false input)
  have h₁ : (firstAngle z).val.2 = 0 := by
    change (coordinates z).1.2 = _
    rw [coordinates_axisPoint]
  have h₂ : (secondAngle z).val.2 = 0 := by
    change (coordinates z).2.1.2 = _
    rw [coordinates_axisPoint]
  have h₃ : (thirdAngle z).val.2 = 0 := by
    change (coordinates z).2.2.2 = _
    rw [coordinates_axisPoint]
  have r₁ := height_nativeAnglePoint_rotation (firstAngle z) h₁ ![0, 0, v 0]
  have r₂ := height_nativeAnglePoint_rotation (secondAngle z) h₂ ![0, 0, v 1]
  have r₃ := height_nativeAnglePoint_rotation (thirdAngle z) h₃ ![0, 0, v 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    zero_mul, sub_zero] at r₁ r₂ r₃
  exact Prod.ext r₁ (Prod.ext r₂ r₃)

/-- The upper frame is exactly the global ordered frame of native equatorial
circle rotations. -/
theorem heightUpperFrame_eq_torusRotation (other input : Bool) (v : Fin 3 → ℝ) :
    heightUpperFrame other input v =
      heightTorusRotationFrame (globalArcEndPoint other input) v := by
  unfold heightUpperFrame
  change (trineEndpointDerivative other input).toContinuousLinearMap _ = _
  have hD := (trineEndpointDerivative_eq_mfderiv other input).trans
    (trineArcChart_mfderiv_coe other false (axisPoint (endAngle false input)))
  rw [hD]
  cases other
  · exact height_ambientMap_upper_frame input v
  · change mfderiv 𝓘(ℝ, Space) I₃ (swapLast ∘ ambientMap)
      (axisPoint (endAngle false input))
        (heightUpperCoordinates false ![v 0, v 2, v 1]) = _
    rw [mfderiv_comp_apply _ (swapLast.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_ambientMap.mdifferentiableAt (by simp)),
      height_ambientMap_upper_frame, swapLast_derivative]
    rfl

/-- The genuine reverse-flow transport of the upper tangent vector. -/
def heightTransportedUpperFrame (other input : Bool) (ε : ℝ) (v : Fin 3 → ℝ) :
    TangentSpace I₃ (globalArcEndPoint other input) :=
  mfderiv I₃ I₃ (trineInterpolatedFlow ε 1 (-1)) (globalArcEndPoint other input)
    (heightUpperFrame other input v)

theorem heightLowerFrame_tangent (other input : Bool) (v : Fin 3 → ℝ) :
    (trineArcBrane false).TangentAt (globalArcEndPoint other input)
      (heightLowerFrame other input v) := by
  rw [heightLowerFrame, trineEndpointDerivative_mem_tangentAt]
  simp [heightLowerCoordinates, trineArcCoordinatePlane_false_iff]

theorem heightUpperFrame_tangent (other input : Bool) (v : Fin 3 → ℝ) :
    (trineArcBrane true).TangentAt (globalArcEndPoint other input)
      (heightUpperFrame other input v) := by
  rw [heightUpperFrame, trineEndpointDerivative_mem_tangentAt]
  simp [heightUpperCoordinates, trineArcCoordinatePlane_true_iff]

/-- The ordered pairing of the actual lower frame and actual transported upper
frame.  There is no premise identifying a model pairing with the native form. -/
def heightIntersectionMatrix (other input : Bool) (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ trineProductForm.eval₂ (globalArcEndPoint other input)
    (heightLowerFrame other input (Pi.single i 1))
    (heightTransportedUpperFrame other input ε (Pi.single j 1))

theorem heightIntersectionMatrix_eq (other input : Bool) (ε : ℝ) :
    heightIntersectionMatrix other input ε =
      let s := Real.cos (endAngle false input)
      let t : ℝ := if other then -1 else 1
      !![0, -t * s * Real.sqrt 3 / 2, t * s * Real.sqrt 3 / 2;
         s * Real.cos ε, -s / 2, -s / 2;
         s * Real.sin ε, 0, 0] := by
  ext i j
  simp only [heightIntersectionMatrix, heightLowerFrame, heightTransportedUpperFrame,
    heightUpperFrame, trineInterpolatedFlow_mfderiv_endpoint, trineEndpointDerivative_area]
  fin_cases i <;> fin_cases j <;> cases other <;> cases input <;>
    simp [heightLowerCoordinates, heightUpperCoordinates, TrineHeightInterpolation.linearFlow,
      endAngle, arcEnd, area, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> ring

/-- The native determinant is the sign of the component times the sign of the
first-sphere endpoint, multiplied by a strictly positive factor for `0 < ε < π`. -/
theorem det_heightIntersectionMatrix (other input : Bool) (ε : ℝ) :
    (heightIntersectionMatrix other input ε).det =
      (if other then (-1 : ℝ) else 1) * Real.cos (endAngle false input) *
        (Real.sqrt 3 / 2) * Real.sin ε := by
  rw [heightIntersectionMatrix_eq]
  cases other <;> cases input <;>
    simp [Matrix.det_fin_three, endAngle, arcEnd] <;> ring

theorem det_heightIntersectionMatrix_swap (other input : Bool) (ε : ℝ) :
    (heightIntersectionMatrix (!other) input ε).det =
      -(heightIntersectionMatrix other input ε).det := by
  rw [det_heightIntersectionMatrix, det_heightIntersectionMatrix]
  cases other <;> simp

theorem det_heightIntersectionMatrix_reverse (other input : Bool) (ε : ℝ) :
    (heightIntersectionMatrix other (!input) ε).det =
      -(heightIntersectionMatrix other input ε).det := by
  rw [det_heightIntersectionMatrix, det_heightIntersectionMatrix]
  cases input <;> simp [endAngle, arcEnd]

theorem det_heightIntersectionMatrix_ne_zero (other input : Bool) {ε : ℝ}
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    (heightIntersectionMatrix other input ε).det ≠ 0 := by
  rw [det_heightIntersectionMatrix]
  have hs : Real.sin ε ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hε hπ).ne'
  have hroot : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  cases other <;> cases input <;> simp [endAngle, arcEnd, hs, hroot]

/-- The endpoint degree read from the proved actual ordered pairing.  Its
identification with a strip Fredholm index requires the ordinary index-parity
theorem and is deliberately separate from this geometric calculation. -/
def heightIntersectionDegree (other input : Bool) (ε : ℝ) : ZMod 2 :=
  Native.StripAnalysis.orientedIntersectionDegree (heightIntersectionMatrix other input ε).det

theorem heightIntersectionDegree_eq (other input : Bool) {ε : ℝ}
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    heightIntersectionDegree other input ε = if other = input then 0 else 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hε hπ
  rw [heightIntersectionDegree, Native.StripAnalysis.orientedIntersectionDegree,
    det_heightIntersectionMatrix]
  cases other <;> cases input <;> simp [endAngle, arcEnd, hs, hs.le]

end JainFirst.Pairwise.TrineAmbient
