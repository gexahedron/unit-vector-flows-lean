module

public import JainFirst.Pairwise.TrineEndpointHessian
public import JainFirst.Pairwise.TrineArcLabels
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
import all JainFirst.Pairwise.TrineEndpointHessian
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-!
# The native Hamiltonian linearization at the four trine endpoints

The derivative of the actual Hamiltonian vector field is conjugate, by the
actual symplectic chart derivative, to the explicit six-dimensional linear
field. The sign is the positive-contraction convention of the native field.
No identification of a native derivative with a quadratic model is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem trineEndpoint_axis_mem_chart (other input : Bool) :
    trineArcAxis (endAngle false input) ∈ (trineArcChart other false).source := by
  apply trineArcAxis_mem_chart
  cases input <;> simp [trineArcAngleInterval, endAngle, arcEnd, Real.pi_nonneg]

/-- The derivative of the actual trine chart at the chosen constant endpoint. -/
def trineEndpointDerivative (other input : Bool) :
    Space ≃L[ℝ] TangentSpace I₃ (globalArcEndPoint other input) :=
  trineArcChartDerivative other false (trineArcAxis (endAngle false input))
    (trineEndpoint_axis_mem_chart other input)

theorem trineEndpointDerivative_eq_mfderiv (other input : Bool) :
    (trineEndpointDerivative other input).toContinuousLinearMap =
      mfderiv IS I₃ (trineArcChart other false) (trineArcAxis (endAngle false input)) :=
  trineArcChartDerivative_eq_mfderiv other false _ _

/-- The endpoint derivative preserves the actual native symplectic form. -/
theorem trineEndpointDerivative_area (other input : Bool) (v w : Space) :
    trineProductForm.eval₂ (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) (trineEndpointDerivative other input w) =
        area v w := by
  have h := circleMap_area other (axisPoint (endAngle false input)) v w
  have hD := trineArcChart_mfderiv_coe other false (axisPoint (endAngle false input))
  have hD' : (trineEndpointDerivative other input).toContinuousLinearMap =
      mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input)) :=
    (trineEndpointDerivative_eq_mfderiv other input).trans hD
  change trineProductForm.eval₂ (globalArcEndPoint other input)
    ((mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input))) v)
    ((mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input))) w) = area v w at h
  rw [← hD'] at h
  exact h

private theorem trineArcChart_isImage_coordinatePlane (other side : Bool) :
    (trineArcChart other false).toOpenPartialHomeomorph.IsImage
      (trineArcCoordinatePlane side) (stripLabels globalTrine globalEquators side) := by
  intro z hz
  let w := trineArcChartReadback other false z hz
  have hw := trineArcChart_readback_spec other false z hz
  have hmap : trineArcChart other false z = circleMap other w :=
    trineArcChart_apply_coe other false w
  cases side
  · change trineArcChart other false z ∈ globalTrine ↔ z ∈ trineArcCoordinatePlane false
    rw [trineArcCoordinatePlane_false_iff, hmap, circleMap_trine_iff other w hw.1]
    rfl
  · change trineArcChart other false z ∈ globalEquators ↔ z ∈ trineArcCoordinatePlane true
    rw [trineArcCoordinatePlane_true_iff, hmap, circleMap_equators_iff other w]
    rfl

/-- The same endpoint frame reads the actual embedded brane tangent as its
concrete coordinate plane; the boundary planes are not additional premises. -/
theorem trineEndpointDerivative_mem_tangentAt (other input side : Bool) (v : Space) :
    (trineArcBrane side).TangentAt (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) ↔ v ∈ trineArcCoordinatePlane side := by
  let χ := trineArcChart other false
  let q := trineArcAxis (endAngle false input)
  have hq : q ∈ χ.source := trineEndpoint_axis_mem_chart other input
  have hplane : q ∈ trineArcCoordinatePlane side := by
    cases side <;> simp [q, trineArcAxis]
  have h := trineArcChart_symm_frame_mem_tangentAt side χ (trineArcCoordinatePlane side)
    (trineArcChart_isImage_coordinatePlane other side) hq hplane
    (trineEndpointDerivative other input v)
  have hframe : partialChartFrame χ.symm (χ q) (χ.map_source hq)
      (trineEndpointDerivative other input v) = v := by
    change (partialChartFrame χ.symm (χ q) (χ.map_source hq)).toContinuousLinearMap
      (trineEndpointDerivative other input v) = v
    rw [partialChartFrame_toContinuousLinearMap]
    change mfderiv I₃ IS χ.symm (χ q)
      ((trineEndpointDerivative other input).toContinuousLinearMap v) = v
    rw [trineEndpointDerivative_eq_mfderiv]
    exact χ.mfderiv_symm_apply_mfderiv_apply (by simp) hq v
  rw [hframe] at h
  change v ∈ trineArcCoordinatePlane side ↔
    (trineArcBrane side).TangentAt (trineArcChart other false
      (trineArcAxis (endAngle false input))) (trineEndpointDerivative other input v) at h
  rw [trineEndpoint_chart_value] at h
  exact h.symm

/-- Each of the four points is a critical point of the actual interpolated
Hamiltonian, in the native cotangent space. -/
theorem trineInterpolatedHamiltonian_mvfderiv_endpoint (other input : Bool) (ε θ : ℝ) :
    mvfderiv I₃ (trineInterpolatedHamiltonian ε θ) (globalArcEndPoint other input) = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (trineEndpointDerivative other input).surjective w
  have h := mvfderiv_comp_apply (trineArcAxis (endAngle false input))
    ((contMDiff_trineInterpolatedHamiltonian ε θ).mdifferentiableAt (by simp))
    ((trineArcChart other false).mdifferentiableAt (by simp)
      (trineEndpoint_axis_mem_chart other input)) v
  rw [trineEndpoint_chart_value, ← trineEndpointDerivative_eq_mfderiv] at h
  rw [TauCeti.mvfderiv_eq_fderiv_apply,
    (trineInterpolatedHamiltonian_endpoint_critical other input ε θ).fderiv,
    zero_apply] at h
  exact h.symm

/-- Consequently the four endpoints are actual rest points throughout the
interpolation, independently of the size or sign of its parameters. -/
theorem trineInterpolatedHamiltonian_vectorField_endpoint (other input : Bool) (ε θ : ℝ) :
    trineProductForm.hamiltonianVectorField (trineInterpolatedHamiltonian ε θ)
      (globalArcEndPoint other input) = 0 :=
  ambientForm_nondegenerate.hamiltonianVectorField_eq_zero_iff.mpr
    (trineInterpolatedHamiltonian_mvfderiv_endpoint other input ε θ)

/-- The intrinsic critical Hessian, evaluated on the actual chart frame,
is the already computed quadratic endpoint Hessian. -/
theorem trineInterpolatedHamiltonian_criticalHessian_endpoint
    (other input : Bool) (ε θ : ℝ) (v w : Space) :
    criticalHessian I₃ (trineInterpolatedHamiltonian ε θ) (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) (trineEndpointDerivative other input w) =
        trineEndpointHessian (ε * Real.cos (endAngle false input)) θ v w := by
  have h := criticalHessian_comp_apply (trineEndpoint_chart_value other input)
    ((contMDiff_trineInterpolatedHamiltonian ε θ).contMDiffAt.of_le (by simp))
    (((trineArcChart other false).contMDiffOn.contMDiffAt
      ((trineArcChart other false).open_source.mem_nhds (trineEndpoint_axis_mem_chart other input))).of_le
      (by simp))
    (mem_criticalPoints.mpr (trineInterpolatedHamiltonian_mvfderiv_endpoint other input ε θ)) v w
  rw [criticalHessian_modelSpace,
    (trineInterpolatedHamiltonian_endpoint_hessian other input ε θ).fderiv,
    ← trineEndpointDerivative_eq_mfderiv] at h
  exact h.symm

/-- The native vector field, differentiated in its preferred chart at the
actual rest point. This is the operator in the manifold variational equation. -/
def trineEndpointNativeLinearization (other input : Bool) (ε θ : ℝ) :
    TrineArcFibre →L[ℝ] TrineArcFibre :=
  fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, TrineArcFibre) I₃
    (extChartAt I₃ (globalArcEndPoint other input)).symm
    (trineProductForm.hamiltonianVectorField (trineInterpolatedHamiltonian ε θ)) (range I₃))
    (extChartAt I₃ (globalArcEndPoint other input) (globalArcEndPoint other input))

/-- The full native Hamiltonian linearization is the explicit endpoint model.
The minus sign converts the auxiliary negative-contraction convention to the
positive-contraction convention used by the actual Hamiltonian field. -/
theorem trineEndpointNativeLinearization_conjugacy (other input : Bool) (ε θ : ℝ)
    (v : Space) :
    trineEndpointNativeLinearization other input ε θ (trineEndpointDerivative other input v) =
      trineEndpointDerivative other input
        (TrineHeightInterpolation.linearField (-ε * Real.cos (endAngle false input)) θ v) := by
  apply (ambientForm_nondegenerate.isInvertible_flat (globalArcEndPoint other input)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := (trineEndpointDerivative other input).surjective w
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply,
    trineEndpointDerivative_area]
  have h := ambientForm_nondegenerate.criticalHessian_apply_eq_eval₂_fderiv
    ((contMDiff_trineInterpolatedHamiltonian ε θ).of_le (by simp))
    (trineInterpolatedHamiltonian_mvfderiv_endpoint other input ε θ)
    (trineEndpointDerivative other input v) (trineEndpointDerivative other input z)
  rw [trineInterpolatedHamiltonian_criticalHessian_endpoint] at h
  refine h.symm.trans ?_
  rw [TrineHeightInterpolation.area_linearField,
    trineEndpointHessian_eq_quadraticDerivative]
  simp [TrineHeightInterpolation.quadraticDerivative, qL, pL, aL, cL]
  ring

end JainFirst.Pairwise.TrineAmbient
