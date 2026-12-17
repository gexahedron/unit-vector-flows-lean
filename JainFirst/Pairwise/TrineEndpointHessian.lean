module

public import JainFirst.Pairwise.TrineHeightInterpolation
public import JainFirst.Pairwise.TrineArcTube
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import all JainFirst.Pairwise.TrineArcTube

/-!
# The native Hamiltonian Hessians at the four trine chords

The actual global balanced Hamiltonian and the first-sphere height have
explicit expressions in the native trine chart. Their interpolated
Hessian at either critical angle is the quadratic endpoint model already
used in the finite-dimensional calculation.

This identifies the scalar Hamiltonian Hessian. Identification of the
derivative of the native Hamiltonian flow, weighted spectral gaps and
Fredholm-index transport are separate steps. The native Hamiltonian field
uses the positive contraction convention, whereas the auxiliary endpoint
flow in `TrineHeightInterpolation` uses the negative convention.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The first-sphere height, with the same sign as the native balanced
Hamiltonian on the clean circles. -/
def firstSphereHeightHamiltonian (ε : ℝ) (x : TrineProduct) : ℝ :=
  -ε * sphereCoordinate 0 x.1

/-- The interpolation is between actual globally smooth scalar functions. -/
def trineInterpolatedHamiltonian (ε θ : ℝ) (x : TrineProduct) : ℝ :=
  (1 - θ) * globalHamiltonian ε x + θ * firstSphereHeightHamiltonian ε x

theorem contMDiff_trineInterpolatedHamiltonian (ε θ : ℝ) :
    ContMDiff I₃ 𝓘(ℝ) ∞ (trineInterpolatedHamiltonian ε θ) :=
  (contMDiff_const.mul (contMDiff_globalHamiltonian ε)).add
    (contMDiff_const.mul (contMDiff_const.mul
      ((contMDiff_sphereCoordinate 0).comp contMDiff_fst)))

/-- The first sphere's height in the native six-dimensional coordinates. -/
def trineFirstHeightLinear : Space →L[ℝ] ℝ := pL + aL + cL

private def endpointCoordinateHamiltonian (ε θ : ℝ) (z : Space) : ℝ :=
  -ε * Real.cos (qL z) *
    ((1 - θ) * Real.cos (pL z) + θ * SphereCylinder.radius (trineFirstHeightLinear z))

/-- The Hessian as a continuous bilinear form in the actual six coordinates. -/
def trineEndpointHessian (κ θ : ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  κ • (qL.smulRight qL + (1 - θ) • pL.smulRight pL +
    θ • trineFirstHeightLinear.smulRight trineFirstHeightLinear)

/-- This bilinear form is exactly the derivative of the previously defined
quadratic model, rather than a new choice of endpoint quadratic. -/
theorem trineEndpointHessian_eq_quadraticDerivative (κ θ : ℝ) (z : Space) :
    trineEndpointHessian κ θ z = TrineHeightInterpolation.quadraticDerivative κ θ z := by
  apply ContinuousLinearMap.ext
  intro v
  simp [trineEndpointHessian, TrineHeightInterpolation.quadraticDerivative,
    trineFirstHeightLinear, qL, pL, aL, cL]
  ring

private def endpointCoordinateDifferential (ε θ : ℝ) (z : Space) : Space →L[ℝ] ℝ :=
  (ε * Real.sin (qL z) *
    ((1 - θ) * Real.cos (pL z) + θ * SphereCylinder.radius (trineFirstHeightLinear z))) • qL +
    (ε * Real.cos (qL z) * (1 - θ) * Real.sin (pL z)) • pL +
    (ε * Real.cos (qL z) * θ * trineFirstHeightLinear z / SphereCylinder.radius (trineFirstHeightLinear z)) •
      trineFirstHeightLinear

private theorem hasFDerivAt_endpointCoordinateHamiltonian (ε θ : ℝ) (z : Space)
    (hz : 0 < 1 - (trineFirstHeightLinear z) ^ 2) :
    HasFDerivAt (endpointCoordinateHamiltonian ε θ)
      (endpointCoordinateDifferential ε θ z) z := by
  have hrad := ((hasFDerivAt_const (1 : ℝ) z).sub
    (trineFirstHeightLinear.hasFDerivAt.pow 2)).sqrt (ne_of_gt hz)
  have hB := ((pL.hasFDerivAt.cos).const_mul (1 - θ)).add (hrad.const_mul θ)
  have hd := ((qL.hasFDerivAt.cos).const_mul (-ε)).mul hB
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [endpointCoordinateDifferential, SphereCylinder.radius]
    field_simp [Real.sqrt_ne_zero'.mpr hz]
    ring

private theorem hasFDerivAt_endpointCoordinateDifferential (ε θ q : ℝ)
    (hq : Real.sin q = 0) :
    HasFDerivAt (endpointCoordinateDifferential ε θ)
      (trineEndpointHessian (ε * Real.cos q) θ) (trineArcAxis q) := by
  have hqL : qL (trineArcAxis q) = q := rfl
  have hpL : pL (trineArcAxis q) = 0 := rfl
  have hnL : trineFirstHeightLinear (trineArcAxis q) = 0 := by
    simp [trineFirstHeightLinear, trineArcAxis, pL, aL, cL]
  have hrad := ((hasFDerivAt_const (1 : ℝ) (trineArcAxis q)).sub
    (trineFirstHeightLinear.hasFDerivAt.pow 2)).sqrt (by
      change (1 : ℝ) - (trineFirstHeightLinear (trineArcAxis q)) ^ 2 ≠ 0
      rw [hnL]; norm_num)
  have hB := ((pL.hasFDerivAt.cos).const_mul (1 - θ)).add (hrad.const_mul θ)
  have hA := ((qL.hasFDerivAt.sin).const_mul ε).mul hB
  have hP := ((((qL.hasFDerivAt (x := trineArcAxis q)).cos).const_mul ε).mul_const (1 - θ)).mul
    pL.hasFDerivAt.sin
  have hrne : Real.sqrt (1 - (trineFirstHeightLinear (trineArcAxis q)) ^ 2) ≠ 0 := by
    rw [hnL]; norm_num
  have hinv := (hasDerivAt_inv hrne).comp_hasFDerivAt (trineArcAxis q) hrad
  have hN := ((((qL.hasFDerivAt.cos).const_mul ε).mul_const θ).mul
    trineFirstHeightLinear.hasFDerivAt).mul hinv
  have hd := ((hA.smul_const qL).add (hP.smul_const pL)).add
    (hN.smul_const trineFirstHeightLinear)
  convert hd using 1
  · funext z
    simp only [endpointCoordinateDifferential, SphereCylinder.radius, div_eq_mul_inv,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [trineEndpointHessian, hqL, hpL, hnL, hq]
    ring

private theorem hasFDerivAt_fderiv_endpointCoordinateHamiltonian (ε θ q : ℝ)
    (hq : Real.sin q = 0) :
    HasFDerivAt (fderiv ℝ (endpointCoordinateHamiltonian ε θ))
      (trineEndpointHessian (ε * Real.cos q) θ) (trineArcAxis q) := by
  have hnL : trineFirstHeightLinear (trineArcAxis q) = 0 := by
    simp [trineFirstHeightLinear, trineArcAxis, pL, aL, cL]
  have hev : ∀ᶠ z : Space in 𝓝 (trineArcAxis q), 0 < 1 - (trineFirstHeightLinear z) ^ 2 :=
    (isOpen_lt continuous_const
      (continuous_const.sub (trineFirstHeightLinear.continuous.pow 2))).mem_nhds
      (by change 0 < 1 - (trineFirstHeightLinear (trineArcAxis q)) ^ 2
          rw [hnL]; norm_num)
  apply (hasFDerivAt_endpointCoordinateDifferential ε θ q hq).congr_of_eventuallyEq
  filter_upwards [hev] with z hz
  exact (hasFDerivAt_endpointCoordinateHamiltonian ε θ z hz).fderiv

private theorem trineInterpolatedHamiltonian_chart (other negative : Bool) (ε θ : ℝ)
    (z : Space) (hz : z ∈ (trineArcChart other negative).source) :
    trineInterpolatedHamiltonian ε θ (trineArcChart other negative z) =
      endpointCoordinateHamiltonian ε θ z := by
  let w := trineArcChartReadback other negative z hz
  have hw := trineArcChart_readback_spec other negative z hz
  have hmap : trineArcChart other negative z = circleMap other w :=
    trineArcChart_apply_coe other negative w
  have hglobal : globalHamiltonian ε (circleMap other w) =
      globalHamiltonian ε (ambientMap w) := by
    cases other
    · rfl
    · exact globalHamiltonian_swapLast ε (ambientMap w)
  have hfirst : (circleMap other w).1 = (ambientMap w).1 := by
    cases other <;> rfl
  have hbalanced : globalHamiltonian ε (ambientMap w) =
      -ε * Real.cos (qL z) * Real.cos (pL z) := by
    rw [globalHamiltonian, heightBump_eq_one hw.2.2.le, one_mul,
      ambientHamiltonian_ambientMap]
    rfl
  have hheight : firstSphereHeightHamiltonian ε (circleMap other w) =
      -ε * (SphereCylinder.radius (trineFirstHeightLinear z) * Real.cos (qL z)) := by
    unfold firstSphereHeightHamiltonian
    rw [hfirst]
    change -ε * (SphereCylinder.radius (coordinates w).1.2 *
      Real.cos (coordinates w).1.1) = _
    rw [coordinates_apply]
    rfl
  rw [hmap, trineInterpolatedHamiltonian, hglobal, hbalanced, hheight]
  unfold endpointCoordinateHamiltonian
  ring

private theorem trineEndpoint_mem_chart (other input : Bool) :
    trineArcAxis (endAngle false input) ∈ (trineArcChart other false).source := by
  apply trineArcAxis_mem_chart
  cases input <;> simp [trineArcAngleInterval, endAngle, arcEnd, Real.pi_nonneg]

/-- The chart is centred at the actual constant chord endpoint, on either
clean component. -/
theorem trineEndpoint_chart_value (other input : Bool) :
    trineArcChart other false (trineArcAxis (endAngle false input)) =
      globalArcEndPoint other input :=
  trineArcChart_apply_coe other false (axisPoint (endAngle false input))

/-- The derivative of the native scalar Hamiltonian in the actual chart
vanishes at each of the four prescribed chord endpoints, throughout the
interpolation. -/
theorem trineInterpolatedHamiltonian_endpoint_critical (other input : Bool) (ε θ : ℝ) :
    HasFDerivAt (trineInterpolatedHamiltonian ε θ ∘ trineArcChart other false)
      (0 : Space →L[ℝ] ℝ) (trineArcAxis (endAngle false input)) := by
  have hd := hasFDerivAt_endpointCoordinateHamiltonian ε θ
    (trineArcAxis (endAngle false input)) (by
      simp [trineFirstHeightLinear, trineArcAxis, pL, aL, cL])
  have hzero : endpointCoordinateDifferential ε θ (trineArcAxis (endAngle false input)) = 0 := by
    simp [endpointCoordinateDifferential, trineFirstHeightLinear, trineArcAxis,
      qL, pL, aL, cL, endAngle_sin]
  rw [hzero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(trineArcChart other false).open_source.mem_nhds
    (trineEndpoint_mem_chart other input)] with z hz
  exact trineInterpolatedHamiltonian_chart other false ε θ z hz

/-- The actual native Hamiltonian Hessian is precisely the previous
quadratic model at all four chords. No Hessian-identification equality is
assumed. This statement does not identify a native flow derivative. -/
theorem trineInterpolatedHamiltonian_endpoint_hessian (other input : Bool) (ε θ : ℝ) :
    HasFDerivAt
      (fderiv ℝ (trineInterpolatedHamiltonian ε θ ∘ trineArcChart other false))
      (trineEndpointHessian (ε * Real.cos (endAngle false input)) θ)
      (trineArcAxis (endAngle false input)) := by
  have he : (trineInterpolatedHamiltonian ε θ ∘ trineArcChart other false) =ᶠ[
      𝓝 (trineArcAxis (endAngle false input))] endpointCoordinateHamiltonian ε θ := by
    filter_upwards [(trineArcChart other false).open_source.mem_nhds
      (trineEndpoint_mem_chart other input)] with z hz
    exact trineInterpolatedHamiltonian_chart other false ε θ z hz
  exact (hasFDerivAt_fderiv_endpointCoordinateHamiltonian ε θ
    (endAngle false input) (endAngle_sin false input)).congr_of_eventuallyEq he.fderiv

end JainFirst.Pairwise.TrineAmbient
