module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate
public import JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates

/-! The mapped fibre is a genuine chart on the round sphere, with the
actual inverse vertical differential in its original real model. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3150000
set_option synthInstance.maxHeartbeats 120000

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "S" => TiltedTorus.sphereCoordinates
local notation "Jₛ" => TiltedTorus.sphereStructure
local notation "L" => roundDiscEquatorModelLinear

/-- The selected inner affine hemisphere chart, without a moving pole
or a flattening of the physical target. -/
def roundTorusMovingHemisphereDiscAffineCoordinate :
    PartialDiffeomorph (𝓡 2) Iℝ UnitSphere ℂ ∞ := by
  have he : OnePoint.affineChart ∈ IsManifold.maximalAtlas Iℝ ∞ (OnePoint ℂ) := by
    rw [← OnePoint.chartAt_coe (0 : ℂ)]
    exact IsManifold.chart_mem_maximalAtlas (I := Iℝ) (n := ∞) _
  let C : PartialDiffeomorph Iℝ Iℝ (OnePoint ℂ) ℂ ∞ := {
    toPartialEquiv := OnePoint.affineChart.toPartialEquiv
    open_source := OnePoint.affineChart.open_source
    open_target := OnePoint.affineChart.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  exact (S).symm.toPartialDiffeomorph.trans C

def roundTorusMovingHemisphereDiscSpherePoint (w : ℂ) : UnitSphere :=
  S (w : OnePoint ℂ)

theorem roundTorusMovingHemisphereDiscAffineCoordinate_symm :
    ⇑roundTorusMovingHemisphereDiscAffineCoordinate.symm = roundTorusMovingHemisphereDiscSpherePoint := by
  funext w
  simp only [roundTorusMovingHemisphereDiscAffineCoordinate, PartialDiffeomorph.symm_toPartialEquiv,
    PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  change S (OnePoint.affineChart.symm w) = S (w : OnePoint ℂ)
  rw [OnePoint.affineChart_symm_apply]

theorem roundTorusMovingHemisphereDiscAffineCoordinate_target (w : ℂ) :
    w ∈ roundTorusMovingHemisphereDiscAffineCoordinate.target := by
  change w ∈ OnePoint.affineChart.target ∧ OnePoint.affineChart.symm w ∈ univ
  simp

theorem contMDiff_roundTorusMovingHemisphereDiscSpherePoint :
    ContMDiff Iℝ (𝓡 2) ∞ roundTorusMovingHemisphereDiscSpherePoint := by
  rw [← roundTorusMovingHemisphereDiscAffineCoordinate_symm]
  exact fun z ↦ (roundTorusMovingHemisphereDiscAffineCoordinate.symm.contMDiffOn z
    (roundTorusMovingHemisphereDiscAffineCoordinate_target z)).contMDiffAt
    (roundTorusMovingHemisphereDiscAffineCoordinate.open_target.mem_nhds
      (roundTorusMovingHemisphereDiscAffineCoordinate_target z))

theorem injective_roundTorusMovingHemisphereDiscSpherePoint :
    Injective roundTorusMovingHemisphereDiscSpherePoint :=
  (S).injective.comp OnePoint.coe_injective

theorem isPseudoholomorphicAt_roundTorusMovingHemisphereDiscSpherePoint (w : ℂ) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) Jₛ
      roundTorusMovingHemisphereDiscSpherePoint w := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  have hc : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
      ((↑) : ℂ → OnePoint ℂ) w :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      ((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) _)
  have hJ : SmoothAlmostComplexStructure.pullback (S) Jₛ = J := by
    rw [TiltedTorus.sphereStructure, ← SmoothAlmostComplexStructure.pullback_trans,
      Diffeomorph.self_trans_symm, SmoothAlmostComplexStructure.pullback_refl]
  have hs : IsPseudoholomorphicAt J Jₛ (S) (w : OnePoint ℂ) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨(S).mdifferentiable (by simp) _, fun v ↦ by
      rw [← hJ]
      exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _⟩
  exact hs.comp hc

def roundTorusMovingHemisphereDiscAffineDerivative (w : ℂ) :
    TangentSpace Iℝ w ≃L[ℝ] TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscSpherePoint w) := by
  rw [← roundTorusMovingHemisphereDiscAffineCoordinate_symm]
  exact (PartialDiffeomorph.isLocalDiffeomorphAt Iℝ (𝓡 2) ∞
    roundTorusMovingHemisphereDiscAffineCoordinate.symm
    (roundTorusMovingHemisphereDiscAffineCoordinate_target w)).mfderivToContinuousLinearEquiv (by simp)

theorem hasMFDerivAt_roundTorusMovingHemisphereDiscSpherePoint (w : ℂ) :
    HasMFDerivAt Iℝ (𝓡 2) roundTorusMovingHemisphereDiscSpherePoint w
      (roundTorusMovingHemisphereDiscAffineDerivative w).toContinuousLinearMap := by
  unfold roundTorusMovingHemisphereDiscAffineDerivative
  rw [← roundTorusMovingHemisphereDiscAffineCoordinate_symm]
  exact (roundTorusMovingHemisphereDiscAffineCoordinate.symm.mdifferentiableAt (by simp)
    (roundTorusMovingHemisphereDiscAffineCoordinate_target w)).hasMFDerivAt

local notation "c(" a "," z "," s ")" =>
  (a : ℂ) * I / (1 - roundTorusMovingHemisphereDiscCoeff z * s) ^ 2

private def roundTorusMovingHemisphereDiscMulReal (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ ℂ)
    (c⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    (fun z ↦ by change c⁻¹ * (c * z) = z; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
    (fun z ↦ by change c * (c⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul])

private theorem hasFDerivAt_roundTorusMovingHemisphereDiscCoordinate (a : Circle) (z s : ℂ)
    (hs : ‖s‖ < 1) :
    HasFDerivAt (roundTorusMovingHemisphereDiscCoordinate a z)
      (c(a,z,s) • ContinuousLinearMap.id ℝ ℂ) s := by
  have h := (roundTorusMovingHemisphereDiscCoordinate_hasDerivAt a z s hs).hasFDerivAt.restrictScalars ℝ
  convert h using 1
  ext u
  change c(a,z,s) * u = u * c(a,z,s)
  exact mul_comm _ _

/-- The finite physical fibre of the actual moving disc and nearby states. -/
def roundTorusMovingHemisphereDiscPhysicalFibre (a : Circle) (z : ℂ) (s : F) : UnitSphere :=
  roundTorusMovingHemisphereDiscSpherePoint (roundTorusMovingHemisphereDiscCoordinate a z (L s))

/-- The real inverse vertical frame of the actual moved physical fibre. -/
def roundTorusMovingHemisphereDiscFrameAt (a : Circle) (z : ℂ) (s : F) (hs : ‖L s‖ < 1) :
    TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscPhysicalFibre a z s) ≃L[ℝ] F :=
  let hc : c(a,z,(L s)) ≠ 0 := div_ne_zero (mul_ne_zero (Circle.coe_ne_zero a) I_ne_zero)
    (pow_ne_zero _ (roundTorusMovingHemisphereDiscCoordinate_denominator_ne z (L s) hs))
  (((L).trans (roundTorusMovingHemisphereDiscMulReal c(a,z,(L s)) hc)).trans
    (roundTorusMovingHemisphereDiscAffineDerivative (roundTorusMovingHemisphereDiscCoordinate a z (L s)))).symm

theorem roundTorusMovingHemisphereDiscFrameAt_derivative (a : Circle) (z : ℂ) (s : F)
    (hs : ‖L s‖ < 1) :
    HasMFDerivAt 𝓘(ℝ, F) (𝓡 2) (roundTorusMovingHemisphereDiscPhysicalFibre a z) s
      (roundTorusMovingHemisphereDiscFrameAt a z s hs).symm.toContinuousLinearMap := by
  have hA := (hasFDerivAt_roundTorusMovingHemisphereDiscCoordinate a z (L s) hs).hasMFDerivAt
  have hB := hasMFDerivAt_roundTorusMovingHemisphereDiscSpherePoint
    (roundTorusMovingHemisphereDiscCoordinate a z (L s))
  have hC := ((L).toContinuousLinearMap.hasFDerivAt (x := s)).hasMFDerivAt
  exact hB.comp s (hA.comp s hC)

end JainFirst.NativeInterface.V2
