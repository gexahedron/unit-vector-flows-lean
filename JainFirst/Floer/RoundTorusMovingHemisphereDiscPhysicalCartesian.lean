module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscCartesianFormula
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscCartesianFormula

/-! The exact full native round CR residual in the actual inverse vertical
frame of a displaced moving hemisphere, with the original sphere target. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 140000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "L" => roundDiscEquatorModelLinear
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "T" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "A" => roundTorusMovingHemisphereDiscAffineDerivative
local notation "P" => roundTorusMovingHemisphereDiscSpherePoint
local notation "coord" => roundTorusMovingHemisphereDiscCoordinate
local notation "c(" a "," z "," s ")" =>
  (a : ℂ) * I / (1 - roundTorusMovingHemisphereDiscCoeff z * s) ^ 2

/-- Literal readout of the inverse vertical frame, including the actual
complex fibre derivative at displacement `s`. -/
theorem roundTorusMovingHemisphereDiscFrameAt_symm_apply (a : Circle) (z : ℂ) (s : F)
    (hs : ‖L s‖ < 1) (v : F) :
    (B a z s hs).symm v = A (coord a z (L s)) (c(a,z,(L s)) * L v) := by
  unfold roundTorusMovingHemisphereDiscFrameAt roundTorusMovingHemisphereDiscMulReal
  rfl

/-- Exact full physical off-shell residual of a smooth original coordinate
field on the interior of the closed source. -/
theorem roundTorusMovingHemisphereDiscPhysicalFibre_cartesian (a : Circle) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) {z : ℂ} (hz : z ∈ openDisc) (hs : ‖L (ξ z)‖ < 1) :
    let D : TangentSpace Iℝ z →L[ℝ] TangentSpace (𝓡 2) (T a z (ξ z)) :=
      mfderivWithin Iℝ (𝓡 2) (fun w : ℂ ↦ T a w (ξ w)) closedDisc z
    let ℓ := tangentSpaceCastModel Iℝ z
    B a z (ξ z) hs (D (ℓ.symm I) - J (T a z (ξ z)) (D (ℓ.symm 1))) =
      (L).symm (L (fderivWithin ℝ ξ closedDisc z I) -
        I * L (fderivWithin ℝ ξ closedDisc z 1) +
        (L (ξ z)) ^ 2 * roundTorusMovingHemisphereDiscCartesianCoeff z) := by
  have hN : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hξ' := ((hξ z (ball_subset_closedBall hz)).contDiffAt hN).differentiableAt (by simp)
  let η : ℂ → ℂ := (L) ∘ ξ
  let A₀ := (L).toContinuousLinearMap.comp (fderiv ℝ ξ z)
  have hη : HasFDerivAt η A₀ z := (L).toContinuousLinearMap.hasFDerivAt.comp z hξ'.hasFDerivAt
  let g : ℂ → ℂ := fun w ↦ coord a w (η w)
  let w := g z
  let D := fderiv ℝ g z
  have hD : HasFDerivAt g D z :=
    (hasFDerivAt_roundTorusMovingHemisphereDiscCoordinate_comp a hη hs).differentiableAt.hasFDerivAt
  have hA := hasMFDerivAt_roundTorusMovingHemisphereDiscSpherePoint w
  have hSphere : HasMFDerivAt Iℝ (𝓡 2) (fun w : ℂ ↦ T a w (ξ w)) z
      ((A w).toContinuousLinearMap.comp D) := hA.comp z hD.hasMFDerivAt
  have hj := (isPseudoholomorphicAt_roundTorusMovingHemisphereDiscSpherePoint w).mfderiv_apply_commute
    ((tangentSpaceCastModel Iℝ w).symm (D 1))
  rw [hA.mfderiv, SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul] at hj
  dsimp only
  rw [mfderivWithin_of_mem_nhds hN, fderivWithin_of_mem_nhds hN, hSphere.mfderiv]
  apply (B a z (ξ z) hs).symm.injective
  rw [(B a z (ξ z) hs).symm_apply_apply, roundTorusMovingHemisphereDiscFrameAt_symm_apply,
    (L).apply_symm_apply]
  change A w (D I) - J (P w) (A w (D 1)) = A w
    (c(a,z,(L (ξ z))) * (A₀ I - I * A₀ 1 + (η z) ^ 2 *
      roundTorusMovingHemisphereDiscCartesianCoeff z))
  let Ac : ℂ →L[ℝ] F := (A w).toContinuousLinearMap
  let j : F := tangentSpaceCastModel (𝓡 2) (P w) (J (P w) (A w (D 1)))
  have hj' : Ac (I * D 1) = j := hj
  change Ac (D I) - j = Ac
    (c(a,z,(L (ξ z))) * (A₀ I - I * A₀ 1 + (η z) ^ 2 *
      roundTorusMovingHemisphereDiscCartesianCoeff z))
  rw [← hj', ← map_sub]
  exact congrArg Ac (roundTorusMovingHemisphereDiscCoordinate_cartesian a hη hs)

end JainFirst.NativeInterface.V2
