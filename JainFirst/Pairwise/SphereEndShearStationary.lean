module

public import JainFirst.Pairwise.SphereEndShearConfinement

/-! The cutoff shear fixes the two tails and the polar points. -/

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "S" => (angleDomain × angleDomain)
local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- The antidiagonal expressed in the nonpolar angle coordinates. -/
def sphereEndAntidiagonalChart (h : heightDomain) (θ : ℝ) : S :=
  (⟨(θ + Real.pi, h), h.property⟩,
    ⟨(θ, -(h : ℝ)), ⟨by linarith [h.property.2], by linarith [h.property.1]⟩⟩)

@[simp] theorem edgeReducedAngle_sphereEndAntidiagonalChart (h : heightDomain) (θ : ℝ) :
    edgeReducedAngle (edgeAngleRead (sphereEndAntidiagonalChart h θ)) = 0 := by
  change (θ + Real.pi - θ) / 2 - Real.pi / 2 = 0
  ring

/-- Both the normalized angular scalar and its native field vanish on the
antidiagonal, including the parts outside the central height band. -/
theorem nativeSphereEndAngularHamiltonian_antidiagonal {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (h : heightDomain) (θ : ℝ) :
    nativeSphereEndAngularHamiltonian a ε (edgeAngleMap (sphereEndAntidiagonalChart h θ)) = 0 ∧
      (σedge).hamiltonianVectorField (nativeSphereEndAngularHamiltonian a ε)
        (edgeAngleMap (sphereEndAntidiagonalChart h θ)) = 0 := by
  let z := sphereEndAntidiagonalChart h θ
  have hx : edgeReducedAngle (edgeAngleRead z) = 0 :=
    edgeReducedAngle_sphereEndAntidiagonalChart h θ
  change nativeSphereEndAngularHamiltonian a ε (edgeAngleMap z) = 0 ∧
    (σedge).hamiltonianVectorField (nativeSphereEndAngularHamiltonian a ε) (edgeAngleMap z) = 0
  constructor
  · have he : nativeSphereEndAngularHamiltonian a ε (edgeAngleMap z) =
        -ε * EdgeShear.potential a (edgeReducedAngle (edgeAngleRead z)) :=
      nativeSphereEndAngularHamiltonian_nativeAnglePoint a ε z.1 z.2
    rw [he, hx, (EdgeShear.normalization a).1, mul_zero]
  · rw [nativeSphereEndAngularHamiltonian_vectorField ha ε]
    have hv : edgeShearVelocity a ε (edgeAngleRead z) = (0 : Plane × Plane) := by
      simp only [edgeShearVelocity, hx, (EdgeShear.normalization a).2, mul_zero,
        zero_div, neg_zero]
      rfl
    rw [hv, map_zero]

/-- The cutoffs cannot move an antidiagonal point: both terms of the
product rule vanish there. -/
theorem nativeSphereEndShearHamiltonian_antidiagonal {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (h : heightDomain) (θ : ℝ) :
    (σedge).hamiltonianVectorField (nativeSphereEndShearHamiltonian a ε)
      (edgeAngleMap (sphereEndAntidiagonalChart h θ)) = 0 := by
  let z := sphereEndAntidiagonalChart h θ
  let p := edgeAngleMap z
  have hσ : (σedge).IsNondegenerate :=
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  have h₀ := nativeSphereEndAngularHamiltonian_antidiagonal ha ε h θ
  have hA : ContMDiffAt I₂ 𝓘(ℝ) ∞ (nativeSphereEndAngularHamiltonian a ε) p :=
    contMDiffAt_nativeSphereEndAngularHamiltonian ha ε z.1.property z.2.property
  have h₁ : ContMDiff I₂ 𝓘(ℝ) ∞
      (fun p : N ↦ sphereEndHeightCutoff (edgeSphereCoordinate 2 p.1)) :=
    sphereEndHeightCutoff.contDiff.contMDiff.comp
      ((contMDiff_edgeSphereCoordinate 2).comp contMDiff_fst)
  have h₂ : ContMDiff I₂ 𝓘(ℝ) ∞
      (fun p : N ↦ sphereEndHeightCutoff (edgeSphereCoordinate 2 p.2)) :=
    sphereEndHeightCutoff.contDiff.contMDiff.comp
      ((contMDiff_edgeSphereCoordinate 2).comp contMDiff_snd)
  apply hσ.hamiltonianVectorField_eq_zero_iff.mpr
  change mvfderiv I₂
    (((fun p : N ↦ sphereEndHeightCutoff (edgeSphereCoordinate 2 p.1)) *
      (fun p : N ↦ sphereEndHeightCutoff (edgeSphereCoordinate 2 p.2))) *
        nativeSphereEndAngularHamiltonian a ε) p = 0
  rw [mvfderiv_mul ((h₁.mul h₂).mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp)), hσ.hamiltonianVectorField_eq_zero_iff.mp h₀.2, h₀.1]
  simp

/-- The cutoff shear is stationary in a whole neighborhood of the poles. -/
theorem nativeSphereEndShearHamiltonian_polar (a ε : ℝ) {p : N}
    (hp : 3 / 4 < |edgeSphereCoordinate 2 p.1|) :
    (σedge).hamiltonianVectorField (nativeSphereEndShearHamiltonian a ε) p = 0 := by
  apply SmoothTwoForm.hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0)
  have hc : Continuous (fun q : N ↦ edgeSphereCoordinate 2 q.1) :=
    (contMDiff_edgeSphereCoordinate 2).continuous.comp continuous_fst
  filter_upwards [(isOpen_lt continuous_const hc.abs).mem_nhds hp] with q hq
  simp [nativeSphereEndShearHamiltonian, sphereEndHeightCutoff_eq_zero hq.le]

end JainFirst.Pairwise.GraphTrace
