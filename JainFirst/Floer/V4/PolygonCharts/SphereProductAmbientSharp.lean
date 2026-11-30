module

public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! The original inverse symplectic form on the product of spheres, acting
on an ambient covector through the true inclusion differential. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (D : Type) [Fintype D]

local notation "Raw" => (D → Vec3)
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Raw)
local notation "Iₛ" => sphereProductModel D
local notation "Form" => sphereProductForm D

/-- Restrict an ambient covector to the true tangent, apply the native
symplectic inverse, and take the actual inclusion derivative. -/
def sphereProductAmbientSharp (w : Raw) : (Raw →L[ℝ] ℝ) →L[ℝ] Raw :=
  let x := sphereProductNormalize D w
  let B := mfderiv Iₛ Iₐ (sphereProductInclusion D) x
  let pull := (ContinuousLinearMap.compL ℝ (TangentSpace Iₛ x) Raw ℝ).flip B
  B.comp (((Form).flat x).inverse.comp pull)

/-- The ambient extension gives the genuine Hamiltonian field after restriction
to the sphere product. The target norm is the actual ambient product norm. -/
theorem sphereProductAmbientSharp_apply_fderiv (w : Raw) (f : Raw → ℝ)
    (hf : DifferentiableAt ℝ f (sphereProductInclusion D (sphereProductNormalize D w))) :
    let x := sphereProductNormalize D w
    sphereProductAmbientSharp D w (fderiv ℝ f (sphereProductInclusion D x)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) x
        ((Form).hamiltonianVectorField (f ∘ sphereProductInclusion D) x) := by
  let x := sphereProductNormalize D w
  have hI : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) x :=
    (sphereProductInclusion_contMDiff D).mdifferentiable (by simp) x
  have hD := mvfderiv_comp (I := Iₐ) (I' := Iₛ) (g := f) (f := sphereProductInclusion D) x
    hf.mdifferentiableAt hI
  rw [mvfderiv_eq_fderiv] at hD
  dsimp only
  rw [SmoothTwoForm.hamiltonianVectorField_def, hD]
  rfl

/-- The true inverse symplectic form is a smooth ambient operator in
operator norm on the radial normalization neighborhood. -/
theorem contDiffOn_sphereProductAmbientSharp :
    ContDiffOn ℝ ∞ (sphereProductAmbientSharp D) (sphereProductAmbientOpen D : Set Raw) := by
  apply contDiffOn_clm_apply.2
  intro k
  let f := k ∘ sphereProductInclusion D
  have hf : ContMDiff Iₛ 𝓘(ℝ) ∞ f :=
    k.contDiff.contMDiff.comp (sphereProductInclusion_contMDiff D)
  have hX := (sphereProductForm_isSymplectic D).isNondegenerate.contMDiff_hamiltonianVectorField
    (n := ∞) (by simp) (by simpa using hf)
  have hincl := (sphereProductInclusion_contMDiff D).contMDiff_mvfderiv_apply (m := ∞) (by simp)
  have hRaw := hincl.comp hX
  have hN := contMDiffOn_sphereProductNormalize D
  refine (hRaw.comp_contMDiffOn hN).contDiffOn.congr ?_
  intro w hw
  let x := sphereProductNormalize D w
  have h := sphereProductAmbientSharp_apply_fderiv D w (k : Raw → ℝ) k.differentiableAt
  dsimp only at h
  rw [k.fderiv] at h
  rw [h]
  exact (mvfderiv_apply_eq_mfderiv_apply (sphereProductInclusion D) x _).symm

end JainFirst.Floer.V4
