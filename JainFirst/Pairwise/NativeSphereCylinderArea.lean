module

public import JainFirst.Pairwise.SphereCylinderArea
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

@[expose] public section

/-!
# Sphere-cylinder coordinates attached to the native round two-form

The map takes values in the actual native sphere manifold. Its smoothness and
its native manifold derivative are proved, and Tau Ceti's actual `sphereAreaForm`
pulls back to `dθ ∧ dh`. No abstract coordinate-compatibility certificate occurs.
-/

namespace JainFirst.Pairwise.SphereCylinder

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The actual open angular-height domain. -/
def angleDomain : Opens Plane :=
  ⟨{z | z.2 ∈ Ioo (-1 : ℝ) 1}, isOpen_Ioo.preimage continuous_snd⟩

/-- The sphere-valued cylinder parametrization, on its actual open domain. -/
def nativeAnglePoint (z : angleDomain) : UnitSphere :=
  ⟨angleVector z, by
    simpa only [Metric.mem_sphere, dist_zero_right] using (angleVector_norm z.property)⟩

@[simp] theorem nativeAnglePoint_coe (z : angleDomain) :
    (nativeAnglePoint z : Vec3) = angleVector z := rfl

/-- Smoothness in the native sphere manifold structure. -/
theorem contMDiff_nativeAnglePoint :
    ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ nativeAnglePoint := by
  apply ContMDiff.codRestrict_sphere
  intro z
  apply contMDiffAt_subtype_iff.mpr
  exact (contDiffAt_angleVector z.property).contMDiffAt

/-- The native round two-form evaluates as the explicit determinant. -/
theorem native_sphere_area_eval (p : UnitSphere) (v w : TangentSpace (𝓡 2) p) :
    SmoothBundleForm.eval₂ sphereAreaForm p v w =
      triple (p : Vec3)
        (mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) p v)
        (mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) p w) := by
  rw [eval₂_sphereAreaForm]
  simp [triple, crossProduct, Matrix.vecHead, Matrix.vecTail]
  ring

/-- The derivative of the native sphere map, read in Euclidean space, is the
already computed actual derivative of the displayed angular-height formula. -/
theorem nativeAnglePoint_ambient_derivative (z : angleDomain)
    (v : TangentSpace 𝓘(ℝ, Plane) z) :
    mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (nativeAnglePoint z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z v) =
      angleDerivative z v := by
  rw [← mvfderiv_comp_apply z
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))]
  change mvfderiv 𝓘(ℝ, Plane) (angleVector ∘ (Subtype.val : angleDomain → Plane)) z v = _
  rw [mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) angleVector (z : Plane) (show Plane from v) = _
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : Plane →L[ℝ] Vec3 ↦ L v)
    (hasFDerivAt_angleVector z.property).fderiv

/-- The pullback of the actual native sphere two-form is `dθ ∧ dh`. -/
theorem nativeAnglePoint_area (z : angleDomain)
    (v w : TangentSpace 𝓘(ℝ, Plane) z) :
    SmoothBundleForm.eval₂ sphereAreaForm (nativeAnglePoint z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z v)
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z w) =
      v.1 * w.2 - v.2 * w.1 := by
  rw [native_sphere_area_eval, nativeAnglePoint_ambient_derivative,
    nativeAnglePoint_ambient_derivative]
  exact angleDerivative_area z.property v w

end
end JainFirst.Pairwise.SphereCylinder
