module

public import JainFirst.RiemannSphereRoundTangent
public import JainFirst.Pairwise.TrineAmbientAntipodal

/-! The sphere antipode preserves the round metric and reverses the area form.
The statements use the actual manifold differentials. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold

namespace JainFirst.Floer

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Antipodal negation as a smooth involutive diffeomorphism. -/
def sphereAntipode : UnitSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun := contMDiff_neg_sphere
  contMDiff_invFun := contMDiff_neg_sphere

@[simp] theorem sphereAntipode_apply (p : UnitSphere) : sphereAntipode p = -p := rfl

/-- The outward area form changes sign under the antipode. -/
theorem sphereAntipode_antiForm (p : UnitSphere) (v w : TangentSpace (𝓡 2) p) :
    sphereAreaForm.eval₂ (sphereAntipode p) (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p v)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p w) = -sphereAreaForm.eval₂ p v w := by
  have hp : SmoothForm.mpullback sphereAntipode sphereAntipode.contMDiff sphereAreaForm =
      -sphereAreaForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.neg_toRoughForm]
    rw [sphereAreaForm_eq_sphereVolumeForm,
      show (sphereAntipode : UnitSphere → UnitSphere) = (fun y ↦ -y) from rfl]
    funext x
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.mpullback_neg_sphereVolumeForm x
    norm_num at h
    exact h
  have h := congrArg (fun f : SmoothTwoForm (𝓡 2) UnitSphere ↦ f.eval₂ p v w) hp
  simpa only [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_neg] using h

/-- In ambient Euclidean coordinates, the differential is negation. -/
theorem sphereAntipode_mvfderiv_coe (p : UnitSphere) (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (sphereAntipode p)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p v) =
      -mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) p v := by
  rw [← mvfderiv_comp_apply p ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
    (sphereAntipode.mdifferentiable (by simp) p)]
  have he : ((↑) : UnitSphere → Vec3) ∘ sphereAntipode =
      -(fun x : UnitSphere ↦ (x : Vec3)) := rfl
  rw [he, mvfderiv_neg]
  rfl

/-- The differential is an isometry of the round tangent metrics. -/
theorem sphereAntipode_metric (p : UnitSphere) (v w : TangentSpace (𝓡 2) p) :
    ⟪mfderiv (𝓡 2) (𝓡 2) sphereAntipode p v,
      mfderiv (𝓡 2) (𝓡 2) sphereAntipode p w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [inner_tangentSpace_sphere, inner_tangentSpace_sphere,
    sphereAntipode_mvfderiv_coe, sphereAntipode_mvfderiv_coe, inner_neg_neg]

end JainFirst.Floer
