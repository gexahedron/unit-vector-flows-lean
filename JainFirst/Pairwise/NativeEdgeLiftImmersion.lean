module

public import JainFirst.Pairwise.NativeEdgeCircleLiftArea
public import TauCeti.Geometry.Manifold.Immersion.Differential
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

@[expose] public section

noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.SphereCylinder

/-- The area identity proves that the actual sphere cylinder differential is
injective, without a separate inverse-chart construction. -/
theorem nativeAnglePoint_mfderiv_injective (z : angleDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have h₁ := nativeAnglePoint_area z u (0, 1)
  have h₂ := nativeAnglePoint_area z u (1, 0)
  rw [hu] at h₁ h₂
  have hzero (w : TangentSpace (𝓡 2) (nativeAnglePoint z)) :
      sphereAreaForm.eval₂ (nativeAnglePoint z) 0 w = 0 := by
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  rw [hzero] at h₁ h₂
  have hu₁ : u.1 = 0 := by simpa using h₁.symm
  have hu₂ : u.2 = 0 := by simpa using h₂
  exact Prod.ext hu₁ hu₂

theorem nativeAnglePoint_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, Plane) (𝓡 2) ∞ nativeAnglePoint :=
  contMDiff_nativeAnglePoint.isImmersion_of_injective_mfderiv (by simp)
    nativeAnglePoint_mfderiv_injective

end JainFirst.Pairwise.SphereCylinder

namespace JainFirst.Pairwise.EdgeCircleLift

open SphereCylinder

/-- The actual nonpolar circle-lift map is a native smooth immersion. -/
theorem nativeAngularLift_mfderiv_injective (z : angularDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2))
      nativeAngularLift z) := by
  intro u w huv
  rw [nativeAngularLift_derivative, nativeAngularLift_derivative] at huv
  have hl := nativeAnglePoint_mfderiv_injective (nativeLeftCoordinates z)
    (congrArg Prod.fst huv)
  have hr := nativeAnglePoint_mfderiv_injective (nativeRightCoordinates z)
    (congrArg Prod.snd huv)
  have hb := congrArg (fun x : Plane => x.1) hr
  have hh := congrArg (fun x : Plane => x.2) hl
  have ha := congrArg (fun x : Plane => x.1) hl
  change (show AngularSpace from u).2 = (show AngularSpace from w).2 at hb
  change (show AngularSpace from u).1.2 = (show AngularSpace from w).1.2 at hh
  change (show AngularSpace from u).1.1 + (show AngularSpace from u).2 =
    (show AngularSpace from w).1.1 + (show AngularSpace from w).2 at ha
  have ha' : (show AngularSpace from u).1.1 = (show AngularSpace from w).1.1 := by linarith
  exact Prod.ext (Prod.ext ha' hh) hb

theorem nativeAngularLift_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) ∞ nativeAngularLift :=
  contMDiff_nativeAngularLift.isImmersion_of_injective_mfderiv (by simp)
    nativeAngularLift_mfderiv_injective

/-- Pullback identity written directly with the native derivative of the native
lift, so callers no longer need to reconstruct its component derivatives. -/
theorem nativeAngularLift_mfderiv_area (z : angularDomain)
    (u w : TangentSpace 𝓘(ℝ, AngularSpace) z) :
    (show ℝ from (SmoothTwoForm.prod sphereAreaForm sphereAreaForm).eval₂
      (nativeAngularLift z)
      (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift z u)
      (mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift z w)) =
      u.1.1 * w.1.2 - u.1.2 * w.1.1 := by
  rw [nativeAngularLift_derivative, nativeAngularLift_derivative]
  have h := nativeAngularLift_area z (show AngularSpace from u) (show AngularSpace from w)
  simp only [Manifold.tangentSpaceProdEquiv_symm_apply] at h
  convert h using 1
  rfl

/-- The native smooth map is the same explicit circle-bundle lift used by the
existing topological handle and coefficient constructions. -/
theorem nativeAngularLift_eq_circleLift (z : angularDomain) :
    nativeAngularLift z =
      (lift ((⟨(z : AngularSpace).1.2, z.property⟩ : Height),
        Circle.exp (z : AngularSpace).1.1) (Circle.exp (z : AngularSpace).2)).val := by
  have h := angularLift_eq_lift (z : AngularSpace).1.1 (z : AngularSpace).2
    (⟨(z : AngularSpace).1.2, z.property⟩ : Height)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · apply Subtype.ext
    exact congrArg Prod.snd h

end JainFirst.Pairwise.EdgeCircleLift
