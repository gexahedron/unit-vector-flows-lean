module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.TiltedTorusRotations
import all JainFirst.DeterminantSquareSection

/-!
# Actual complex tangent maps for independent round rotations

The known projective action of each round rotation gives a holomorphic product
diffeomorphism. Its actual complex tangent map reads the inverse round rotation
in the fixed Riemann-sphere coordinates. This supplies a direct bundle map for
the lower boundary, without determinant tensor-product constructions.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : Type} [Fintype D]
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The literal holomorphic product of the existing projective rotations. -/
def complexSphereProductRotation (g : D → SO₃) :
    (D → OnePoint ℂ) ≃ₘ⟮𝓘(ℂ, D → ℂ), 𝓘(ℂ, D → ℂ)⟯ (D → OnePoint ℂ) where
  toFun p i := projectiveRotation (g i) • p i
  invFun p i := (projectiveRotation (g i))⁻¹ • p i
  left_inv p := funext fun i ↦ inv_smul_smul _ _
  right_inv p := funext fun i ↦ smul_inv_smul _ _
  contMDiff_toFun := by
    rw [← pi_self_model ℂ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) (projectiveRotation (g i))).comp
        contMDiff_apply
  contMDiff_invFun := by
    rw [← pi_self_model ℂ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) ((projectiveRotation (g i))⁻¹)).comp
        contMDiff_apply

/-- The complex and round inverse-rotation maps are exactly the same map in
fixed sphere coordinates. -/
theorem complexSphereProductRotation_symm_coordinates (g : D → SO₃)
    (p : D → UnitSphere) :
    (complexSphereProductRotation g).symm (potentialSphereCoordinates D p) =
      potentialSphereCoordinates D ((productRotation g).symm p) := by
  funext i
  change (riemannRotation (g i)).symm (sphereCoordinates.symm (p i)) =
    sphereCoordinates.symm (sphereCoordinates
      ((riemannRotation (g i)).symm (sphereCoordinates.symm (p i))))
  exact (sphereCoordinates.symm_apply_apply _).symm

/-- The exact inverse rotation followed by fixed complex sphere coordinates. -/
def sphereProductInverseRotationCoordinates (g : D → SO₃) :
    C((D → UnitSphere), (D → OnePoint ℂ)) :=
  ⟨fun p ↦ (complexSphereProductRotation g).symm (potentialSphereCoordinates D p),
    (complexSphereProductRotation g).symm.continuous.comp
      (potentialSphereCoordinates D).continuous⟩

/-- The actual complex derivative, read in the two preferred tangent models. -/
def sphereProductInverseRotationTangent (g : D → SO₃) (p : D → UnitSphere) :
    (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  (tangentSpaceCastModel 𝓘(ℂ, D → ℂ) (potentialSphereCoordinates D p)).symm.trans
    (((complexSphereProductRotation g).symm.mfderivToContinuousLinearEquiv
      (by simp) (potentialSphereCoordinates D p)).trans
      (tangentSpaceCastModel 𝓘(ℂ, D → ℂ)
        ((complexSphereProductRotation g).symm (potentialSphereCoordinates D p))))

theorem sphereProductInverseRotationTangent_apply (g : D → SO₃)
    (p : D → UnitSphere) (x : D → ℂ) :
    sphereProductInverseRotationTangent g p x =
      (mfderiv 𝓘(ℂ, D → ℂ) 𝓘(ℂ, D → ℂ) (complexSphereProductRotation g).symm
        (potentialSphereCoordinates D p) x : D → ℂ) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

/-- The derivative is continuous as a map from the actual common native
complex tangent core into the actual Riemann-sphere product tangent bundle. -/
theorem continuous_sphereProductInverseRotationTangent (g : D → SO₃) :
    Continuous (fun z : (sphereProductComplexTangentCore D).TotalSpace ↦
      (⟨sphereProductInverseRotationCoordinates g z.proj,
        sphereProductInverseRotationTangent g z.proj z.2⟩ :
          (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace)) := by
  let C := sphereProductComplexTangentCore D
  let pbase : C(C.TotalSpace, D → UnitSphere) := ⟨TotalSpace.proj, C.continuous_proj⟩
  have hsource : Continuous (fun z : C.TotalSpace ↦
      (⟨potentialSphereCoordinates D z.proj, z.2⟩ :
        (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace)) :=
    (continuous_lift_pullbackBundleCore_mk_iff
      (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
      ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
      pbase (fun z ↦ z.2)).1 continuous_id
  have h := ((complexSphereProductRotation g).symm.contMDiff.continuous_tangentMap
    (by simp)).comp hsource
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  apply congrArg (fun x : D → ℂ ↦
    (⟨sphereProductInverseRotationCoordinates g z.proj, x⟩ :
      (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace))
  exact (sphereProductInverseRotationTangent_apply g z.proj z.2).symm

/-- The actual forward rotation from complex sphere coordinates into the
original round sphere product. -/
def sphereProductRotationCoordinates (g : D → SO₃) :
    C((D → OnePoint ℂ), (D → UnitSphere)) :=
  ⟨fun p ↦ productRotation g ((potentialSphereCoordinates D).symm p),
    (productRotation g).continuous.comp (potentialSphereCoordinates D).symm.continuous⟩

/-- The forward complex and round rotations commute with the fixed coordinates. -/
theorem sphereProductRotationCoordinates_coordinates (g : D → SO₃)
    (p : D → OnePoint ℂ) :
    potentialSphereCoordinates D (sphereProductRotationCoordinates g p) =
      complexSphereProductRotation g p := by
  funext i
  change sphereCoordinates.symm (sphereCoordinates
    (riemannRotation (g i) (sphereCoordinates.symm (sphereCoordinates (p i))))) = _
  rw [sphereCoordinates.symm_apply_apply, sphereCoordinates.symm_apply_apply]
  rfl

/-- The actual complex derivative used to push an extending disk frame into
the native round sphere-product core. -/
def sphereProductRotationTangent (g : D → SO₃) (p : D → OnePoint ℂ) :
    (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  (tangentSpaceCastModel 𝓘(ℂ, D → ℂ) p).symm.trans
    (((complexSphereProductRotation g).mfderivToContinuousLinearEquiv
      (by simp) p).trans
      (tangentSpaceCastModel 𝓘(ℂ, D → ℂ) (complexSphereProductRotation g p)))

theorem sphereProductRotationTangent_apply (g : D → SO₃)
    (p : D → OnePoint ℂ) (x : D → ℂ) :
    sphereProductRotationTangent g p x =
      (mfderiv 𝓘(ℂ, D → ℂ) 𝓘(ℂ, D → ℂ) (complexSphereProductRotation g) p x :
        D → ℂ) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

/-- The forward tangent map is continuous in the actual native core topology. -/
theorem continuous_sphereProductRotationTangent (g : D → SO₃) :
    Continuous (fun z : (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace ↦
      (⟨sphereProductRotationCoordinates g z.proj,
        sphereProductRotationTangent g z.proj z.2⟩ :
          (sphereProductComplexTangentCore D).TotalSpace)) := by
  let C := tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)
  let pbase : C(C.TotalSpace, D → OnePoint ℂ) := ⟨TotalSpace.proj, C.continuous_proj⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff C
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
    ((sphereProductRotationCoordinates g).comp pbase)
    (fun z ↦ sphereProductRotationTangent g z.proj z.2)).2
  have h := (complexSphereProductRotation g).contMDiff.continuous_tangentMap (by simp)
  refine h.congr fun z ↦ ?_
  simp only [tangentMap]
  apply TotalSpace.ext
  · exact (sphereProductRotationCoordinates_coordinates g z.proj).symm
  · exact heq_of_eq (sphereProductRotationTangent_apply g z.proj z.2).symm

/-- An actual extending complex frame may be pushed through the rotation
without choosing another frame or assuming its determinant phase. -/
theorem continuous_sphereProductRotationTangent_frame
    {X : Type} [TopologicalSpace X] (g : D → SO₃)
    (f : C(X, D → OnePoint ℂ)) (φ : X → (D → ℂ) ≃L[ℂ] (D → ℂ))
    (hφ : Continuous fun z : X × (D → ℂ) ↦
      (⟨f z.1, φ z.1 z.2⟩ :
        (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace)) :
    Continuous (fun z : X × (D → ℂ) ↦
      (⟨sphereProductRotationCoordinates g (f z.1),
        ((φ z.1).trans (sphereProductRotationTangent g (f z.1))) z.2⟩ :
          (sphereProductComplexTangentCore D).TotalSpace)) :=
  (continuous_sphereProductRotationTangent g).comp hφ

end JainFirst.Floer.V4
