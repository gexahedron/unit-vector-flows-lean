module

public import JainFirst.Floer.SphereProduct
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import all JainFirst.Floer.SphereProduct

/-!
# Independent height Hamiltonians on a finite sphere product

The Hamiltonian is the sum of one height in each coordinate. Its rotation
parameters realize every tangent vector at every point of the actual ambient
sphere product. The statement includes the product indexed by the empty type.
-/

public noncomputable section

open Function Set TauCeti Matrix WithLp LieAlgebra.Orthogonal
open scoped BigOperators ContDiff Manifold InnerProductSpace EuclideanSpace

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {D : Type} [Fintype D]

/-- The height on one sphere in the specified direction. -/
def sphereHeightComponent (a : Vec3) (p : UnitSphere) : ℝ :=
  ⟪a, (p : Vec3)⟫_ℝ

private theorem contMDiff_sphereHeightComponent :
    ContMDiff (𝓘(ℝ, Vec3).prod (𝓡 2)) 𝓘(ℝ) ∞ (uncurry sphereHeightComponent) := by
  have hi : ContMDiff (𝓘(ℝ, Vec3).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ) ∞
      (fun z : Vec3 × Vec3 ↦ ⟪z.1, z.2⟫_ℝ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_inner.contMDiff
  exact hi.comp (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))

private theorem contMDiff_sphereHeightComponent_fixed (a : Vec3) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (sphereHeightComponent a) :=
  contMDiff_sphereHeightComponent.comp (contMDiff_const.prodMk contMDiff_id)

/-- The actual height Hamiltonian for simultaneous independent rotations. -/
def sphereProductHeight (a : D → Vec3) (p : D → UnitSphere) : ℝ :=
  ∑ d, sphereHeightComponent (a d) (p d)

/-- The heights are jointly smooth in their coefficients and their points. -/
theorem contMDiff_sphereProductHeight :
    ContMDiff (𝓘(ℝ, D → Vec3).prod (sphereProductModel D)) 𝓘(ℝ) ∞
      (uncurry (sphereProductHeight (D := D))) := by
  change ContMDiff _ _ _ (fun z : (D → Vec3) × (D → UnitSphere) ↦
    ∑ d, sphereHeightComponent (z.1 d) (z.2 d))
  have h (d : D) : ContMDiff (𝓘(ℝ, D → Vec3).prod (sphereProductModel D)) 𝓘(ℝ) ∞
      (fun z : (D → Vec3) × (D → UnitSphere) ↦ sphereHeightComponent (z.1 d) (z.2 d)) :=
    contMDiff_sphereHeightComponent.comp
      (((ContinuousLinearMap.proj d : (D → Vec3) →L[ℝ] Vec3).contDiff.contMDiff.comp
        contMDiff_fst).prodMk (contMDiff_apply.comp contMDiff_snd))
  simpa only [Finset.sum_apply] using (ContMDiff.sum (t := Finset.univ) fun d _ ↦ h d)

theorem sphereProductHeight_smul (r : ℝ) (a : D → Vec3) :
    sphereProductHeight (r • a) = r • sphereProductHeight a := by
  funext p
  simp only [sphereProductHeight, sphereHeightComponent, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, Finset.mul_sum]

/-- With the actual product area form the height vector field is coordinatewise. -/
theorem hamiltonianVectorField_sphereProductHeight (a : D → Vec3) (p : D → UnitSphere)
    (d : D) :
    (sphereProductForm D).hamiltonianVectorField (sphereProductHeight a) p d =
      sphereAreaForm.hamiltonianVectorField (sphereHeightComponent (a d)) (p d) := by
  let X (q : D → UnitSphere) : TangentSpace (sphereProductModel D) q :=
    fun j ↦ sphereAreaForm.hamiltonianVectorField (sphereHeightComponent (a j)) (q j)
  have hX : (sphereProductForm D).IsHamiltonianVectorField (sphereProductHeight a) X := by
    apply SmoothTwoForm.isHamiltonianVectorField_iff.mpr
    intro q w
    rw [sphereProductForm_eval]
    change (∑ j, sphereAreaForm.eval₂ (q j) (X q j) (w j)) =
      (mvfderiv (sphereProductModel D) (sphereProductHeight a) q) w
    have hd (j : D) : MDifferentiableAt (sphereProductModel D) 𝓘(ℝ)
        (sphereHeightComponent (a j) ∘ fun r : D → UnitSphere ↦ r j) q :=
      ((contMDiff_sphereHeightComponent_fixed (a j)).comp contMDiff_apply
        ).mdifferentiableAt (by simp)
    change _ = mvfderiv (sphereProductModel D)
      (fun r : D → UnitSphere ↦ ∑ j, (sphereHeightComponent (a j) ∘ fun s ↦ s j) r) q w
    rw [mvfderiv_fun_sum (fun j _ ↦ hd j), sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change sphereAreaForm.eval₂ (q j)
      (sphereAreaForm.hamiltonianVectorField (sphereHeightComponent (a j)) (q j)) (w j) =
      mvfderiv (sphereProductModel D) (sphereHeightComponent (a j) ∘ fun r ↦ r j) q w
    have hip : HasMFDerivAt (sphereProductModel D) (𝓡 2)
        (fun r : D → UnitSphere ↦ r j) q
          (ContinuousLinearMap.proj j) := TauCeti.hasMFDerivAt_apply j q
    have hij := (contMDiff_sphereHeightComponent_fixed (a j)).mdifferentiableAt
      (by simp) (x := q j)
    rw [isSymplectic_sphereAreaForm.isNondegenerate.eval₂_hamiltonianVectorField,
      mvfderiv_comp q hij hip.mdifferentiableAt, hip.mfderiv]
    rfl
  simpa only [X] using congrFun (congrFun
    ((sphereProductForm_isSymplectic D).isNondegenerate.isHamiltonianVectorField_iff_eq.1 hX
      ).symm p) d

private theorem hamiltonianVectorField_sphereHeightComponent (a : Vec3) :
    sphereAreaForm.hamiltonianVectorField (sphereHeightComponent a) =
      sphereRotationAction (soThreeEquiv ℝ (ofLp a)) := by
  have he : sphereHeightComponent a =
      fun p : UnitSphere ↦ soThreeDualEquiv ℝ (ofLp (p : Vec3))
        (soThreeEquiv ℝ (ofLp a)) := by
    funext p
    simp [sphereHeightComponent, EuclideanSpace.inner_eq_star_dotProduct, soThreeDualEquiv_apply,
      dotProduct_comm]
  rw [he]
  exact (isSymplectic_sphereAreaForm.isNondegenerate.isHamiltonianVectorField_iff_eq.mp
    (isMomentMap_sphereRotationAction.isHamiltonianVectorField _)).symm

/-- Independent rotation coefficients realize every product tangent velocity. -/
theorem surjective_hamiltonianVectorField_sphereProductHeight (p : D → UnitSphere) :
    Surjective (fun a : D → Vec3 ↦
      (sphereProductForm D).hamiltonianVectorField (sphereProductHeight a) p) := by
  classical
  intro v
  have h (d : D) : ∃ A, sphereRotationAction A (p d) = v d :=
    (sphereRotationAction.mem_orbitTangent_iff (p d)).mp
      (by rw [orbitTangent_sphereRotationAction]; trivial)
  choose A hA using h
  refine ⟨fun d ↦ toLp 2 ((soThreeEquiv ℝ).symm (A d)), ?_⟩
  funext d
  change (sphereProductForm D).hamiltonianVectorField
    (sphereProductHeight (fun j ↦ toLp 2 ((soThreeEquiv ℝ).symm (A j)))) p d = v d
  rw [hamiltonianVectorField_sphereProductHeight,
    hamiltonianVectorField_sphereHeightComponent, ofLp_toLp, LinearEquiv.apply_symm_apply]
  exact hA d

end JainFirst.Floer.V4
