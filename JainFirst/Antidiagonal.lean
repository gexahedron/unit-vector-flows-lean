module

public import JainFirst.SphereIntersection
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Graph
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Diffeomorphism.Sphere

/-!
# The antidiagonal of two spheres

The antipodal map reverses the sphere area form. The graph criterion for Lagrangian
embeddings then gives the antidiagonal used in every edge factor of the paper.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace JainFirst

open TauCeti

/-- The sum of the two equal-area sphere forms is symplectic. -/
theorem isSymplectic_sphereProduct :
    (sphereAreaForm.prod sphereAreaForm).IsSymplectic :=
  isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm

/-- The antidiagonal sphere is a Lagrangian embedding in the product with equal area forms. -/
theorem isLagrangianEmbedding_antidiagonal :
    isSymplectic_sphereProduct.isNondegenerate.IsLagrangianEmbedding (𝓡 2)
      (fun x : UnitSphere => (x, -x)) := by
  let _ : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  let a : UnitSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere :=
    LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) (LinearIsometryEquiv.neg ℝ) ∞
  have ha : (a : UnitSphere → UnitSphere) = fun x => -x :=
    funext (LinearIsometryEquiv.unitSphereDiffeomorph_neg_apply (n := 2) (m := ∞))
  have hp : SmoothForm.mpullback a a.contMDiff sphereAreaForm = -sphereAreaForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.neg_toRoughForm, ha, sphereAreaForm_eq_sphereVolumeForm]
    funext x
    simpa only [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_smul, Pi.neg_apply]
      using (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.mpullback_neg_sphereVolumeForm x
  have h := isSymplectic_sphereAreaForm.isNondegenerate
  have hg := (h.isLagrangianEmbedding_graph_iff h.neg a).mpr (by rw [map_neg, hp, neg_neg])
  simpa only [SmoothTwoForm.twistedProd_eq_prod_neg, neg_neg, ha] using hg

end JainFirst
