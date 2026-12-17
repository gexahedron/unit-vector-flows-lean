module

public import JainFirst.Pairwise.NativeCircleBundle
public import JainFirst.Antidiagonal
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Diffeomorphism.Sphere
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.EdgeCircleLift

open SphereCylinder GraphTrace

/-- The antidiagonal parametrization used on the sphere side of the handle. -/
def polarAntidiagonal (b : UnitSphere) : UnitSphere × UnitSphere := (-b, b)

/-- The sphere parameter extends across both poles as a Lagrangian embedding. -/
theorem polarAntidiagonal_isLagrangianEmbedding :
    isSymplectic_sphereProduct.isNondegenerate.IsLagrangianEmbedding (𝓡 2)
      polarAntidiagonal := by
  let _ : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  let a : UnitSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere :=
    LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) (LinearIsometryEquiv.neg ℝ) ∞
  have ha : (a : UnitSphere → UnitSphere) = fun x => -x :=
    funext (LinearIsometryEquiv.unitSphereDiffeomorph_neg_apply (n := 2) (m := ∞))
  have h := a.isLagrangianEmbedding_comp_diffeomorph_iff.mpr
    isLagrangianEmbedding_antidiagonal
  change isSymplectic_sphereProduct.isNondegenerate.IsLagrangianEmbedding (𝓡 2)
    (fun x : UnitSphere => (-x, x))
  simpa only [Function.comp_def, ha, neg_neg] using h

/-- The full product completion, parametrized by the actual sphere. -/
def polarProduct (p : ℂ × UnitSphere) : ℂ × (UnitSphere × UnitSphere) :=
  (p.1, polarAntidiagonal p.2)

theorem polarProduct_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, ℂ).prod (𝓡 2))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ polarProduct :=
  Manifold.IsSmoothEmbedding.id.prodMap
    polarAntidiagonal_isLagrangianEmbedding.isSmoothEmbedding

/-- The polar completion has exactly the product antidiagonal as its image. -/
theorem polarProduct_range : Set.range polarProduct =
    {p : ℂ × (UnitSphere × UnitSphere) | p.2.1 = -p.2.2} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro hp
    refine ⟨(p.1,p.2.2), ?_⟩
    exact Prod.ext rfl (Prod.ext hp.symm rfl)

/-- The actual product derivative, valid also at the poles. -/
theorem polarProduct_mfderiv (p : ℂ × UnitSphere)
    (v : TangentSpace (𝓘(ℝ, ℂ).prod (𝓡 2)) p) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2)))
      polarProduct p v =
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℂ)) (J := (𝓡 2).prod (𝓡 2))
        (polarProduct p)).symm
        ((Manifold.tangentSpaceProdEquiv p v).1,
         mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) polarAntidiagonal p.2
           (Manifold.tangentSpaceProdEquiv p v).2) := by
  have ha := polarAntidiagonal_isLagrangianEmbedding.isImmersion.contMDiff
  change mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2))
    (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) (Prod.map id polarAntidiagonal) p v = _
  convert (by
    simpa only [mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.symm_apply_apply]
      using (Manifold.mfderiv_prodMap_apply (f := id) (g := polarAntidiagonal)
      (mdifferentiable_id p.1) (ha.mdifferentiableAt (by simp))
      (Manifold.tangentSpaceProdEquiv p v))) using 1
  rfl

/-- Pulling back the ambient form leaves exactly the planar area form.
The two sphere terms cancel on the entire sphere, including both poles. -/
theorem polarProduct_area (p : ℂ × UnitSphere)
    (v w : TangentSpace (𝓘(ℝ, ℂ).prod (𝓡 2)) p) :
    (show ℝ from nativeLiftedCollarForm.eval₂ (polarProduct p)
      (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) polarProduct p v)
      (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) polarProduct p w)) =
      stdComplexSymplecticForm (Manifold.tangentSpaceProdEquiv p v).1
        (Manifold.tangentSpaceProdEquiv p w).1 := by
  rw [polarProduct_mfderiv, polarProduct_mfderiv]
  have hz := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
    polarAntidiagonal_isLagrangianEmbedding.isLagrangianMap.isIsotropicMap) p.2 v.2 w.2
  simp only [polarProduct]
  unfold nativeLiftedCollarForm
  erw [SmoothTwoForm.eval₂_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, SymplecticForm.constSmooth_apply]
  change stdComplexSymplecticForm (Manifold.tangentSpaceProdEquiv p v).1
    (Manifold.tangentSpaceProdEquiv p w).1 + _ = _
  erw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  erw [hz, add_zero]

/-- An embedded planar arc is automatically Lagrangian for planar area. -/
theorem planarArc_isLagrangianEmbedding {γ : ℝ → ℂ}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).IsLagrangianEmbedding
      𝓘(ℝ) γ := by
  have hiso : (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).IsIsotropicMap
      𝓘(ℝ) γ := by
    apply SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
    intro p v w
    have hv : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ p v = (show ℝ from v) • mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ p (show TangentSpace 𝓘(ℝ) p from (1 : ℝ)) := by
      rw [← map_smul]
      congr 1
      change (show ℝ from v) = (show ℝ from v) * 1
      exact (mul_one _).symm
    have hw : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ p w = (show ℝ from w) • mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ p (show TangentSpace 𝓘(ℝ) p from (1 : ℝ)) := by
      rw [← map_smul]
      congr 1
      change (show ℝ from w) = (show ℝ from w) * 1
      exact (mul_one _).symm
    rw [hv, hw, SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_self]
    change (show ℝ from v) * ((show ℝ from w) * (0 : ℝ)) = 0
    exact mul_eq_zero_of_right _ (mul_zero _)
  exact hiso.isLagrangianEmbedding_of_finrank hγ (by simp [Complex.finrank_real_complex])

/-- A planar arc times the full antidiagonal, with its sphere parameter. -/
def polarArc (γ : ℝ → ℂ) (p : ℝ × UnitSphere) : ℂ × (UnitSphere × UnitSphere) :=
  polarProduct (γ p.1, p.2)

/-- Both polar caps are ordinary smooth Lagrangian products; no collapsed
circle coordinate or smooth quotient structure is required at either pole. -/
theorem polarArc_isLagrangianEmbedding {γ : ℝ → ℂ}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 2)) (polarArc γ) :=
  (planarArc_isLagrangianEmbedding hγ).prodMap polarAntidiagonal_isLagrangianEmbedding

/-- Literal overlap of the nonpolar lift with the completed product. -/
theorem nativeCircleBundle_antidiagonal_overlap (z : ℂ) (h : heightDomain) (v : Circle) :
    (z, nativeCircleBundle ((h, -1), v)) =
      polarProduct (z, point (negHeight h) v) := by
  change (z, (point h (-1 * v), point (negHeight h) v)) =
    (z, (-point (negHeight h) v, point (negHeight h) v))
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply Subtype.ext
  have hn := point_neg (negHeight h) v
  have hh : negHeight (negHeight h) = h := by
    apply Subtype.ext
    change -(-(h : ℝ)) = (h : ℝ)
    exact neg_neg _
  rw [hh] at hn
  change (point h (-1 * v) : Vec3) = -(point (negHeight h) v : Vec3)
  simpa only [neg_one_mul] using hn

/-- The smooth product extension agrees on both punctured caps for every
point of the planar arc, before any choice of cap coordinates. -/
theorem polarArc_nonpolar_overlap (γ : ℝ → ℂ) (t : ℝ) (h : heightDomain) (v : Circle) :
    polarArc γ (t, point (negHeight h) v) =
      (γ t, nativeCircleBundle ((h, -1), v)) :=
  (nativeCircleBundle_antidiagonal_overlap (γ t) h v).symm

end JainFirst.Pairwise.EdgeCircleLift
