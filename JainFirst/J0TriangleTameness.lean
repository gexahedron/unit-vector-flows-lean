module

public import JainFirst.Floer.Triangle
import all JainFirst.Floer.Triangle
import all JainFirst.SphereProductMaslovSections

/-!
# Tameness of the fixed product complex structure

The sphere-area and Fubini--Study comparison already used by the geometric Maslov
construction proves tameness at `J₀`. This records the application to the actual
round-product two-form and the actual Floer product structure.
-/

public noncomputable section

open Function TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

/-- The area form of the three round spheres tames the fixed product structure `J₀`. -/
theorem triangleProductStructure_tames :
    trineProductForm.Tames triangleProductStructure := by
  have he : (triangleCoordinates.symm : RiemannTrineProduct → TrineProduct) =
      sphereDiffeomorph₃ := rfl
  have ht : SmoothTwoForm.Tames (SmoothForm.mpullback triangleCoordinates.symm
      triangleCoordinates.symm.contMDiff trineProductForm)
      (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
        RiemannTrineProduct) := by
    rw [SmoothTwoForm.tames_iff]
    intro p v hv
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
    have h := prodForm_tames sphereForm_nonDegenerate
      (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate) p (sphereForm_tames p.1)
      (prodForm_tames sphereForm_nonDegenerate sphereForm_nonDegenerate p.2
        (sphereForm_tames p.2.1) (sphereForm_tames p.2.2)) v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h
    change 0 < (sphereForm.prod (sphereForm.prod sphereForm)).eval₂ p v
      (Complex.I • (show TrineComplexCoordinates from v)) at h
    rw [← sphereDiffeomorph₃_pullback] at h
    simp only [SmoothForm.eval₂_mpullback] at h ⊢
    rw [he]
    have hd : mfderiv 𝓘(ℝ, TrineComplexCoordinates) triangleModel
        sphereDiffeomorph₃ p =
        mfderiv (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) triangleModel
          sphereDiffeomorph₃ p := by
      rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    rw [hd]
    exact h
  have h := ht.pullback triangleCoordinates
  have hform : SmoothForm.mpullback triangleCoordinates triangleCoordinates.contMDiff
      (SmoothForm.mpullback triangleCoordinates.symm triangleCoordinates.symm.contMDiff
        trineProductForm) = trineProductForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      ← mpullback_comp (triangleCoordinates.mdifferentiable (by simp))
        (triangleCoordinates.symm.mdifferentiable (by simp))]
    rw [show (triangleCoordinates.symm ∘ triangleCoordinates : TrineProduct → TrineProduct) = id
      from funext triangleCoordinates.symm_apply_apply, mpullback_id]
  rw [hform] at h
  exact h

end JainFirst.Floer
