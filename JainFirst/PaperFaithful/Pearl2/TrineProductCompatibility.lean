module

public import JainFirst.J0TriangleTameness
import all JainFirst.Floer.Triangle
import all JainFirst.SphereProductMaslovSections

/-! The actual round product form is compatible with the fixed
complex structure, using its three Fubini–Study factors. -/

public noncomputable section

open Function TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1700000

private theorem sphereForm_invariant (p : OnePoint ℂ) :
    (sphereForm_nonDegenerate.symplecticFormAt p).Invariant
      (AlmostComplexStructure.ofComplexModule ℂ) := by
  rw [SymplecticForm.invariant_iff]
  intro v w
  simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  change ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).eval₂ p
    (Complex.I • (show ℂ from v)) (Complex.I • (show ℂ from w)) =
    ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).eval₂ p v w
  simp only [SmoothForm.eval₂_smul, OnePoint.eval₂_fubiniStudyForm, smul_eq_mul, map_mul, Complex.conj_I]
  ring_nf
  simp

private theorem prodForm_invariant {F G H K M N : Type}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℂ F] [NormedSpace ℂ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ F H} {J : ModelWithCorners ℝ G K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N}
    (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate) (p : M × N)
    (h₁ : (hσ.symplecticFormAt p.1).Invariant (AlmostComplexStructure.ofComplexModule F))
    (h₂ : (hτ.symplecticFormAt p.2).Invariant (AlmostComplexStructure.ofComplexModule G)) :
    ((hσ.prod hτ).symplecticFormAt p).Invariant (AlmostComplexStructure.ofComplexModule (F × G)) := by
  let D := (Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).toLinearEquiv
  let A := AlmostComplexStructure.ofComplexModule (F × G)
  let Ω := (hσ.prod hτ).symplecticFormAt p
  have hΩ : Ω.transport D = (hσ.symplecticFormAt p.1).prod (hτ.symplecticFormAt p.2) :=
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_prod hσ hτ p
  have hA : A.transport D =
      (AlmostComplexStructure.ofComplexModule F).prod (AlmostComplexStructure.ofComplexModule G) := by
    ext z <;> rfl
  apply (SymplecticForm.invariant_transport_iff Ω A D).mp
  rw [hΩ, hA]
  exact SymplecticForm.prod_invariant h₁ h₂

/-- The round product form is compatible with the actual product structure. -/
theorem triangleProductStructure_compatible :
    trineProductForm.Compatible triangleProductStructure := by
  refine ⟨?_, triangleProductStructure_tames⟩
  have he : (triangleCoordinates.symm : RiemannTrineProduct → TrineProduct) = sphereDiffeomorph₃ := rfl
  have hI : SmoothTwoForm.Invariant (SmoothForm.mpullback triangleCoordinates.symm
      triangleCoordinates.symm.contMDiff trineProductForm)
      (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates RiemannTrineProduct) := by
    rw [SmoothTwoForm.invariant_iff]
    intro p v w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply]
    have h := (SymplecticForm.invariant_iff _ _).1 (prodForm_invariant sphereForm_nonDegenerate
      (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate) p (sphereForm_invariant p.1)
      (prodForm_invariant sphereForm_nonDegenerate sphereForm_nonDegenerate p.2
        (sphereForm_invariant p.2.1) (sphereForm_invariant p.2.2))) v w
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h
    change (sphereForm.prod (sphereForm.prod sphereForm)).eval₂ p
      (Complex.I • (show TrineComplexCoordinates from v)) (Complex.I • (show TrineComplexCoordinates from w)) =
      (sphereForm.prod (sphereForm.prod sphereForm)).eval₂ p v w at h
    rw [← sphereDiffeomorph₃_pullback] at h
    simp only [SmoothForm.eval₂_mpullback] at h ⊢
    rw [he]
    have hd : mfderiv 𝓘(ℝ, TrineComplexCoordinates) triangleModel sphereDiffeomorph₃ p =
        mfderiv (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ)))) triangleModel sphereDiffeomorph₃ p := by
      rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    rw [hd]
    exact h
  have h := hI.pullback triangleCoordinates
  have hform : SmoothForm.mpullback triangleCoordinates triangleCoordinates.contMDiff
      (SmoothForm.mpullback triangleCoordinates.symm triangleCoordinates.symm.contMDiff
        trineProductForm) = trineProductForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      ← mpullback_comp (triangleCoordinates.mdifferentiable (by simp))
        (triangleCoordinates.symm.mdifferentiable (by simp))]
    rw [show (triangleCoordinates.symm ∘ triangleCoordinates : TrineProduct → TrineProduct) = id
      from funext triangleCoordinates.symm_apply_apply, mpullback_id]
  rwa [hform] at h

end JainFirst.Floer
