module

public import JainFirst.RelativeArea

/-!
# Stokes' theorem on integral smooth singular chains
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {n : ℕ}

/-- Integrating a form over an integral smooth singular boundary is integrating its exterior
derivative over the original chain. -/
@[reassoc]
theorem d_comp_integrationIntCochain {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex Zₘ).d (n + 1) n ≫
      integrationIntCochain φ = integrationIntCochain (mextDeriv φ) := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
  have hσ := integrationIntCochain_ιChainComplex (mextDeriv φ) σ 1
  rw [one_smul] at hσ
  refine ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (SmoothSimplex.integral_mextDeriv σ hφ).symm).trans hσ.symm
  let τ : SmoothSimplex I M n := (smoothSingularSubcomplex I M : SSet).δ i σ
  let g := ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ) τ).hom
  let C := (smoothSingularSubcomplex I M : SSet).chainComplex Zₘ
  let ev : (ℤ →ₗ[ℤ] C.X n) →+ C.X n :=
    ⟨⟨fun l ↦ l 1, rfl⟩, fun _ _ ↦ rfl⟩
  change (integrationIntCochain φ).hom (ev (((-1 : ℤ) ^ (i : ℕ)) • g)) =
    ((-1 : ℝ) ^ (i : ℕ)) • τ.integral φ
  rw [map_zsmul ev, map_zsmul]
  change ((-1 : ℤ) ^ (i : ℕ)) • (integrationIntCochain φ).hom (g 1) = _
  rw [integrationIntCochain_ιChainComplex φ τ 1, one_smul, ← Int.cast_smul_eq_zsmul ℝ]
  simp

end JainFirst
