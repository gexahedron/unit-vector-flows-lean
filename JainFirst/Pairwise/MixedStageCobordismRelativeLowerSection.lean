module

public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import JainFirst.Native.StripAnalysis.StripComplexModelChange
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
import all JainFirst.SphereProductMaslovSections

/-!
# The actual lower cobordism determinant section

The true planar graph and moved compact Lagrangian give a direct sum of
real forms. Moving parentheses to the native edge-first product is a
complex-linear derivative, so the resulting section lies in the same
determinant core as the true cylindrical upper section.
-/

public noncomputable section

open Bundle Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Xₘ" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "F₂" => (ℂ × ℂ)
local notation "Fᵣ" => (D → ℂ)
local notation "Fₘ" => ((ℂ × F₂) × Fᵣ)
local notation "Y₂" => RiemannSphereProduct
local notation "Yᵣ" => (D → OnePoint ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "I꜀" => 𝓘(ℝ, ℂ)
local notation "I₂" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ))
local notation "Iᵣ" => 𝓘(ℝ, Fᵣ)
local notation "Yₐ" => (ℂ × (Y₂ × Yᵣ))
local notation "Yₘ" => ((ℂ × Y₂) × Yᵣ)
local notation "Iₐ" => (ModelWithCorners.prod I꜀ (ModelWithCorners.prod I₂ Iᵣ))
local notation "Iₘ" => (ModelWithCorners.prod (ModelWithCorners.prod I꜀ I₂) Iᵣ)

local instance : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace (ℂ × F₂) (ℂ × Y₂) Fᵣ Yᵣ

local instance : ChartedSpace (F₂ × Fᵣ) (Y₂ × Yᵣ) :=
  prodChartedSpace F₂ Y₂ Fᵣ Yᵣ

private def regroup : Yₐ ≃ₘ⟮Iₐ, Iₘ⟯ Yₘ :=
  (Diffeomorph.prodAssocOfModels I꜀ I₂ Iᵣ ℂ Y₂ Yᵣ ∞).symm

private theorem regroup_derivative (p : Yₐ) (v : TangentSpace Iₐ p) :
    (mfderiv Iₐ Iₘ (regroup D) p v : Fₘ) = ((v.1, v.2.1), v.2.2) := by
  have hg : (regroup D : Yₐ → Yₘ) =
      fun x ↦ ((x.1, (Prod.fst ∘ Prod.snd) x), (Prod.snd ∘ Prod.snd) x) :=
    funext fun x ↦ Diffeomorph.prodAssocOfModels_symm_apply I꜀ I₂ Iᵣ ℂ Y₂ Yᵣ ∞ x
  rw [hg]
  rw [mfderiv_prodMk (mdifferentiableAt_fst.prodMk
      (mdifferentiableAt_fst.comp p mdifferentiableAt_snd))
    (mdifferentiableAt_snd.comp p mdifferentiableAt_snd),
    mfderiv_prodMk mdifferentiableAt_fst (mdifferentiableAt_fst.comp p mdifferentiableAt_snd)]
  apply Prod.ext
  · apply Prod.ext
    · change mfderiv Iₐ I꜀ Prod.fst p v = v.1
      rw [mfderiv_fst]
      rfl
    · change mfderiv Iₐ I₂ (Prod.fst ∘ Prod.snd) p v = v.2.1
      rw [mfderiv_comp_apply p mdifferentiableAt_fst mdifferentiableAt_snd,
        mfderiv_fst, mfderiv_snd]
      rfl
  · change mfderiv Iₐ Iᵣ (Prod.snd ∘ Prod.snd) p v = v.2.2
    rw [mfderiv_comp_apply p mdifferentiableAt_snd mdifferentiableAt_snd,
      mfderiv_snd, mfderiv_snd]
    rfl

variable {E₀ H₀ N₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (emb : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
    (sphereProductModel D)) ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere)))

local notation "Iₛ" => ModelWithCorners.prod 𝓘(ℝ) I₀

/-- The actual lower analytic brane has a totally real tangent in the
full canonical cobordism complex model. -/
theorem mixedStageCobordismRelativeLowerEmbeddedTangent_isRealForm
    (hLag : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (emb : N₀ → (Pair × Rest)))
    (p : ℝ × N₀) :
    IsComplexRealForm
      (mixedStageCobordismRelativeEmbeddedTangent D (cobordismFixedBoundaryLowerEmbedding hprofile emb) p) := by
  let f : ℝ → ℂ := cobordismFixedPlanarParam profile
  let g : N₀ → Y₂ × Yᵣ := mixedStageCobordismRelativeCompactCoordinates D ∘ emb
  let f₀ := mfderiv 𝓘(ℝ) I꜀ f p.1
  let f₁ := mfderiv I₀ (ModelWithCorners.prod I₂ Iᵣ) g p.2
  let S := (ContinuousLinearEquiv.prodAssoc ℂ ℂ F₂ Fᵣ).symm
  have hf : ContMDiff 𝓘(ℝ) I꜀ ∞ f :=
    (contDiff_cobordismFixedPlanarParam hprofile).contMDiff
  have hg : ContMDiff I₀ (ModelWithCorners.prod I₂ Iᵣ) ∞ g :=
    (mixedStageCobordismRelativeCompactCoordinates D).contMDiff.comp emb.contMDiff
  have he : mixedStageCobordismRelativeComplexCoordinates D ∘
      (cobordismFixedBoundaryLowerEmbedding hprofile emb) = (regroup D) ∘ Prod.map f g := by
    funext x
    simp only [Function.comp_apply, mixedStageCobordismRelativeComplexCoordinates_apply,
      cobordismFixedBoundaryLowerEmbedding_apply, cylindricalTraceRiemannCoordinates_apply, regroup,
      Diffeomorph.prodAssocOfModels_symm_apply, Prod.map, f, g,
      mixedStageCobordismRelativeCompactCoordinates_apply]
  have hd : (mfderiv Iₛ 𝓘(ℝ, Fₘ)
      (mixedStageCobordismRelativeComplexCoordinates D ∘ (cobordismFixedBoundaryLowerEmbedding hprofile emb))
      p : (ℝ × E₀) →L[ℝ] Fₘ) =
      (S.toContinuousLinearMap.restrictScalars ℝ).comp (f₀.prodMap f₁) := by
    rw [he, modelWithCornersSelf_prod (E := ℂ × F₂) (F := Fᵣ),
      modelWithCornersSelf_prod (E := ℂ) (F := F₂), modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    apply ContinuousLinearMap.ext
    intro x
    rw [mfderiv_comp_apply p ((regroup D).mdifferentiable (by simp) _)
      ((hf.prodMap hg).mdifferentiableAt (by simp)),
      mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact regroup_derivative D (Prod.map f g p) ((f₀.prodMap f₁) x)
  rw [mixedStageCobordismRelativeEmbeddedTangent, hd]
  change IsComplexRealForm
    ((S.toLinearMap.restrictScalars ℝ).comp (f₀.toLinearMap.prodMap f₁.toLinearMap)).range
  rw [LinearMap.range_comp, LinearMap.range_prodMap]
  exact JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv S
    ((mixedStageCobordismRelativePlanarTangent_isRealForm hprofile p.1).isMaximalTotallyReal_prod
      (mixedStageCobordismRelativeCompactTangent_isRealForm D emb hLag p.2))

variable [FiniteDimensional ℝ E₀]

/-- The literal lower test graph carries a continuous actual tangent
determinant section in the full cobordism line. -/
theorem exists_mixedStageCobordismRelativeLowerDeterminantSection
    (hClosed : IsClosed (range emb))
    (hLag : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (emb : N₀ → (Pair × Rest))) :
    ∃ sec : ∀ p : Xₘ, (mixedStageCobordismRelativeDeterminantCore D).Fiber p,
      Continuous (fun p ↦ (⟨p, sec p⟩ : (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)) ∧
        ∀ x : ℝ × N₀, (sec (cobordismFixedBoundaryLowerEmbedding hprofile emb x) : ℂ) ∈
          determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
            (mixedStageCobordismRelativeLowerEmbeddedTangent_isRealForm D hprofile emb hLag x) := by
  refine exists_mixedStageCobordismRelativeEmbeddedSection D (cobordismFixedBoundaryLowerEmbedding hprofile emb)
    ?_ (mixedStageCobordismRelativeLowerEmbeddedTangent_isRealForm D hprofile emb hLag)
  rw [cobordismFixedBoundaryLowerEmbedding_range]
  have hGraph : IsClosed (range (cobordismFixedPlanarParam profile)) := by
    have he : range (cobordismFixedPlanarParam profile) = {z : ℂ | z.im = profile z.re} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hz
        exact ⟨z.re, Complex.ext rfl hz.symm⟩
    rw [he]
    exact isClosed_eq Complex.continuous_im (hprofile.continuous.comp Complex.continuous_re)
  exact (hGraph.preimage continuous_fst.fst).inter
    (hClosed.preimage (continuous_fst.snd.prodMk continuous_snd))

end JainFirst.Pairwise
