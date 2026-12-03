module

public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov
import all JainFirst.Pairwise.CobordismFixedBoundaryCarriers
import JainFirst.Pairwise.NativeEdgePolarCompletion
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-! The two literal product cobordism embeddings are Lagrangian for the same native area form. -/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 160000

section Reassociation

variable {E₀ E₁ E₂ H₀ H₁ H₂ X₀ X₁ X₂ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace X₀] [ChartedSpace H₀ X₀] [IsManifold I₀ ∞ X₀]
  [TopologicalSpace X₁] [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  [TopologicalSpace X₂] [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]

/-- The actual reassociation differential transports the genuine sum of
three smooth factor forms, with no change of the factor pairings. -/
private theorem mixedStageCobordismRelative_prodAssoc_mpullback
    (ω₀ : SmoothTwoForm I₀ X₀) (ω₁ : SmoothTwoForm I₁ X₁) (ω₂ : SmoothTwoForm I₂ X₂) :
    let A := (Diffeomorph.prodAssocOfModels I₀ I₁ I₂ X₀ X₁ X₂ ∞).symm
    SmoothForm.mpullback A A.contMDiff ((ω₀.prod ω₁).prod ω₂) = ω₀.prod (ω₁.prod ω₂) := by
  intro A
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  have hA : (A : X₀ × (X₁ × X₂) → (X₀ × X₁) × X₂) = fun z ↦ ((z.1,(Prod.fst ∘ Prod.snd) z),(Prod.snd ∘ Prod.snd) z) :=
    funext fun _ ↦ Diffeomorph.prodAssocOfModels_symm_apply I₀ I₁ I₂ X₀ X₁ X₂ ∞ _
  have h₀ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) I₀ (Prod.fst : X₀ × (X₁ × X₂) → X₀) p :=
    mdifferentiableAt_fst
  have h₂₃ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) (I₁.prod I₂) (Prod.snd : X₀ × (X₁ × X₂) → X₁ × X₂) p :=
    mdifferentiableAt_snd
  have h₁' : MDifferentiableAt (I₁.prod I₂) I₁ (Prod.fst : X₁ × X₂ → X₁) p.2 := mdifferentiableAt_fst
  have h₂' : MDifferentiableAt (I₁.prod I₂) I₂ (Prod.snd : X₁ × X₂ → X₂) p.2 := mdifferentiableAt_snd
  have h₁ := h₁'.comp p h₂₃
  have h₂ := h₂'.comp p h₂₃
  have hD (u : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
      mfderiv (I₀.prod (I₁.prod I₂)) ((I₀.prod I₁).prod I₂) A p u =
        (show TangentSpace ((I₀.prod I₁).prod I₂) (A p) from ((u.1,u.2.1),u.2.2)) := by
    erw [hA, mfderiv_prodMk (h₀.prodMk h₁) h₂, ContinuousLinearMap.prod_apply, mfderiv_prodMk h₀ h₁,
      ContinuousLinearMap.prod_apply, mfderiv_comp_apply p h₁' h₂₃, mfderiv_comp_apply p h₂' h₂₃]
    simp only [mfderiv_fst, mfderiv_snd]
    rfl
  rw [SmoothForm.eval₂_mpullback, hD v, hD w]
  simp only [SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply]
  have hAp : A p = ((p.1,p.2.1),p.2.2) :=
    Diffeomorph.prodAssocOfModels_symm_apply I₀ I₁ I₂ X₀ X₁ X₂ ∞ p
  erw [hAp]
  exact add_assoc _ _ _

end Reassociation

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "ambientForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hNative" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate)

section Lower

variable {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))

/-- The actual planar-graph times moved compact lower brane is Lagrangian
in the literal edge-first ambient grouping. -/
theorem mixedStageCobordismRelativeLowerEmbedding_isLagrangian
    (hP : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I (P : N → Pair × (D → UnitSphere))) :
    (hNative D).isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I) (cobordismFixedBoundaryLowerEmbedding hprofile P) := by
  let γ := cobordismFixedPlanarEmbedding hprofile
  have hγ := EdgeCircleLift.planarArc_isLagrangianEmbedding γ.isSmoothEmbedding
  have hQ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianEmbedding I (P : N → Pair × (D → UnitSphere)) :=
    (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding P.isSmoothEmbedding).mpr hP
  let A := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) PModel (sphereProductModel D) ℂ Pair (D → UnitSphere) ∞).symm
  have hA : SmoothForm.mpullback A A.contMDiff (ambientForm D) =
      stdComplexSymplecticForm.constSmooth.prod ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) :=
    mixedStageCobordismRelative_prodAssoc_mpullback stdComplexSymplecticForm.constSmooth
      (sphereAreaForm.prod sphereAreaForm) (sphereProductForm D)
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (cobordismFixedBoundaryLowerEmbedding hprofile P).isSmoothEmbedding).mpr
  have hh : (cobordismFixedBoundaryLowerEmbedding hprofile P : ℝ × N → CobordismFixedBoundaryAmbient (D → UnitSphere)) =
      A ∘ Prod.map γ P := by
    funext p
    rw [cobordismFixedBoundaryLowerEmbedding_apply, Function.comp_apply, Prod.map_apply']
    rw [show A (γ p.1,P p.2) = ((γ p.1,(P p.2).1),(P p.2).2) from
      Diffeomorph.prodAssocOfModels_symm_apply 𝓘(ℝ, ℂ) PModel (sphereProductModel D) ℂ Pair (D → UnitSphere) ∞ _]
    simp only [γ, cobordismFixedPlanarEmbedding, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  rw [hh]
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianMap_diffeomorph_comp_iff
    (hσ₂ := (hNative D).isNondegenerate) A hA).mpr
    (hγ.prodMap hQ).isLagrangianMap

end Lower

section Upper

variable {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (Q : SmoothEmbedding I (sphereProductModel D) ∞ N (D → UnitSphere))

local instance mixedStageCobordismRelativeProductUpperTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance mixedStageCobordismRelativeProductUpperTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The actual cylindrical trace times the remaining product brane is
Lagrangian for the same literal product form. -/
theorem mixedStageCobordismRelativeUpperEmbedding_isLagrangian
    (hQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I (Q : N → (D → UnitSphere))) :
    (hNative D).isNondegenerate.IsLagrangianEmbedding ((TraceModel).prod I) (cobordismFixedBoundaryUpperEmbedding hR Q) := by
  have htr := cylindricalTraceSmoothAtlas_isLagrangian hR (Fact.out (p := R < 1 / 8))
  have hQL : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I (Q : N → (D → UnitSphere)) :=
    (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding Q.isSmoothEmbedding).mpr hQ
  have hh : (cobordismFixedBoundaryUpperEmbedding hR Q : cylindricalTrace hR × N → CobordismFixedBoundaryAmbient (D → UnitSphere)) =
      Prod.map (Subtype.val : cylindricalTrace hR → ℂ × Pair) Q := by
    funext p
    rw [cobordismFixedBoundaryUpperEmbedding_apply, Prod.map_apply']
  rw [hh]
  exact htr.prodMap hQL

end Upper

end JainFirst.Pairwise
