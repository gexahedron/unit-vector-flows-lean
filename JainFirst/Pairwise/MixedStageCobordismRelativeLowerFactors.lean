module

public import JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all JainFirst.SphereProductMaslovSections
import all JainFirst.Floer.V4.Cards.PotentialGeometry

/-!
# Real forms of the two literal lower cobordism factors

The actual planar graph has tangent vector `1 + i σ'`, whose real part
is one. The compact moved Lagrangian is totally real in the common
two-sphere and remaining-sphere coordinates, using the product of the
actual normalized sphere forms rather than a surrogate real model.
-/

public noncomputable section

open Complex Function Manifold Module Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 160000

section Planar

variable {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)

def mixedStageCobordismRelativePlanarGenerator (profile : ℝ → ℝ) (x : ℝ) : ℂ :=
  ⟨1, deriv profile x⟩

include hprofile in
theorem hasDerivAt_mixedStageCobordismRelativePlanarGenerator (x : ℝ) :
    HasDerivAt (cobordismFixedPlanarParam profile)
      (mixedStageCobordismRelativePlanarGenerator profile x) x := by
  have h := (hasDerivAt_id x).prodMk ((hprofile.differentiable (by simp) x).hasDerivAt)
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x h

include hprofile in
theorem mixedStageCobordismRelativePlanarTangent_eq (x : ℝ) :
    (show Submodule ℝ ℂ from
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x).range) =
      ℝ ∙ mixedStageCobordismRelativePlanarGenerator profile x := by
  have hh : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x : ℝ →L[ℝ] ℂ) =
      fderiv ℝ (cobordismFixedPlanarParam profile) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  change ((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x : ℝ →L[ℝ] ℂ).toLinearMap).range =
    ℝ ∙ mixedStageCobordismRelativePlanarGenerator profile x
  rw [hh, (hasDerivAt_mixedStageCobordismRelativePlanarGenerator hprofile x).hasFDerivAt.fderiv]
  exact LinearMap.range_toSpanSingleton _

include hprofile in
theorem mixedStageCobordismRelativePlanarTangent_isRealForm (x : ℝ) :
    IsComplexRealForm (show Submodule ℝ ℂ from
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x).range) := by
  rw [mixedStageCobordismRelativePlanarTangent_eq hprofile x]
  let a := mixedStageCobordismRelativePlanarGenerator profile x
  have hne : a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    change (1 : ℝ) = 0 at hr
    exact one_ne_zero hr
  let L : ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.smulOfNeZero ℂ ℂ a hne
  have hm : (ℝ ∙ (1 : ℂ)).map (L.toLinearMap.restrictScalars ℝ) = ℝ ∙ a := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    change a • (1 : ℂ) = a
    simp
  rw [← hm]
  exact isMaximalTotallyReal_span_one.map_linearEquiv L

end Planar

section Compact

variable (D : Type) [Fintype D]
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "K" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "Y" => (RiemannSphereProduct × (D → OnePoint ℂ))
local notation "F" => ((ℂ × ℂ) × (D → ℂ))
local notation "Iₖ" => (ModelWithCorners.prod Iₚ (sphereProductModel D))
local notation "Iʳ" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) 𝓘(ℝ, D → ℂ))

local instance : ChartedSpace F Y :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (D → ℂ) (D → OnePoint ℂ)

/-- The compact factor of the exact lower brane in its fixed complex
coordinates, retaining both spheres of the edge. -/
def mixedStageCobordismRelativeCompactCoordinates : K ≃ₘ⟮Iₖ, Iʳ⟯ Y where
  toEquiv := sphereDiffeomorph₂.symm.toEquiv.prodCongr (potentialSphereCoordinates D).toEquiv
  contMDiff_toFun := sphereDiffeomorph₂.symm.contMDiff.prodMap (potentialSphereCoordinates D).contMDiff
  contMDiff_invFun := sphereDiffeomorph₂.contMDiff.prodMap (potentialSphereCoordinates D).symm.contMDiff

theorem mixedStageCobordismRelativeCompactCoordinates_apply (p : K) :
    mixedStageCobordismRelativeCompactCoordinates D p =
      (antidiagonalRiemannCoordinates p.1, potentialSphereCoordinates D p.2) := by
  unfold antidiagonalRiemannCoordinates
  rfl

private def compactPhysicalForm : SmoothTwoForm Iₖ K :=
  (sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)

private theorem compactPhysical_nonDegenerate : (compactPhysicalForm D).IsNondegenerate :=
  (isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
    (sphereProductForm_isSymplectic D).isNondegenerate

private def remainingComplexForm : SmoothTwoForm 𝓘(ℝ, D → ℂ) (D → OnePoint ℂ) :=
  SmoothForm.mpullback (potentialSphereCoordinates D).symm
    (potentialSphereCoordinates D).symm.contMDiff (sphereProductForm D)

private theorem remainingComplex_nonDegenerate : (remainingComplexForm D).IsNondegenerate :=
  (sphereProductForm_isSymplectic D).isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
    (potentialSphereCoordinates D).symm.isLocalDiffeomorph

private theorem remainingComplex_tames (p : D → OnePoint ℂ) :
    ((remainingComplex_nonDegenerate D).symplecticFormAt p).Tames
      (AlmostComplexStructure.ofComplexModule (D → ℂ)) := by
  let e := potentialSphereCoordinates D
  have h := (JainFirst.Native.Slice.Block.productStructure_compatible D).pullback e.symm
  have he : e.symm.trans e = Diffeomorph.refl 𝓘(ℝ, D → ℂ) (D → OnePoint ℂ) ∞ := by
    apply Diffeomorph.ext
    intro x
    exact e.apply_symm_apply x
  have hj : (potentialProductStructure D).pullback e.symm =
      SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ) := by
    rw [potentialProductStructure, ← SmoothAlmostComplexStructure.pullback_trans, he,
      SmoothAlmostComplexStructure.pullback_refl]
  rw [hj] at h
  intro v hv
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have h' := SmoothTwoForm.tames_iff.mp h.tames p v hv
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h'
  exact h'

private theorem compactComplex_pullback :
    SmoothForm.mpullback (mixedStageCobordismRelativeCompactCoordinates D).symm
      (mixedStageCobordismRelativeCompactCoordinates D).symm.contMDiff (compactPhysicalForm D) =
      (sphereForm.prod sphereForm).prod (remainingComplexForm D) := by
  change SmoothForm.mpullback (Prod.map sphereDiffeomorph₂ (potentialSphereCoordinates D).symm)
    (sphereDiffeomorph₂.contMDiff.prodMap (potentialSphereCoordinates D).symm.contMDiff)
    ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) = _
  rw [SmoothTwoForm.mpullback_prodMap_prod sphereDiffeomorph₂.contMDiff
    (potentialSphereCoordinates D).symm.contMDiff, sphereDiffeomorph₂_pullback]
  rfl

variable {E₀ H₀ N₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  (emb : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
    (sphereProductModel D)) ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere)))

omit [IsManifold I₀ ∞ N₀] in
/-- The actual Lagrangian compact factor of the lower test boundary is a
real form in the same fixed product model as the upper trace. -/
theorem mixedStageCobordismRelativeCompactTangent_isRealForm
    (hLag : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (emb : N₀ → K))
    (p : N₀) :
    IsComplexRealForm (show Submodule ℝ F from
      (mfderiv I₀ Iʳ (mixedStageCobordismRelativeCompactCoordinates D ∘ emb) p).range) := by
  let e := mixedStageCobordismRelativeCompactCoordinates D
  let hQ := (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate).prod (remainingComplex_nonDegenerate D)
  have he : SmoothForm.mpullback e.symm e.symm.contMDiff (compactPhysicalForm D) =
      (sphereForm.prod sphereForm).prod (remainingComplexForm D) := compactComplex_pullback D
  have hSame : e.symm ∘ (e ∘ emb) = (emb : N₀ → K) :=
    funext fun x ↦ e.symm_apply_apply (emb x)
  have hL : (compactPhysical_nonDegenerate D).IsLagrangianMap I₀ (e.symm ∘ (e ∘ emb)) := by
    rw [hSame]
    exact hLag
  have h := (hQ.isLagrangianMap_diffeomorph_comp_iff (hσ₂ := compactPhysical_nonDegenerate D) e.symm he).mp hL
  have hPoint := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp h p
  have hT : (hQ.symplecticFormAt (e (emb p))).Tames (AlmostComplexStructure.ofComplexModule F) := by
    apply prodForm_tames (sphereForm_nonDegenerate.prod sphereForm_nonDegenerate)
      (remainingComplex_nonDegenerate D) (e (emb p))
    · exact prodForm_tames sphereForm_nonDegenerate sphereForm_nonDegenerate _
        (sphereForm_tames (e (emb p)).1.1) (sphereForm_tames (e (emb p)).1.2)
    · exact remainingComplex_tames D _
  exact hPoint.isMaximalTotallyReal_of_tames hT

end Compact

end JainFirst.Pairwise
