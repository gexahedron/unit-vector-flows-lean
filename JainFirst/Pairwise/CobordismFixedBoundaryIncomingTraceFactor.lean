module

public import JainFirst.Pairwise.CobordismFixedBoundaryProductTracePlanes
public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingPlanarAngleCaps

/-! Identification of the lower trace of the original edge-first
weighted chart in the planar/compact product frame. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold
open JainFirst.Floer

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The actual smooth graph embedding has the planar line used by the
unrotated scalar inverse whenever its physical slope is `m`. -/
theorem cobordismFixedPlanarEmbedding_tangent_slope
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {x m : ℝ} (hm : HasDerivAt σ m x) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarEmbedding hσ) x).range =
      incomingPlanarSlopePlanes m false 0 := by
  have he : ⇑(cobordismFixedPlanarEmbedding hσ) = cobordismFixedPlanarParam σ := by
    funext y
    simp [cobordismFixedPlanarEmbedding]
  let w : ℂ := ⟨1,m⟩
  have hw : w = 1 + (m : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
  have hD : HasDerivAt (cobordismFixedPlanarParam σ) w x :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hm)
  have heq : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam σ) x : ℝ →L[ℝ] ℂ) =
      fderiv ℝ (cobordismFixedPlanarParam σ) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he, incomingPlanarSlopePlanes_lower]
  change ((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam σ) x : ℝ →L[ℝ] ℂ).toLinearMap).range =
    Submodule.span ℝ ({1 + (m : ℂ) * Complex.I} : Set ℂ)
  rw [heq, hD.hasFDerivAt.fderiv, hw]
  exact LinearMap.range_toSpanSingleton _

local notation "Pair" => UnitSphere × UnitSphere
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {E H N B H₀ N₀ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ B H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]

local notation "Iₖ" => (ModelWithCorners.prod Iₚ I)
local notation "Iedge" => (ModelWithCorners.prod (ModelWithCorners.prod Iℂ Iₚ) I)
local notation "F" => (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × E

/-- At every point where the lower graph has the stated slope, the
actual edge-first lower tangent pulls back to that planar line times
the retained compact brane tangent. The regrouping differentiates
the original embedding, rather than replacing the boundary. -/
theorem cobordismFixedBoundary_lowerTracePlane_slope
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (P' : SmoothEmbedding I₀ Iₖ ∞ N₀ (Pair × N))
    (p : ℝ × N₀) {m : ℝ} (hm : HasDerivAt σ m p.1)
    (e : F ≃L[ℝ] TangentSpace Iₖ (P' p.2)) :
    let a := (Diffeomorph.prodAssocOfModels Iℂ Iₚ I ℂ Pair N ∞).symm
    let x := ((cobordismFixedPlanarEmbedding hσ).prodMap P') p
    let frame := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e
    (mfderiv (𝓘(ℝ).prod I₀) Iedge (cobordismFixedBoundaryLowerEmbedding hσ P') p).range.comap
      (frame.trans (a.mfderivToContinuousLinearEquiv (by simp) x)).toContinuousLinearMap.toLinearMap =
      (incomingPlanarSlopePlanes m false 0).prod
        ((mfderiv I₀ Iₖ P' p.2).range.comap e.toContinuousLinearMap.toLinearMap) := by
  dsimp only
  let a := (Diffeomorph.prodAssocOfModels Iℂ Iₚ I ℂ Pair N ∞).symm
  let j := cobordismFixedPlanarEmbedding hσ
  let g := j.prodMap P'
  have hg : ⇑(cobordismFixedBoundaryLowerEmbedding hσ P') = a ∘ ⇑g := by
    funext w
    rw [cobordismFixedBoundaryLowerEmbedding_apply, Function.comp_apply]
    change _ = a ((j.prodMap P') w)
    rw [SmoothEmbedding.prodMap_apply]
    simp only [a, Diffeomorph.prodAssocOfModels_symm_apply]
    simp [j, cobordismFixedPlanarEmbedding]
  rw [hg, cobordismFixedBoundary_tracePlane_diffeomorph a (⇑g) p]
  have hp := cobordismFixedBoundary_productTracePlane_at j P' p.1 p.2
    (m := (g p).1) (n := (g p).2) (ContinuousLinearEquiv.refl ℝ ℂ) e
  change (mfderiv (𝓘(ℝ).prod I₀) (ModelWithCorners.prod Iℂ Iₖ) g (p.1,p.2)).range.comap
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e).toContinuousLinearMap.toLinearMap = _
  rw [hp]
  change ((mfderiv 𝓘(ℝ) Iℂ j p.1).range.comap (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).prod _ = _
  rw [Submodule.comap_id, cobordismFixedPlanarEmbedding_tangent_slope hσ hm]

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.cobordismFixedPlanarEmbedding_tangent_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedPlanarEmbedding_tangent_slope

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_lowerTracePlane_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_lowerTracePlane_slope
