module

public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection
public import JainFirst.Pairwise.MixedStageCobordismDiscClassDifference
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
public import Mathlib.Topology.Homotopy.Product

/-!
# The actual total signed Maslov class of the zero-H cobordism

The two literal embedded boundary carriers supply their determinant rays
in one ambient complex tangent line. This gives a closed signed class
character, not just the separately projected trace contribution.
-/

public noncomputable section

open Bundle CategoryTheory Function Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "AmbientTop" => TopCat.of Target
local notation "Fibre" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "DetCore" => mixedStageCobordismRelativeDeterminantCore D

section Actual

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (p₀ : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
    (sphereProductModel D)) ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere)))
  (p₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local notation "Lower" => cobordismFixedBoundaryLower profile (range p₀)
local notation "Upper" => cobordismFixedBoundaryUpper hR (range p₁)
local notation "Labels" => stripLabels Lower Upper
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The selected smooth lower planar/compact brane and the literal upper
trace/remaining brane supply the full native determinant sections, with
their exact original analytic tangent images on every carrier point. -/
theorem exists_mixedStageCobordismRelativeNativeSections
    (hClosed₀ : IsClosed (range p₀)) (hClosed₁ : IsClosed (range p₁))
    (hLag₀ : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (p₀ : N₀ → (Pair × Rest)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (p₁ : N₁ → Rest)) :
    let j₀ := cobordismFixedBoundaryLowerEmbedding hprofile p₀
    let j₁ := cobordismFixedBoundaryUpperEmbedding hR p₁
    ∃ C : MixedStageCobordismRelativeSections D Labels,
      (∀ x (hx : j₀ x ∈ Lower), C.plane false ⟨j₀ x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent D j₀ x) ∧
      (∀ x (hx : j₁ x ∈ Upper), C.plane true ⟨j₁ x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent D j₁ x) := by
  intro j₀ j₁
  obtain ⟨s₀, hc₀, hr₀⟩ := exists_mixedStageCobordismRelativeLowerDeterminantSection D hprofile p₀ hClosed₀ hLag₀
  obtain ⟨s₁, hc₁, hr₁⟩ := exists_mixedStageCobordismRelativeUpperDeterminantSection D hR p₁ hClosed₁ hLag₁
  have hp₀ (p : Lower) : p.val ∈ range j₀ := (cobordismFixedBoundaryLowerEmbedding_range hprofile p₀).symm ▸ p.property
  have hp₁ (p : Upper) : p.val ∈ range j₁ := (cobordismFixedBoundaryUpperEmbedding_range hR p₁).symm ▸ p.property
  let A (b : Bool) : Labels b → Submodule ℝ Fibre := match b with
    | false => fun p ↦ mixedStageCobordismRelativeEmbeddedTangent D j₀ (hp₀ p).choose
    | true => fun p ↦ mixedStageCobordismRelativeEmbeddedTangent D j₁ (hp₁ p).choose
  have hA (b : Bool) (x : Labels b) : IsComplexRealForm (A b x) := by
    cases b
    · exact mixedStageCobordismRelativeLowerEmbeddedTangent_isRealForm D hprofile p₀ hLag₀ (hp₀ x).choose
    · exact mixedStageCobordismRelativeUpperEmbeddedTangent_isRealForm D hR p₁ hLag₁ (hp₁ x).choose
  let val (b : Bool) : ∀ p : Target, (mixedStageCobordismRelativeDeterminantCore D).Fiber p := match b with
    | false => s₀
    | true => s₁
  have hval (b : Bool) : Continuous (fun p ↦ (⟨p, val b p⟩ : (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)) := by
    cases b
    · exact hc₀
    · exact hc₁
  have hRays (b : Bool) (p : Labels b) : val b p.val ∈
      determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (hA b p) := by
    cases b
    · let q := (hp₀ p).choose
      change (s₀ p.val : ℂ) ∈ determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
        (mixedStageCobordismRelativeLowerEmbeddedTangent_isRealForm D hprofile p₀ hLag₀ q)
      exact (hp₀ p).choose_spec ▸ hr₀ q
    · let q := (hp₁ p).choose
      change (s₁ p.val : ℂ) ∈ determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
        (mixedStageCobordismRelativeUpperEmbeddedTangent_isRealForm D hR p₁ hLag₁ q)
      exact (hp₁ p).choose_spec ▸ hr₁ q
  refine ⟨⟨A,hA,val,hval,hRays⟩, ?_, ?_⟩
  · intro x hx
    apply congrArg (mixedStageCobordismRelativeEmbeddedTangent D j₀)
    exact j₀.isSmoothEmbedding.isEmbedding.injective (hp₀ ⟨j₀ x, hx⟩).choose_spec
  · intro x hx
    apply congrArg (mixedStageCobordismRelativeEmbeddedTangent D j₁)
    exact j₁.isSmoothEmbedding.isEmbedding.injective (hp₁ ⟨j₁ x, hx⟩).choose_spec

end Actual

end JainFirst.Pairwise
