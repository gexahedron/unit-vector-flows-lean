module

public import JainFirst.Pairwise.TrineHeightCriticalClassMass
public import JainFirst.Floer.StripIndependentEnds
import all JainFirst.Unconditional.Extraction.SmallEnergy.SelectedStripComplex

/-!
# Chart-free derivative control on the original critical source

The two frozen boundary structures of a strip datum need not agree.
The existing independent-boundary estimate nevertheless gives one
threshold for all strips of that datum, on their literal complex source
balls and with their original energy density. No target-chart image
condition is needed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One actual strip datum has a chart-free boundary estimate on complex
source balls, even when its two frozen boundary structures differ. -/
theorem exists_strip_smallEnergy_complex_independent_boundaries
    {form : SmoothTwoForm I M} (hω : form.IsNondegenerate)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) 1 e) (hee : IsEmbedding e)
    {j₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    {j₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (D : StripData form) :
    ∃ δ > 0, ∃ C ≥ 0,
      ∀ (input output : HamiltonianChord D (range j₀) (range j₁))
        (u : Strip D input output) ⦃z : ℂ⦄ ⦃r : ℝ⦄,
        z ∈ complexStrip → 0 < r → r ≤ 1 / 4 →
        r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w < δ →
        r ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w) := by
  obtain ⟨δ, hδ, C, hC, hev⟩ := exists_uniform_smallEnergy_strip_independentEnds
    hω he hee (D.freezeSmooth_tames 0) (D.freezeSmooth_tames 1) hL₀ hL₁
    (P := fun _ ↦ D) (by intro _ _; simp only [StripData.freezeSmooth_endomorphism, and_self])
    (stripLower_halfChartDataConvergeWithin_const hω D _)
    (stripUpper_halfChartDataConvergeWithin_const hω D _)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨δ, hδ, 4 * C, by positivity, ?_⟩
  intro input output u z r hz hr hr4 hsmall
  let mR := (r / 2) ^ 2 +
    ∫ w in ball (Complex.equivRealProdCLM z) (r / 2) ∩ closedStrip, stripDensity D u.map w
  let mC := r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w
  have hmass : mR ≤ mC :=
    add_le_add (by nlinarith only [sq_nonneg r]) (strip_squareIntegral_le_complexBall u z r)
  have hreal := (hp input output u (z := Complex.equivRealProdCLM z) (r := r / 2)
    hz (half_pos hr) (by linarith) (hmass.trans_lt hsmall)).1
  have hnorm := norm_fderivWithin_stripComplexMap_le he u hz
  have hhalf : (r / 2) ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
      C * mR :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (sq_nonneg (r / 2))).trans hreal
  calc
    _ = 4 * ((r / 2) ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2) := by ring
    _ ≤ 4 * (C * mR) := mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num) hC)

end JainFirst.StripCompactness

namespace JainFirst.Pairwise.TrineAmbient

open Floer StripCompactness

local notation "B" => trineArcBrane
local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

/-- The chart-free estimate applies to every actual trine/equator strip,
using the fixed physical inclusion and the original source density. -/
theorem trineHeight_smallEnergy_complex_derivative (D : StripData trineProductForm) :
    ∃ δ > 0, ∃ C ≥ 0,
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) ⦃z : ℂ⦄ ⦃r : ℝ⦄,
        z ∈ complexStrip → 0 < r → r ≤ 1 / 4 →
        r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w < δ →
        r ^ 2 * ‖fderivWithin ℝ (trineSpatialInclusion ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w) := by
  have h := exists_strip_smallEnergy_complex_independent_boundaries
    ambientForm_nondegenerate (trineSpatialInclusion_isImmersion.contMDiff.of_le (by simp))
    trineSpatialInclusion_isometry.isEmbedding
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true) D
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  rw [← hL₀, ← hL₁]
  exact h

end JainFirst.Pairwise.TrineAmbient
