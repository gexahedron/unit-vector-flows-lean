module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedBoundary
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.GraphNativeStripConcentration

/-! The compact fixed-brane estimate for the actual retained member of the
continuation family, with its preserved boundary structures. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 StripCompactness ContinuationData ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "X" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
theorem sphereForm_nondegenerate (E : Type) [Fintype E] :
    SmoothTwoForm.IsNondegenerate (sphereProductForm (Dart E)) :=
  (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

/-- The original compact continuation family has a single small-energy
bound for every strip of this fixed member, on the entire closed strip. -/
theorem compact_member_small_energy
    {Pneg Ppos : StripData σ} (F : CompactContinuationFamily Pneg Ppos)
    (b : JainFirst.Analysis.HilbertParameters)
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (sphereForm_nondegenerate E).IsLagrangianEmbedding I₀ j₀) (hj₁ : (sphereForm_nondegenerate E).IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {J₀ J₁ : SmoothAlmostComplexStructure Iₛ X}
    (hJ₀neg : ∀ x, Pneg.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hJ₀pos : ∀ x, Ppos.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hJ₁neg : ∀ x, Pneg.complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x)
    (hJ₁pos : ∀ x, Ppos.complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {input output : C(ChordInterval, X)}
      (u : ContinuationStrip (F.family.data b) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output),
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity (F.family.data b) u.map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity (F.family.data b) u.map q) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := fixed_boundary_global_gradient_of_exact_tails (sphereForm_nondegenerate E)
    ((sphereProductInclusion_contMDiff (Dart E)).of_le (by simp))
    (sphereProductInclusion_isometry (Dart E)).isEmbedding hj₀ hj₁ hclosed₀ hclosed₁
    (isCompact_univ : IsCompact (univ : Set X))
    (F.family.exact_negative b) (F.family.exact_positive b)
    (F.lower_boundary_preserved J₀ hJ₀neg hJ₀pos b)
    (F.upper_boundary_preserved J₁ hJ₁neg hJ₁pos b)
  exact ⟨δ, hδ, C, hC, fun u ↦ h u (mapsTo_univ _ _)⟩

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.compact_member_small_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.compact_member_small_energy
