module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedCompact
import all JainFirst.StripCompactnessRescaling

/-! A bounded-energy native sequence has an actual smooth central level
on one subsequence. The fixed-member central-limit theorem applies after
finite concentration selection; afterwards all disc statements, the
equation, the labels and jets hold along the same composed subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 StripCompactness ContinuationData ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Generic

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The chosen central level on the original sequence. Every integral uses
the original continuation density and every jet uses the original real
closed source, including the boundary tracks. -/
def BoundedCentralContinuationLevel
    (u : ℕ → ContinuationStrip D lower upper input output) (δ B : ℝ) : Prop :=
  ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : R2 → M),
    let V : Set R2 := (physicalPunctures Z : Set R2)ᶜ
    let S := closedStrip ∩ V
    StrictMono σ ∧ (↑Z : Set ℂ) ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ B ∧
    (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) ∧
    (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) < δ) ∧
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) v atTop S ∧
    ContMDiffOn IR I ∞ v S ∧
    (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap) ∧
    (∀ z ∈ S, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
    (∀ z ∈ S, z.2 = 1 → v z ∈ upper (stripParameter z.1)) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u (σ n)).map) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
      (S ∩ v ⁻¹' (extChartAt I p).source)

/-- Run the checked fixed-member central-limit theorem at its preselected
threshold on the extracted finite-concentration subsequence. Taking the
central-limit subsequence preserves both sides of the concentration statement. -/
theorem bounded_central_continuation_level
    (u : ℕ → ContinuationStrip D lower upper input output)
    {δ B : ℝ} (hδ : 0 < δ) (hB : ∀ n, (u n).energy ≤ B)
    (hLimit : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Z : Finset ℂ,
      (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
        (∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) < δ) →
      CentralContinuationLimits (fun n ↦ u (σ n)) Z) :
    BoundedCentralContinuationLevel u δ B := by
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ := continuation_finite_paper_disk_selection u hδ hB
  have hc := hLimit σ hσ Z hSmall
  unfold CentralContinuationLimits at hc
  obtain ⟨⟨τ,v,hτ,hval⟩,hUpgrade⟩ := hc
  refine ⟨σ ∘ τ,Z,v,hσ.comp hτ,hZS,hCard,?_,?_,hval,hUpgrade τ v hτ hval⟩
  · intro z hz r hr
    exact hτ.tendsto_atTop.eventually (hConc z hz r hr)
  · intro z hz
    obtain ⟨r,hr,hMass⟩ := hSmall z hz
    exact ⟨r,hr,hτ.tendsto_atTop.eventually hMass⟩

end Generic

section Compact

variable {E : Type} [Fintype E]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => compactAll_sphereForm_nondegenerate E

/-- Bounded native continuation energy alone supplies each actual retained
compact member's finite-concentration central level, at the same positive
threshold as its selected paper theorem. -/
theorem compact_selected_bounded_central_continuation_level
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily Pneg Ppos)
    (b : JainFirst.Analysis.HilbertParameters)
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).IsLagrangianEmbedding I₀ j₀) (hj₁ : (hΩ).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁)) :
    ∃ δ > 0, ∀ {input output : C(ChordInterval, X)}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ range j₀)
        (fun _ ↦ range j₁) input output) {B : ℝ},
      (∀ n, (u n).energy ≤ B) → BoundedCentralContinuationLevel u δ B := by
  obtain ⟨δ,hδ,h⟩ := compact_selected_central_continuation_limits F b hj₀ hj₁ hc₀ hc₁
  refine ⟨δ,hδ,fun u _ hB ↦ bounded_central_continuation_level u hδ hB ?_⟩
  exact fun σ _ Z hSmall ↦ h (fun n ↦ u (σ n)) Z hSmall

end Compact

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.bounded_central_continuation_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.bounded_central_continuation_level

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_bounded_central_continuation_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_bounded_central_continuation_level
