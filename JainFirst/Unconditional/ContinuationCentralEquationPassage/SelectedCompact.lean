module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.PaperInterface
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGraphData
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactAllMembers

/-! Compact central-limit passage for each fixed member of the retained
continuation family. The ambient embedding is the original sphere product;
the graph readout preserves both labels and the original nonautonomous
Hamiltonian and complex structure. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 StripCompactness ContinuationData ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [Fintype E]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "X" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "hΩ" => compactAll_sphereForm_nondegenerate E

/-- On any chosen bounded window, the compact graph with its actual original
nonautonomous structure upgrades every compact-value limit to all orders. -/
theorem compact_native_continuation_window_upgrade
    (D : ContinuationData Ω)
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).IsLagrangianEmbedding I₀ j₀) (hj₁ : (hΩ).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (input output : C(ChordInterval, X)) :
    NativeContinuationWindowUpgrade (D := D) (lower := fun _ ↦ range j₀)
      (upper := fun _ ↦ range j₁) (input := input) (output := output) ι univ := by
  intro u v V A hV hA hVA hConf hvK hv hval hGrad
  exact compact_native_window_smooth_and_jets hΩ hj₀ hj₁ hc₀ hc₁ u hA hV
    (fun _ hz ↦ hVA hz.2) (isCompact_univ : IsCompact (univ : Set X))
    hConf hvK hv hval hGrad

/-- For the actual retained compact member, one positive threshold works for
every pair of fixed full chords and every sequence confined to the original
compact target. The threshold is chosen to be half the derivative-estimate
threshold, hence is also a valid threshold for that estimate. Both the
extracted limit and every other locally uniform subsequence limit obey the
original equation and all chart jets converge. -/
theorem compact_selected_central_continuation_limits
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily Pneg Ppos)
    (b : JainFirst.Analysis.HilbertParameters)
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).IsLagrangianEmbedding I₀ j₀) (hj₁ : (hΩ).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁)) :
    ∃ δ > 0, ∀ {input output : C(ChordInterval, X)}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ range j₀)
        (fun _ ↦ range j₁) input output) (Z : Finset ℂ),
      (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
        (∫ q in relativeContinuationDisk z r, continuationDensity (F.family.data b) (u n).map q) < δ) →
      CentralContinuationLimits u Z := by
  obtain ⟨δ,hδ,C,hC,hEstimate⟩ := compact_all_members_small_energy F b hj₀ hj₁ hc₀ hc₁
  refine ⟨δ / 2,half_pos hδ,?_⟩
  intro input output u Z hEn
  have hiSmooth : ContMDiff Iₛ 𝓘(ℝ, Dart E → Vec3) 1 ι :=
    (sphereProductInclusion_contMDiff (Dart E)).of_le (by simp)
  exact central_continuation_limits_of_windows hΩ
    (sphereProductInclusion_isometry (Dart E)) hiSmooth (isCompact_univ : IsCompact (univ : Set X))
    (fun _ ↦ hc₀) (fun _ ↦ hc₁) hδ hC u (fun _ ↦ mapsTo_univ _ _)
    (fun n {_ _} hz hr hrb he ↦ hEstimate (u n) hz hr hrb he)
    (compact_native_continuation_window_upgrade (F.family.data b) hj₀ hj₁ hc₀ hc₁ input output)
    Z hEn

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_continuation_window_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_continuation_window_upgrade

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_central_continuation_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_central_continuation_limits
