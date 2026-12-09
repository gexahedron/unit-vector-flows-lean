module

public import JainFirst.Unconditional.ContinuationJets.C0Smooth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGraphData

/-!
# The untranslated fixed-boundary continuation component

Whole-sequence value convergence of the original native continuation maps
implies all closed-strip physical chart jets. The actual nonautonomous
Hamiltonian and both fixed Lagrangian labels enter the graph equation. The
graph theorem derives its compact confinement and gradient bounds internally.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer ContinuationCentralSmallEnergy ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Generic

variable {E H M W E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "IG" => ModelWithCorners.prod IR I

/-- The native, untranslated central maps converge in every real-source
within-chart derivative. No gradient or global target-confinement premise
is imposed on the sequence. -/
theorem fixed_native_jets_of_locallyUniformly
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    {D : ContinuationData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ, W) ∞ e)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {v : R2 → M} (hv : ContinuousOn v closedStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A := by
  have hId : TendstoLocallyUniformlyOn (fun (_ : ℕ) (z : R2) ↦ z) id atTop closedStrip := by
    intro U hU _ _
    exact ⟨closedStrip, self_mem_nhdsWithin,
      Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hU⟩
  have hGraph : TendstoLocallyUniformlyOn
      (fun n ↦ fixedPhysicalGraph (stripMap (u n).map))
      (fixedPhysicalGraph v) atTop closedStrip := hId.prodMk hval
  have hLocal : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((continuationPhysicalGraphACS hf D).almostComplexStructureAt
          (fixedPhysicalGraph (stripMap (u n).map) z))
        (mfderiv IR IG (fixedPhysicalGraph (stripMap (u n).map)) z).toLinearMap) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 0 →
        fixedPhysicalGraph (stripMap (u n).map) z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 1 →
        fixedPhysicalGraph (stripMap (u n).map) z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁) := by
    intro A _
    apply Eventually.of_forall
    intro n
    refine ⟨fun z hz ↦ native_fixed_graph_equation hf (u n) hz.1, ?_, ?_⟩
    · intro z _ hz
      rw [← graphProductLabel_range]
      exact native_fixed_graph_lower (u n) hz
    · intro z _ hz
      rw [← graphProductLabel_range]
      exact native_fixed_graph_upper (u n) hz
  exact graph_readout_jets_of_locallyUniformly hf (continuationPhysicalGraphACS hf D)
    (physicalGraph_horizontal hf D) (physicalGraph_vertical_tame hf D)
    hj₀ hj₁ hc₀ hc₁ he he' (P := Prod.snd) contMDiff_snd
    (fun n ↦ native_fixed_graph_smooth (u n))
    (continuous_id.continuousOn.prodMk hv) hGraph hLocal

end Generic

section Compact

variable {F : Type} [Fintype F]
  {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => (F → UnitSphere)
local notation "I" => sphereProductModel F
local notation "form" => sphereProductForm F

/-- The sphere-product geometry discharges the original ambient graph
embedding, leaving only the actual two Lagrangian presentations and labels. -/
theorem compact_native_jets_of_locallyUniformly
    (hf : SmoothTwoForm.IsNondegenerate form)
    {D : ContinuationData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {v : R2 → M} (hv : ContinuousOn v closedStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A :=
  fixed_native_jets_of_locallyUniformly hf hj₀ hj₁ hc₀ hc₁
    (compactNativeGraphEmbedding_isometry F) (compactNativeGraphEmbedding_isImmersion F)
    u hv hval

end Compact

end JainFirst.Unconditional.ContinuationJets
