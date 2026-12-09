module

public import JainFirst.Unconditional.ContinuationJets.EndpointEquation
public import JainFirst.Unconditional.ContinuationJets.C0Smooth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEmbedding

/-!
# Every endpoint chart derivative of the same continuation recovery

Whole-sequence value convergence is upgraded using the original autonomous
equation only on compact windows that have actually entered the endpoint
collar. The positive and negative wrappers expose exactly the prescribed
physical shifts. No autonomous native strip is assigned to a shifted
continuation map.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer ContinuationCentralSmallEnergy ContinuationCentralEquationPassage
  ContinuationEndWindowPassage ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

variable {E H M Amb F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Ig" => ModelWithCorners.prod Ib I

/-- Compact endpoint equations and the whole-sequence physical value
limit give all chart jets on the original closed strip. Gradient bounds,
higher derivatives and confinement are derived by the analytic core. -/
theorem endpoint_jets_of_locallyUniformly
    (hf : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {i : M → Amb} (hi : Isometry i) (hi' : IsImmersion I 𝓘(ℝ, Amb) ∞ i)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop,
      ∀ z ∈ Q, z.1 + a n ∈ exactEndpointLocus D P lower upper (range j₀) (range j₁))
    {v : R2 → M} (hv : ContinuousOn v closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map)) v atTop closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A := by
  have hId : TendstoLocallyUniformlyOn (fun (_ : ℕ) (z : R2) ↦ z) id atTop closedStrip := by
    intro U hU _ _
    exact ⟨closedStrip, self_mem_nhdsWithin,
      Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hU⟩
  have hGraph : TendstoLocallyUniformlyOn
      (fun n ↦ fixedPhysicalGraph (stripMap (compactStripShift (a n) (u n).map)))
      (fixedPhysicalGraph v) atTop closedStrip := hId.prodMk hval
  exact graph_readout_jets_of_locallyUniformly hf
    (continuationPhysicalGraphACS hf (ContinuationData.ofStripData P))
    (physicalGraph_horizontal hf (ContinuationData.ofStripData P))
    (physicalGraph_vertical_tame hf (ContinuationData.ofStripData P))
    hj₀ hj₁ hc₀ hc₁ (isometry_id.prodMap hi) (source_graph_embedding_isImmersion hi')
    (P := Prod.snd) contMDiff_snd
    (fun n ↦ shifted_endpoint_graph_smooth (u n) (a n))
    (continuous_id.continuousOn.prodMk hv) hGraph
    (shifted_endpoint_graph_local_equation hf u a hExact)

/-- At the negative end the derivative conclusion uses the original
physical evaluation at `z - (R,0)`, along the complete supplied sequence. -/
theorem negative_endpoint_jets
    (hf : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {i : M → Amb} (hi : Isometry i) (hi' : IsImmersion I 𝓘(ℝ, Amb) ∞ i)
    (hcol : NegativeExactCollar D lower upper P (range j₀) (range j₁))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → M} (hv : ContinuousOn v closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) v atTop closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ fun z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A := by
  have hmap (n : ℕ) : stripMap (compactStripShift (-length n) (u n).map) =
      fun z ↦ stripMap (u n).map (z - (length n, (0 : ℝ))) := by
    funext z
    rw [stripMap_compactStripShift]
    congr 1
    ext <;> simp [sub_eq_add_neg]
  have hval' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (-length n) (u n).map)) v atTop closedStrip := by
    simpa only [hmap] using hval
  simpa only [hmap] using endpoint_jets_of_locallyUniformly hf hj₀ hj₁ hc₀ hc₁ hi hi'
    u (fun n ↦ -length n) (negative_exact_endpoint_windows hcol length hLength) hv hval'

/-- At the positive end the derivative conclusion uses the original
physical evaluation at `z + (R,0)`, along the complete supplied sequence. -/
theorem positive_endpoint_jets
    (hf : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {i : M → Amb} (hi : Isometry i) (hi' : IsImmersion I 𝓘(ℝ, Amb) ∞ i)
    (hcol : PositiveExactCollar D lower upper P (range j₀) (range j₁))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → M} (hv : ContinuousOn v closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) v atTop closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ fun z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A := by
  have hmap (n : ℕ) : stripMap (compactStripShift (length n) (u n).map) =
      fun z ↦ stripMap (u n).map (z + (length n, (0 : ℝ))) := by
    funext z
    rw [stripMap_compactStripShift]
    congr 1
    ext <;> simp
  have hval' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (length n) (u n).map)) v atTop closedStrip := by
    simpa only [hmap] using hval
  simpa only [hmap] using endpoint_jets_of_locallyUniformly hf hj₀ hj₁ hc₀ hc₁ hi hi'
    u length (positive_exact_endpoint_windows hcol length hLength) hv hval'

end JainFirst.Unconditional.ContinuationJets
