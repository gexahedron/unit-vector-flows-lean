module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels

/-! Compact-local C∞ passage through the actual tame graph neighborhood.
No tame form on the whole noncompact target is assumed or substituted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Y E₁ H₁ N₁ E₀ H₀ N₀ F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- All chart jets of a continuation graph pass to the physical readout on
one original window. The actual compact image determines a tame neighborhood
and a scaled base area form, rather than a global tame-target assumption. -/
theorem tame_graph_window_smooth_readback
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    (J : SmoothAlmostComplexStructure IG (R2 × M))
    (hH : ∀ p (a : TangentSpace IG p), (J p a).1 = (-a.1.2,a.1.1))
    (hT : ∀ (p : R2 × M) (a : TangentSpace I p.2), a ≠ 0 →
      0 < form.eval₂ p.2 a (J p (0,a)).2)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : R2 × M → Y} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ, Y) ∞ e)
    {P : R2 × M → N} (hP : ContMDiff IG I' ∞ P)
    {w : ℕ → R2 → R2 × M} {v : R2 → R2 × M} {V : Set R2} (hV : IsOpen V)
    {K : Set (R2 × M)} (hK : IsCompact K)
    (hwK : ∀ n, MapsTo (w n) (closedStrip ∩ V) K)
    (hvK : MapsTo v (closedStrip ∩ V) K)
    (hw : ∀ n, ContMDiffOn IR IG ∞ (w n) (closedStrip ∩ V))
    (hv : ContinuousOn v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn w v atTop (closedStrip ∩ V))
    (hEq : ∀ n, ∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (w n z)) (mfderiv IR IG (w n) z).toLinearMap)
    (htr₀ : ∀ n, ∀ z ∈ closedStrip ∩ V, z.2 = 0 →
      w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀)
    (htr₁ : ∀ n, ∀ z ∈ closedStrip ∩ V, z.2 = 1 →
      w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁)
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ w n ∘ L) complexStrip z‖ ≤ C) :
    ContMDiffOn IC I' ∞ (P ∘ v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : N) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ w n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (P ∘ v ∘ L) ⁻¹' (extChartAt I' p).source) := by
  let K' := K ∪ {w 0 (0,0)}
  have hK' : IsCompact K' := hK.union isCompact_singleton
  obtain ⟨C,hC,U,hKU,hTame⟩ :=
    exists_tame_open_neighborhood_of_confined_graph form J hH hT hK'
  let base : U := ⟨w 0 (0,0),hKU (Or.inr (mem_singleton _))⟩
  let Ω := (graphPlaneForm C hC.ne').prod form
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  let ΩU : SmoothTwoForm IG U :=
    SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  have hJU : ΩU.Tames (restrictGraphStructure J U) :=
    restrictGraphStructure_tame U (fun p hp a ha ↦ hTame p hp a ha)
  let jG₀ := Prod.map (graphBoundaryLine 0) j₀
  let jG₁ := Prod.map (graphBoundaryLine 1) j₁
  have hG₀ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jG₀ :=
    graphProductLabel_isLagrangian C hC.ne' 0 hf hj₀
  have hG₁ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₁) jG₁ :=
    graphProductLabel_isLagrangian C hC.ne' 1 hf hj₁
  have hwU (n : ℕ) : MapsTo (w n) (closedStrip ∩ V) U :=
    fun z hz ↦ hKU (Or.inl (hwK n hz))
  have hvU : MapsTo v (closedStrip ∩ V) U :=
    fun z hz ↦ hKU (Or.inl (hvK hz))
  exact open_graph_window_smooth_readback hΩ J U base hJU hG₀ hG₁
    (graphProductLabel_closed 0 hc₀) (graphProductLabel_closed 1 hc₁)
    he he' hP hV hw hv hwU hvU hval hEq
    (fun n z hz hz0 ↦ by
      rw [show range jG₀ = {q : R2 | q.2 = 0} ×ˢ range j₀ from graphProductLabel_range 0 j₀]
      exact htr₀ n z hz hz0)
    (fun n z hz hz1 ↦ by
      rw [show range jG₁ = {q : R2 | q.2 = 1} ×ˢ range j₁ from graphProductLabel_range 1 j₁]
      exact htr₁ n z hz hz1)
    hgrad

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.tame_graph_window_smooth_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.tame_graph_window_smooth_readback
