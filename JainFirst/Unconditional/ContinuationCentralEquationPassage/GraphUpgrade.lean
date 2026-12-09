module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEdgeBounds
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphInteriorBounds
import all JainFirst.StripCompactnessRescaling

/-! Same-sequence C∞ convergence on the full closed continuation graph window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {hform : form.IsNondegenerate} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "Iℂ" => 𝓘(ℝ, ℂ)
def graphStripInterior : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
local notation "Si" => graphStripInterior

/-- The exact homogeneous equations and traces hold locally eventually.
No equation is imposed on early members outside the chosen local window. -/
def LocalGraphEquations (J : SmoothAlmostComplexStructure I M) (u : ℕ → ℂ → M) (L₀ L₁ : Set M)
    (V : Set ℂ) : Prop :=
  ∀ z ∈ complexStrip ∩ V, ∃ Q : Set ℂ, IsOpen Q ∧ z ∈ Q ∧ Q ⊆ V ∧
    ∀ᶠ n in atTop,
      (∀ w ∈ Si ∩ Q,
        mfderiv Iℂ I (u n) w Complex.I = (J) (u n w)
          (mfderiv Iℂ I (u n) w (1 : ℂ))) ∧
      (∀ w ∈ complexStrip ∩ Q, w.im = 0 → u n w ∈ L₀) ∧
      (∀ w ∈ complexStrip ∩ Q, w.im = 1 → u n w ∈ L₁)

/-- Upgrade the given subsequence itself. Derivatives are taken within the
original closed strip, even when the point is on one of its branes. -/
theorem graph_window_smooth_and_jets {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁)) (hJT : form.Tames J)
    {u : ℕ → ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn Iℂ I ∞ (u n) (complexStrip ∩ V))
    (hTail : LocalGraphEquations J u (range j₀) (range j₁) V)
    {v : ℂ → M} (hv : ContinuousOn v (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip ∩ V))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip ∩ V → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) complexStrip z‖ ≤ C) :
    ContMDiffOn Iℂ I ∞ v (complexStrip ∩ V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
  have hlocal (p : M) :
      ContMDiffOn Iℂ I ∞ v ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
        ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
    obtain ⟨U, hU, hUeq⟩ := (_root_.continuousOn_iff'.1 hv) _ (isOpen_extChartAt_source (I := I) p)
    let O := V ∩ U
    have hO : IsOpen O := hV.inter hU
    have hmatch : complexStrip ∩ O = (complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source := by
      calc complexStrip ∩ O = (complexStrip ∩ V) ∩ U := by rw [inter_assoc]
        _ = U ∩ (complexStrip ∩ V) := inter_comm _ _
        _ = v ⁻¹' (extChartAt I p).source ∩ (complexStrip ∩ V) := hUeq.symm
        _ = _ := inter_comm _ _
    have hmem (z : ℂ) (hz : z ∈ complexStrip ∩ O) :
        z ∈ complexStrip ∩ V ∧ v z ∈ (extChartAt I p).source := by
      rwa [hmatch] at hz
    have hpoint (z : ℂ) (hz : z ∈ complexStrip ∩ O) :
        Tendsto (fun n ↦ (extChartAt I p ∘ u n) z) atTop (𝓝 ((extChartAt I p ∘ v) z)) :=
      ((continuousAt_extChartAt' (hmem z hz).2).tendsto).comp (hval.tendsto_at (hmem z hz).1)
    have hlocalSm : ∀ x ∈ complexStrip ∩ O, ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (extChartAt I p ∘ u n) (complexStrip ∩ ball x r) := by
      intro x hx
      obtain ⟨hxS, hxs⟩ := hmem x hx
      have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hxS hval (hv x hxS)
      rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hV.mem_nhds hxS.2))] at hjoint
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hV x hxS.2
      obtain ⟨r, hr, hr'⟩ := exists_eventual_local_smooth_chart_window (p := p) hxs
        ⟨r₀, hr₀, Eventually.of_forall fun n ↦ (hu n).mono
          (fun _ hw ↦ ⟨hw.1,hball hw.2⟩)⟩ hjoint
      exact ⟨r, hr, hr'.mono fun n hn ↦ hn.2⟩
    have hb : ∀ x ∈ complexStrip ∩ O, ∃ r > 0, ∀ k : ℕ, ∃ B,
        ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip z‖ ≤ B := by
      intro x hx
      obtain ⟨hxS, hp⟩ := hmem x hx
      obtain ⟨Q, hQ, hxQ, hQV, hQeq⟩ := hTail x hxS
      have hQS : complexStrip ∩ Q ⊆ complexStrip ∩ V := inter_subset_inter_right _ hQV
      have hgradQ (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ complexStrip ∩ Q) :=
        hgrad K hK (hKS.trans hQS)
      by_cases hx₀ : x.im = 0
      · exact local_graph_edge_jet_bounds he he' hj₀ hclosed₀ hJT hQ false (fun n ↦ (hu n).mono hQS)
          (hQeq.mono fun n hn ↦ ⟨hn.1, by simpa using hn.2.1⟩)
          v (hv.mono hQS) (hval.mono hQS) hgradQ ⟨hxS.1,hxQ⟩ (by simpa using hx₀) p hp
      by_cases hx₁ : x.im = 1
      · exact local_graph_edge_jet_bounds he he' hj₁ hclosed₁ hJT hQ true (fun n ↦ (hu n).mono hQS)
          (hQeq.mono fun n hn ↦ ⟨hn.1, by simpa using hn.2.2⟩)
          v (hv.mono hQS) (hval.mono hQS) hgradQ ⟨hxS.1,hxQ⟩ (by simpa using hx₁) p hp
      exact local_graph_interior_jet_bounds he he' hQ (fun n ↦ (hu n).mono hQS) (hQeq.mono fun n hn ↦ hn.1)
        v (hv.mono hQS) (hval.mono hQS) hgradQ
        ⟨lt_of_le_of_ne hxS.1.1 (Ne.symm hx₀), lt_of_le_of_ne hxS.1.2 hx₁⟩ hxQ p hp
    have hUD := Extraction.uniqueDiffOn_complexStrip
    have hConv := EquationPassage.convex_complexStrip'
    have hThick := EquationPassage.complexStrip_subset_closure_interior
    have hs := HigherConvergence.contDiffOn_of_local_within_jet_bounds
      isClosed_complexStrip hConv hUD hThick hO hpoint hlocalSm hb
    have hsm := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
      (contMDiffOn_iff_contDiffOn.2 hs)
      (fun z hz ↦ (extChartAt I p).map_source (hmem z hz).2)
    rw [← hmatch]
    refine ⟨hsm.congr (fun z hz ↦ ((extChartAt I p).left_inv (hmem z hz).2).symm), ?_⟩
    exact HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      isClosed_complexStrip hConv hUD hThick hO hpoint hlocalSm hb
  refine ⟨?_, fun p ↦ (hlocal p).2⟩
  intro x hx
  have hxχ := mem_extChartAt_source (I := I) (v x)
  have hnear : (complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I (v x)).source ∈ 𝓝[complexStrip ∩ V] x :=
    inter_mem self_mem_nhdsWithin ((hv x hx).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (v x)).mem_nhds hxχ))
  exact ((hlocal (v x)).1 x ⟨hx,hxχ⟩).mono_of_mem_nhdsWithin hnear

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_window_smooth_and_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.graph_window_smooth_and_jets
