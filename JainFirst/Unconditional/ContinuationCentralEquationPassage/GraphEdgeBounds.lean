module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEdge
public import JainFirst.Unconditional.EquationPassage.Straightened
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Boundary jet bounds transferred back to the physical source window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness Pairwise.TrineAmbient ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M W F H' N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Compact-local bounds on the actual closed graph, including its edge. -/
theorem local_graph_edge_jet_bounds
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j)) (hJT : form.Tames J)
    {u : ℕ → ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (upper : Bool)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (complexStrip ∩ V))
    (hTail : ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
        mfderiv 𝓘(ℝ, ℂ) I (u n) z Complex.I = J (u n z)
          (mfderiv 𝓘(ℝ, ℂ) I (u n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ V, z.im = (if upper then 1 else 0) → u n z ∈ range j))
    (v : ℂ → M) (hv : ContinuousOn v (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip ∩ V))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip ∩ V → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) complexStrip z‖ ≤ C)
    {z : ℂ} (hz : z ∈ complexStrip ∩ V) (hzEdge : z.im = if upper then 1 else 0)
    (p : M) (hp : v z ∈ (extChartAt I p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ w ∈ complexStrip ∩ closedBall z r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip w‖ ≤ B := by
  let g := boundaryAffine upper 0 1
  let x := g z
  have hgi (w : ℂ) : boundaryAffine upper 0 1 (boundaryAffine upper 0 1 w) = w :=
    profile_edge_involutive upper w
  have hg := profile_edge_contDiff upper
  have hx₀ : x.im = 0 := by
    dsimp [x, g]
    rw [profile_edge_im, hzEdge]
    cases upper <;> simp
  have hxS : g x ∈ complexStrip ∩ V := by simpa only [x, g, hgi] using hz
  have hxHP : x ∈ boundaryHalfPlane := by change 0 ≤ x.im; rw [hx₀]
  let Ω : Set ℂ := {w | w.im < 1 / 2} ∩ g ⁻¹' V
  have hΩ : IsOpen Ω := (isOpen_lt continuous_im continuous_const).inter
    (hV.preimage hg.continuous)
  have hxΩ : x ∈ Ω := ⟨by change x.im < 1 / 2; rw [hx₀]; norm_num, hxS.2⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip ∩ V) := by
    intro w hw
    refine ⟨?_, hw.2.2⟩
    change (g w).im ∈ Icc (0 : ℝ) 1
    rw [profile_edge_im]
    have h₀ : 0 ≤ w.im := hw.1
    have h₁ : w.im < 1 / 2 := hw.2.1
    cases upper <;> constructor <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hve : ContinuousOn (v ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale : TendstoLocallyUniformlyOn (fun n ↦ u n ∘ g)
      (v ∘ g) atTop (boundaryHalfPlane ∩ Ω) :=
    hval.comp g hm hg.continuous.continuousOn
  have htn : ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
        mfderiv 𝓘(ℝ, ℂ) I (u n) z Complex.I = J (u n z)
          (mfderiv 𝓘(ℝ, ℂ) I (u n) z (1 : ℂ))) ∧
      (∀ z ∈ Ω, z.im = 0 → u n (g z) ∈ range j) := by
    filter_upwards [hTail] with n hn
    refine ⟨hn.1, fun w hw hw0 ↦ ?_⟩
    exact hn.2 (g w) (hm ⟨hw0.ge, hw⟩) (by
      rw [profile_edge_im, hw0]
      cases upper <;> simp)
  obtain ⟨r, hr, hvs, hjets⟩ := graph_eventual_edge he.isEmbedding he' hL hClosed hJT
    upper hΩ hV hm hxΩ hx₀ p (by simpa only [Function.comp_def, x, g, hgi z] using hp)
    hu htn hgrad hve (he.uniformContinuous.comp_tendstoLocallyUniformlyOn hvale)
  have hbd := chart_jet_bounds_of_convergence_window
      (isClosed_le continuous_const continuous_im) (uniqueDiffOn_setOfPred_le_im 0)
      hxHP hr hvs (by simpa only [Function.comp_def, x, g, hgi z] using hp) hjets
  have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    (S := boundaryHalfPlane ∩ Ω)
    ⟨hxHP, hxΩ⟩ hvale (hve x ⟨hxHP, hxΩ⟩)
  rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds hxΩ))] at hjoint
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hsm : ∃ R > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n ∘ g)
        (boundaryHalfPlane ∩ ball x R) :=
    ⟨r₀, hr₀, Eventually.of_forall fun n ↦
      (hu n).comp hg.contMDiff.contMDiffOn
        (fun w hw ↦ hm ⟨hw.1, hr₀Ω hw.2⟩)⟩
  obtain ⟨R, hR, hChart⟩ := exists_eventual_local_smooth_chart_window
    (p := p) (by simpa only [Function.comp_def, x, g, hgi z] using hp) hsm hjoint
  have hTransport := HigherConvergence.exists_local_jets_comp_source
    JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip isClosed_complexStrip
    (uniqueDiffOn_setOfPred_le_im 0)
    isOpen_univ (mem_univ z) hg.contDiffOn rfl (profile_edge_maps upper)
    ⟨R, hR, hChart.mono fun _ hn ↦ hn.2⟩ hbd
  simpa only [Function.comp_def, g, hgi] using hTransport
end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.local_graph_edge_jet_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.local_graph_edge_jet_bounds
