module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphInterior
public import JainFirst.Unconditional.ContinuationEndWindowPassage.EventualEdgeJets
public import JainFirst.StripBubbleChartJetBounds
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous

/-! Jet bounds in the interior of the original punctured endpoint window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness Pairwise.TrineAmbient ContinuationEndWindowPassage

set_option autoImplicit false

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {J : SmoothAlmostComplexStructure I M}

/-- Local uniform within-jet bounds from the actual interior equation on
this window, required only eventually. -/
theorem local_graph_interior_jet_bounds
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {u : ℕ → ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (complexStrip ∩ V))
    (hTail : ∀ᶠ n in atTop, ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
        mfderiv 𝓘(ℝ, ℂ) I (u n) z Complex.I = J (u n z)
          (mfderiv 𝓘(ℝ, ℂ) I (u n) z (1 : ℂ)))
    (v : ℂ → M) (hv : ContinuousOn v (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip ∩ V))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip ∩ V → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) complexStrip z‖ ≤ C)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) (hzV : z ∈ V)
    (p : M) (hp : v z ∈ (extChartAt I p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ w ∈ complexStrip ∩ closedBall z r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) complexStrip w‖ ≤ B := by
  let Ω : Set ℂ := {w | w.im ∈ Ioo (0 : ℝ) 1} ∩ V
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).inter hV
  have hΩS : Ω ⊆ complexStrip ∩ V := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hΩS' : Ω ⊆ complexStrip := fun _ h ↦ Ioo_subset_Icc_self h.1
  have hb (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ Ω) :
      ∃ C, ∀ n, ∀ w ∈ K, ‖fderiv ℝ (e ∘ u n) w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K hK (hKS.trans hΩS)
    refine ⟨C, fun n w hw ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.mem_nhds (hKS hw)) hΩS')] using hC n w hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hTail
  have hVT := (locallyUniformOn_nat_tail_iff N).2 (hval.mono hΩS)
  obtain ⟨hvs, hjets⟩ := local_graph_interior_jets he.isEmbedding he'
    (J := J) (fun n ↦ u (n + N)) hΩ (fun n ↦ (hu (n + N)).mono hΩS)
    (fun n ↦ hN (n + N) (by omega)) (hv.mono hΩS) hVT
    (fun Q hQ hQS ↦ (hb Q hQ hQS).imp fun C hC n ↦ hC (n + N)) p
  let O := Ω ∩ v ⁻¹' (extChartAt I p).source
  have hO : IsOpen O := (hv.mono hΩS).isOpen_inter_preimage
    hΩ (isOpen_extChartAt_source p)
  obtain ⟨R₀, hR₀, hR₀O⟩ := Metric.isOpen_iff.1 hO z ⟨⟨hz, hzV⟩, hp⟩
  let R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hQO : closedBall z R ⊆ O := (closedBall_subset_ball (half_lt_self hR₀)).trans hR₀O
  have hRO : ball z R ⊆ O := ball_subset_closedBall.trans hQO
  have hconv : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) univ)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) univ) atTop
      (univ ∩ ball z R) := by
    intro k
    apply (locallyUniformOn_nat_tail_iff N).1
    simpa only [iteratedFDerivWithin_univ] using
      ((hjets (closedBall z R) (isCompact_closedBall _ _) hQO k).mono
        (fun _ hw ↦ ball_subset_closedBall hw.2 : univ ∩ ball z R ⊆ closedBall z R)).tendstoLocallyUniformlyOn
  obtain ⟨r, hr, hbd⟩ := chart_jet_bounds_of_convergence_window isClosed_univ
    uniqueDiffOn_univ (mem_univ z) hR
    (hvs.mono (fun w hw ↦ hRO hw.2)) hp hconv
  refine ⟨min r (R / 2), lt_min hr (half_pos hR), fun k ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbd k
  refine ⟨B, hB.mono fun n hn w hw ↦ ?_⟩
  have hwR : w ∈ ball z R := closedBall_subset_ball
    ((min_le_right r (R / 2)).trans_lt (half_lt_self hR)) hw.2
  have hwΩ := (hRO hwR).1
  have hΩo : IsOpen {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
  have hset : complexStrip ∩ {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} = {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} :=
    inter_eq_right.mpr fun _ h ↦ Ioo_subset_Icc_self h
  rw [← iteratedFDerivWithin_inter (hΩo.mem_nhds hwΩ.1), hset,
    iteratedFDerivWithin_of_isOpen k hΩo hwΩ.1]
  simpa only [iteratedFDerivWithin_univ] using
    hn w ⟨mem_univ _, closedBall_subset_closedBall (min_le_left _ _) hw.2⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.local_graph_interior_jet_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.local_graph_interior_jet_bounds
