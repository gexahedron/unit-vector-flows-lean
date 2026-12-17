module

public import JainFirst.HamiltonianStripNoNeck
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! # Matching genuine Hamiltonian chords across long native necks -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (P : StripData form) {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord P L₀ L₁}

/-- Uniformly small native radius-two windows on a moving interval force
the actual left and right limiting chords to match. In the exact moving frame
every point of the entire interval converges uniformly to their initial point. -/
theorem hamiltonianStrip_neck_chords_match_of_local_mass
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    (g h : HamiltonianChord P L₀ L₁)
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε)
    (hstart : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (a n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))))
    (hfinish : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (b n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart)))) :
    g = h ∧ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n), ∀ t : ChordInterval,
      dist ((chordFlowStraightenedStrip hω (u n)).slice s t) (g.val chordStart) < ε := by
  let v (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let U (n : ℕ) : C(ℝ × ChordInterval, M) :=
    (⟨(v n).slice, (v n).continuous_slice⟩ : C(ℝ, C(ChordInterval, M))).uncurry
  have hgEnd : chordFlow P 0 1 (g.val chordStart) ∈ L₁ := by
    rw [chord_eq_flow P hω.isNondegenerate g chordFinish]
    exact g.property.2.1
  let p : ↥(L₀ ∩ chordFlow P 0 1 ⁻¹' L₁) := ⟨g.val chordStart, g.property.1, hgEnd⟩
  have hL₁' : chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range P hω j₁]
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hA' (n : ℕ) : (v n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hMass' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (v n).complexDensity z) < ε := by
    simpa only [v, chordFlowStraightenedStrip_complexDensity] using hMass
  obtain ⟨hwidth, -⟩ := nativeStrip_locallySmallNeck_controls he he' hω hj₀ hj₁'
    hL₀ hL₁' v (fun _ _ ↦ rfl) hA' hMass'
  have hread (n : ℕ) (s : ℝ) (t : ChordInterval) :
      U n (s, t) = (v n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) := by
    rw [← equivRealProdCLM_symm_eq_stripPoint]
    change (v n).map (stripParameter s, t) =
      stripMap (v n).map (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (s, (t : ℝ))))
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    change (v n).map (stripParameter s, t) = (v n).map (stripParameter s, chordParameter (t : ℝ))
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hR₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hR₁ : IsClosed (chordFlow P 0 1 ⁻¹' L₁) :=
    hL₁' ▸ (isCompact_range hj₁'.isEmbedding.continuous).isClosed
  have hStart : TendstoUniformlyOn (fun n t ↦ U n (a n, t)) (fun _ ↦ (p : M)) atTop univ := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hstart ε hε] with n hn t _
    have ht := ContinuousMap.dist_apply_le_dist (f := (v n).slice (a n))
      (g := ContinuousMap.const ChordInterval (g.val chordStart)) t
    change dist (g.val chordStart) ((v n).slice (a n) t) < ε
    rw [dist_comm]
    exact ht.trans_lt hn
  have hConf := V5_1.NativeCompactness.whole_neck_tendsto_of_slice_width hR₀ hR₁ hDisc p U a b
    (fun n s _ ↦ ⟨(v n).atLower (stripParameter s), (v n).atUpper (stripParameter s)⟩)
    hStart (fun d hd ↦ by
      filter_upwards [hwidth d hd] with n hn s hs t
      rw [hread n s t, hread n s 0]
      simpa using hn s hs (t : ℝ) t.property)
  refine ⟨chord_initial_injective P hω.isNondegenerate ?_, hConf⟩
  have hG : Tendsto (fun n ↦ (v n).slice (b n) (0 : ChordInterval)) atTop (𝓝 (g.val chordStart)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hab, hConf ε hε] with n hn hclose
    exact hclose (b n) (right_mem_Icc.2 hn) 0
  have hEval : Tendsto (fun f : C(ChordInterval, M) ↦ f 0)
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart))) (𝓝 (h.val chordStart)) :=
    (continuous_eval_const (0 : ChordInterval)).continuousAt.tendsto
  have hH : Tendsto (fun n ↦ (v n).slice (b n) (0 : ChordInterval)) atTop (𝓝 (h.val chordStart)) :=
    hEval.comp hfinish
  exact tendsto_nhds_unique hG hH

end JainFirst.Floer.V4
