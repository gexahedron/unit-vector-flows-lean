module

public import JainFirst.Floer.V5.Native.Compactness2Necks
public import JainFirst.StripLevelsMatching
public import JainFirst.NativeStripLimitChords
public import JainFirst.Unconditional.CrossBlock.Compactness.Necks

/-!
# Matching chords across long necks of confined strips

Package P7 (second file) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copy of
`hamiltonianStrip_neck_chords_match_of_local_mass` (`JainFirst/NativeStripNeckMatching.lean:40`) for
zero-Hamiltonian strips with values in a compact set `K` of a target which need not be compact, with closed labels
whose carriers need not be compact.

Changes against the base proof:

* zero Hamiltonian: the moving frame is the identity, so the straightened strips `chordFlowStraightenedStrip hω (u n)`
  are replaced by the actual strips `u n`, the moved upper label `chordFlow P 0 1 ⁻¹' L₁` by `L₁`, and the
  injectivity of chords in their initial points (`chord_initial_injective`) by the constancy of zero-Hamiltonian
  chords (`Native.Gluing.chord_constant_of_zeroHamiltonian`);
* the slice and gradient controls are the confined ones (`Necks.lean`);
* the confinement lemma `whole_neck_tendsto_of_slice_width`, which needs a compact lower support, is applied to the
  compact `L₀ ∩ K` and the closed `L₁`: every lower boundary value of the strips lies in `L₀ ∩ K`, and the initial
  point of `g` lies in `K` since it is the limit of slice values in the closed set `K`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- For zero Hamiltonian, two chords with the same initial point coincide (both are constant). -/
theorem chord_eq_of_start_eq_confined {P : Floer.StripData form} {L₀ L₁ : Set M}
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {g h : Floer.HamiltonianChord P L₀ L₁}
    (hgh : g.val chordStart = h.val chordStart) : g = h :=
  Subtype.ext (ContinuousMap.ext fun r ↦ by
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hH g r,
      Native.Gluing.chord_constant_of_zeroHamiltonian P hH h r, hgh])

/-- **Confined neck matching.** Copy of `hamiltonianStrip_neck_chords_match_of_local_mass` for zero-Hamiltonian
strips with values in a compact set `K` of a target which need not be compact: uniformly small radius-two windows on
a moving interval force the left and right limiting chords to match, and every point of the whole interval converges
uniformly to their common (constant) chord. -/
theorem confined_neck_chords_match_of_local_mass
    (P : Floer.StripData form) {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K) {input output : Floer.HamiltonianChord P L₀ L₁}
    (g h : Floer.HamiltonianChord P L₀ L₁)
    (u : ℕ → Floer.Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (huK : ∀ n, range (u n).map ⊆ K)
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε)
    (hstart : Tendsto (fun n ↦ (u n).slice (a n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))))
    (hfinish : Tendsto (fun n ↦ (u n).slice (b n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart)))) :
    g = h ∧ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n), ∀ t : ChordInterval,
      dist ((u n).slice s t) (g.val chordStart) < ε := by
  let U (n : ℕ) : C(ℝ × ChordInterval, M) :=
    (⟨(u n).slice, (u n).continuous_slice⟩ : C(ℝ, C(ChordInterval, M))).uncurry
  have hUK (n : ℕ) (s : ℝ) (t : ChordInterval) : U n (s, t) ∈ K :=
    huK n ⟨(stripParameter s, t), rfl⟩
  have hgK : g.val chordStart ∈ K := by
    have hEval : Tendsto (fun f : C(ChordInterval, M) ↦ f chordStart)
        (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))) (𝓝 (g.val chordStart)) :=
      (continuous_eval_const chordStart).continuousAt.tendsto
    exact hK.isClosed.mem_of_tendsto (hEval.comp hstart)
      (Eventually.of_forall fun n ↦ hUK n (a n) chordStart)
  have hgEnd : g.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH g chordFinish]
    exact g.property.2.1
  let p : ↥((L₀ ∩ K) ∩ L₁) := ⟨g.val chordStart, ⟨g.property.1, hgK⟩, hgEnd⟩
  obtain ⟨hwidth, -⟩ := nativeStrip_locallySmallNeck_controls_confined he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hK u hH huK hA hMass
  have hread (n : ℕ) (s : ℝ) (t : ChordInterval) :
      U n (s, t) = (u n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) := by
    rw [← equivRealProdCLM_symm_eq_stripPoint]
    change (u n).map (stripParameter s, t) =
      stripMap (u n).map (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (s, (t : ℝ))))
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    change (u n).map (stripParameter s, t) = (u n).map (stripParameter s, chordParameter (t : ℝ))
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hR₀ : IsCompact (L₀ ∩ K) := hK.inter_left hC₀
  have hDisc' : IsDiscrete ((L₀ ∩ K) ∩ L₁) := hDisc.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hStart : TendstoUniformlyOn (fun n t ↦ U n (a n, t)) (fun _ ↦ (p : M)) atTop univ := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hstart ε hε] with n hn t _
    have ht := ContinuousMap.dist_apply_le_dist (f := (u n).slice (a n))
      (g := ContinuousMap.const ChordInterval (g.val chordStart)) t
    change dist (g.val chordStart) ((u n).slice (a n) t) < ε
    rw [dist_comm]
    exact ht.trans_lt hn
  have hConf := V5_1.NativeCompactness.whole_neck_tendsto_of_slice_width hR₀ hC₁ hDisc' p U a b
    (fun n s _ ↦ ⟨⟨(u n).atLower (stripParameter s), hUK n s 0⟩, (u n).atUpper (stripParameter s)⟩)
    hStart (fun d hd ↦ by
      filter_upwards [hwidth d hd] with n hn s hs t
      rw [hread n s t, hread n s 0]
      simpa using hn s hs (t : ℝ) t.property)
  refine ⟨chord_eq_of_start_eq_confined hH ?_, hConf⟩
  have hG : Tendsto (fun n ↦ (u n).slice (b n) (0 : ChordInterval)) atTop (𝓝 (g.val chordStart)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hab, hConf ε hε] with n hn hclose
    exact hclose (b n) (right_mem_Icc.2 hn) 0
  have hEval : Tendsto (fun f : C(ChordInterval, M) ↦ f 0)
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart))) (𝓝 (h.val chordStart)) :=
    (continuous_eval_const (0 : ChordInterval)).continuousAt.tendsto
  have hH' : Tendsto (fun n ↦ (u n).slice (b n) (0 : ChordInterval)) atTop (𝓝 (h.val chordStart)) :=
    hEval.comp hfinish
  exact tendsto_nhds_unique hG hH'

end JainFirst.Unconditional.CrossBlock.Confined
