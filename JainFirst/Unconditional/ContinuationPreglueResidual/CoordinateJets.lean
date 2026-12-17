module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
public import JainFirst.Unconditional.ContinuationBreakingFrames.EndJets
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactFirstJetComposition
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-!
# End jets in the exact retained chord-flow chart

The original end-jet theorem describes the full, possibly nonconstant,
Hamiltonian chord.  The continuation preglue uses a prescribed time-dependent
inverse flow and a prescribed chart at the start of that chord.  This file
transfers the original quantitative rate to those exact coordinates.

A smooth cutoff extends the coordinate readout near the compact graph of the
whole chord.  Relative first-jet composition retains the transverse derivative
of the chord.  The extended readout agrees with the literal coordinates on a
neighborhood of every sufficiently late tail point, including both closed
edges.  Thus its derivative is the true coordinate derivative.  No chart,
flow, chord, strip or exponential rate is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

variable {E H M A V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M}

/-- Orders zero and one of the original full-chord readout theorem give
the actual relative first jet, at exactly the same rate. -/
theorem ambient_relativeFirstJet_of_endJets
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output γ : C(ChordInterval, M)}
    (u : ContinuationStrip K lower upper input output)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ (γ ∘ chordParameter) Width)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    {out : Bool} {rate : ℝ} (hJets : ContinuationEndJetsAt u out γ rate) :
    ∃ B > (0 : ℝ), ∀ᶠ s in Tail out, ∀ t ∈ Width,
      ‖i (stripMap u.map (s,t)) - i (γ (chordParameter t))‖ +
        ‖fderivWithin ℝ (i ∘ stripMap u.map) closedStrip (s,t) -
          fderivWithin ℝ (fun z : Point ↦ i (γ (chordParameter z.2)))
            closedStrip (s,t)‖ ≤ B * Real.exp (-rate * |s|) := by
  obtain ⟨B₀, R₀, hB₀, _, h₀⟩ := hJets.1 i hi 0
  obtain ⟨B₁, R₁, hB₁, _, h₁⟩ := hJets.1 i hi 1
  have hu : ContDiffOn ℝ ∞ (i ∘ stripMap u.map) closedStrip :=
    (hi.comp_contMDiffOn u.smooth).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : Point ↦ i (γ (chordParameter z.2)))
      closedStrip :=
    ((hi.comp_contMDiffOn hγ).contDiffOn).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz)
  have hbound (s t : ℝ) (ht : t ∈ Width)
      (hs₀ : if out then s ≤ -R₀ else R₀ ≤ s)
      (hs₁ : if out then s ≤ -R₁ else R₁ ≤ s) :
      ‖i (stripMap u.map (s,t)) - i (γ (chordParameter t))‖ +
        ‖fderivWithin ℝ (i ∘ stripMap u.map) closedStrip (s,t) -
          fderivWithin ℝ (fun z : Point ↦ i (γ (chordParameter z.2)))
            closedStrip (s,t)‖ ≤ (1 + B₀ + B₁) * Real.exp (-rate * |s|) := by
    have hv₀ := h₀ s t ht hs₀
    rw [norm_iteratedFDerivWithin_zero] at hv₀
    have hv₁ := h₁ s t ht hs₁
    have hsub :
        fderivWithin ℝ (fun z : Point ↦ i (stripMap u.map z) -
          i (γ (chordParameter z.2))) closedStrip (s,t) =
        fderivWithin ℝ (i ∘ stripMap u.map) closedStrip (s,t) -
          fderivWithin ℝ (fun z : Point ↦ i (γ (chordParameter z.2)))
            closedStrip (s,t) :=
      ((hu.differentiableOn (by simp) (s,t) ht).hasFDerivWithinAt.sub
        (hv.differentiableOn (by simp) (s,t) ht).hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_closedStrip' (s,t) ht)
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip' (s,t) ht), hsub] at hv₁
    calc
      _ ≤ B₀ * Real.exp (-rate * |s|) + B₁ * Real.exp (-rate * |s|) := add_le_add hv₀ hv₁
      _ ≤ (1 + B₀ + B₁) * Real.exp (-rate * |s|) := by nlinarith [Real.exp_pos (-rate * |s|)]
  refine ⟨1 + B₀ + B₁, by positivity, ?_⟩
  cases out
  · filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop R₁] with s hs₀ hs₁ t ht
    exact hbound s t ht hs₀ hs₁
  · filter_upwards [eventually_le_atBot (-R₀), eventually_le_atBot (-R₁)] with s hs₀ hs₁ t ht
    exact hbound s t ht hs₀ hs₁

/-- A global smooth ambient readout agrees locally with the exact original
time-dependent chart along the complete chord graph. -/
theorem exists_smooth_originalCoordinateReadout [I.Boundaryless]
    {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ (γ ∘ chordParameter) Width) :
    ∃ (g : ℝ × A → V) (U : Set (ℝ × A)), ContDiff ℝ ∞ g ∧ IsOpen U ∧
      (∀ t ∈ Width, (t, i (γ (chordParameter t))) ∈ U) ∧
      (∀ t (m : M), (t, i m) ∈ U →
        C.back t m ∈ C.chart.source ∧ g (t, i m) = C.chart (C.back t m)) ∧
      (∀ t ∈ Width, g (t, i (γ (chordParameter t))) = 0) := by
  let _ : Nonempty M := ⟨γ chordStart⟩
  obtain ⟨W, hW, hiW, _, r, hr, hri⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let b : ℝ × A → M := fun p ↦ C.back p.1 (r p.2)
  have hb : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞ b (univ ×ˢ W) := by
    have ht : ContMDiffOn 𝓘(ℝ, ℝ × A) 𝓘(ℝ) ∞
        (fun p : ℝ × A ↦ p.1) (univ ×ˢ W) :=
      contDiff_fst.contMDiff.contMDiffOn
    have hrp : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞
        (fun p : ℝ × A ↦ r p.2) (univ ×ˢ W) :=
      hr.comp contDiff_snd.contMDiff.contMDiffOn
        (fun (p : ℝ × A) (hp : p ∈ (univ ×ˢ W)) ↦ hp.2)
    exact C.back_smooth.comp_contMDiffOn (ht.prodMk hrp)
  let O : Set (ℝ × A) := (univ ×ˢ W) ∩ b ⁻¹' C.chart.source
  have hO : IsOpen O := hb.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod hW) C.chart.open_source
  let f : ℝ × A → V := C.chart ∘ b
  have hf : ContDiffOn ℝ ∞ f O :=
    (C.chart.contMDiffOn.comp (hb.mono inter_subset_left) inter_subset_right).contDiffOn
  let a : ℝ → ℝ × A := fun t ↦ (t, i (γ (chordParameter t)))
  have ha : ContDiffOn ℝ ∞ a Width :=
    contDiffOn_id.prodMk (i.contMDiff.comp_contMDiffOn hγ).contDiffOn
  let Kc : Set (ℝ × A) := a '' Width
  have hKc : IsCompact Kc := isCompact_Icc.image_of_continuousOn ha.continuousOn
  have hback (t : ℝ) (ht : t ∈ Width) : C.back t (γ (chordParameter t)) = γ chordStart := by
    have hpar : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    simpa only [hpar] using C.back_chord (chordParameter t)
  have hKcO : Kc ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨mem_univ _, hiW (mem_range_self _)⟩, ?_⟩
    change C.back t (r (i (γ (chordParameter t)))) ∈ C.chart.source
    rw [hri, hback t ht]
    exact C.center_mem
  obtain ⟨χ, hχ, _, hχone, _, hχO⟩ :=
    hKc.exists_contDiff_cutoff_eventuallyEq_one hO hKcO
  let g : ℝ × A → V := fun p ↦ χ p • f p
  have hg : ContDiff ℝ ∞ g :=
    hf.contDiff_smul_of_tsupport_subset hO hχ.contDiffOn hχO
  let U : Set (ℝ × A) := O ∩ interior {p | χ p = 1}
  have hU : IsOpen U := hO.inter isOpen_interior
  have hKU : Kc ⊆ U := by
    intro p hp
    exact ⟨hKcO hp, mem_interior_iff_mem_nhds.mpr (hχone p hp)⟩
  have hread (t : ℝ) (m : M) (hp : (t, i m) ∈ U) :
      C.back t m ∈ C.chart.source ∧ g (t, i m) = C.chart (C.back t m) := by
    have hχp : χ (t, i m) = 1 := interior_subset hp.2
    have hsrc := hp.1.2
    change C.back t (r (i m)) ∈ C.chart.source at hsrc
    rw [hri] at hsrc
    refine ⟨hsrc, ?_⟩
    change χ (t, i m) • C.chart (C.back t (r (i m))) = _
    rw [hχp, one_smul, hri]
  refine ⟨g, U, hg, hU, fun t ht ↦ hKU ⟨t, ht, rfl⟩, hread, ?_⟩
  intro t ht
  rw [(hread t _ (hKU ⟨t, ht, rfl⟩)).2, hback t ht, C.center_zero]

/-- The original ambient end jets imply the same rate for the exact
straightened chart, including its genuine closed-strip first derivative. -/
theorem coordinate_endJets [I.Boundaryless]
    {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ (γ ∘ chordParameter) Width)
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip K lower upper input output)
    {out : Bool} {rate : ℝ} (hrate : 0 < rate) (hJets : ContinuationEndJetsAt u out γ rate) :
    ∃ B > (0 : ℝ), ∀ᶠ s in Tail out, ∀ t ∈ Width,
      C.straight u.map (s,t) ∈ C.chart.source ∧
      ‖C.chart (C.straight u.map (s,t))‖ +
        ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s,t)‖ ≤
          B * Real.exp (-rate * |s|) := by
  obtain ⟨g, O, hg, hO, haO, hread, hzero⟩ :=
    exists_smooth_originalCoordinateReadout C i hγ
  let v : Point → A := i ∘ stripMap u.map
  let q : ℝ → A := fun t ↦ i (γ (chordParameter t))
  let U : Point → ℝ × A := fun z ↦ (z.2, v z)
  let a : ℝ → ℝ × A := fun t ↦ (t, q t)
  have hv : ContDiffOn ℝ ∞ v closedStrip := (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hq : ContDiffOn ℝ ∞ q Width := (i.contMDiff.comp_contMDiffOn hγ).contDiffOn
  have hqS : ContDiffOn ℝ ∞ (q ∘ Prod.snd) closedStrip :=
    hq.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz)
  have hUS : ContDiffOn ℝ ∞ U closedStrip := contDiff_snd.contDiffOn.prodMk hv
  have haS : ContDiffOn ℝ ∞ (a ∘ Prod.snd) closedStrip :=
    contDiff_snd.contDiffOn.prodMk hqS
  have ha : ContDiffOn ℝ ∞ a Width := contDiffOn_id.prodMk hq
  let Kc : Set (ℝ × A) := a '' Width
  have hKc : IsCompact Kc := isCompact_Icc.image_of_continuousOn ha.continuousOn
  have haK : MapsTo a Width Kc := fun t ht ↦ ⟨t, ht, rfl⟩
  obtain ⟨B, hB, hRate⟩ := ambient_relativeFirstJet_of_endJets u hγ i i.contMDiff hJets
  obtain ⟨M, hM⟩ := exists_chordReadout_fderiv_bound γ hγ i i.contMDiff
  let L : Point →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hUF (z : Point) (hz : z ∈ closedStrip) :
      fderivWithin ℝ U closedStrip z = L.prod (fderivWithin ℝ v closedStrip z) := by
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (hv.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closedStrip' z hz)
  have haF (z : Point) (hz : z ∈ closedStrip) :
      fderivWithin ℝ (a ∘ Prod.snd) closedStrip z =
        L.prod (fderivWithin ℝ (q ∘ Prod.snd) closedStrip z) := by
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (hqS.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closedStrip' z hz)
  have haBound (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ (a ∘ Prod.snd) closedStrip z‖ ≤ max 1 M := by
    rw [haF z hz, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_snd_le _ _ _) (hM z hz)
  have hUrate : ∀ᶠ s in Tail out, ∀ t ∈ Width,
      ‖U (s,t) - a t‖ +
        ‖fderivWithin ℝ U closedStrip (s,t) -
          fderivWithin ℝ (a ∘ Prod.snd) closedStrip (s,t)‖ ≤ B * Real.exp (-rate * |s|) := by
    filter_upwards [hRate] with s hs t ht
    have hval : ‖U (s,t) - a t‖ = ‖v (s,t) - q t‖ := by
      change max ‖t-t‖ ‖v (s,t)-q t‖ = _
      simp
    have hsub : L.prod (fderivWithin ℝ v closedStrip (s,t)) -
        L.prod (fderivWithin ℝ (q ∘ Prod.snd) closedStrip (s,t)) =
      (0 : Point →L[ℝ] ℝ).prod
        (fderivWithin ℝ v closedStrip (s,t) -
          fderivWithin ℝ (q ∘ Prod.snd) closedStrip (s,t)) := by
      ext <;> simp
    rw [hval, hUF _ ht, haF _ ht, hsub, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    simpa only [v, q, Function.comp_def, norm_zero,
      max_eq_right (norm_nonneg _)] using hs t ht
  have habs : Tendsto (fun s : ℝ ↦ |s|) (Tail out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-rate * |s|)) (Tail out) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))
  obtain ⟨B', hB', hMapped⟩ :=
    map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd g hg hKc U a
      (hUS.differentiableOn (by simp)) (haS.differentiableOn (by simp)) haK
      (le_trans zero_le_one (le_max_left _ _)) haBound hρ hB.le hUrate
  have hKcO : Kc ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    exact haO t ht
  obtain ⟨r, hr, hrO⟩ := hKc.exists_thickening_subset_open hO hKcO
  have hsmall : ∀ᶠ s in Tail out, B * Real.exp (-rate * |s|) < r := by
    have hlim := hρ.const_mul B
    rw [mul_zero] at hlim
    exact hlim.eventually (Iio_mem_nhds hr)
  have hFrozen : EqOn (g ∘ a ∘ Prod.snd) (fun _ : Point ↦ (0 : V)) closedStrip :=
    fun z hz ↦ hzero z.2 hz
  refine ⟨B' + 1, by positivity, ?_⟩
  filter_upwards [hUrate, hMapped, hsmall] with s hs hms hsr t ht
  let z : Point := (s,t)
  have hz : z ∈ closedStrip := ht
  have hUO : U z ∈ O := by
    apply hrO
    apply mem_thickening_iff.mpr
    refine ⟨a t, haK ht, ?_⟩
    rw [dist_eq_norm]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)).trans_lt hsr
  have hGerm : (g ∘ U) =ᶠ[𝓝[closedStrip] z] C.chart ∘ C.straight u.map := by
    have hev := (hUS.continuousOn z hz).eventually (hO.mem_nhds hUO)
    filter_upwards [hev] with p hp
    exact (hread p.2 (stripMap u.map p) hp).2
  have hDzero : fderivWithin ℝ (g ∘ a ∘ Prod.snd) closedStrip z = 0 := by
    rw [fderivWithin_congr' hFrozen hz, fderivWithin_const_apply]
  have hb : ‖g (U z) - g (a t)‖ +
      ‖fderivWithin ℝ (g ∘ U) closedStrip z -
        fderivWithin ℝ (g ∘ a ∘ Prod.snd) closedStrip z‖ ≤
      B' * Real.exp (-rate * |s|) := hms t ht
  have hzeroAt : g (a t) = 0 := hFrozen hz
  have hvalueRead : g (U z) = C.chart (C.straight u.map z) :=
    hGerm.self_of_nhdsWithin hz
  rw [hzeroAt, sub_zero, hDzero, sub_zero,
    hGerm.fderivWithin_eq_of_mem hz, hvalueRead] at hb
  refine ⟨(hread t (stripMap u.map z) hUO).1, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith : B' ≤ B' + 1) (Real.exp_nonneg _)

end JainFirst.Unconditional.ContinuationPreglueResidual
