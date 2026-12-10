module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientFirstJet
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The actual splice is close to the original translated ordinary component

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The only quantitative inputs are the production endpoint-rate supplier
and the original exact collar. Matched end jets supply both the physical
splice and ordinary tail estimates at one rate above the original weight.
Their full time-dependent chord profiles cancel in the difference.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

omit [I.Boundaryless] in
/-- The original full-chord end jets control the actual ambient
difference function and its full derivative at open-strip tail points. -/
theorem ambientChordError_tail_of_endJets
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output γ : C(ChordInterval, M)}
    (u : ContinuationStrip K lower upper input output)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ (γ ∘ chordParameter) Width)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {out : Bool} {rate : ℝ} (hJets : ContinuationEndJetsAt u out γ rate) :
    ∃ B > (0 : ℝ), ∀ᶠ s in Tail out, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖ambientChordError i γ u.map (s, t)‖ +
        ‖fderiv ℝ (ambientChordError i γ u.map) (s, t)‖ ≤
          B * Real.exp (-rate * |s|) := by
  obtain ⟨B, hB, hTail⟩ := ambient_relativeFirstJet_of_endJets u hγ i i.contMDiff hJets
  have hu : ContDiffOn ℝ ∞ (i ∘ stripMap u.map) closedStrip :=
    (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : Point ↦ i (γ (chordParameter z.2))) closedStrip :=
    ((i.contMDiff.comp_contMDiffOn hγ).contDiffOn).comp contDiff_snd.contDiffOn
      (fun _ hz ↦ hz)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hTail] with s hs t ht
  have hz : (s, t) ∈ openStrip := ht
  have hN := stripClosed_mem_nhds hz
  have hud := (hu.contDiffAt hN).differentiableAt (by simp)
  have hvd := (hv.contDiffAt hN).differentiableAt (by simp)
  have hSub : fderiv ℝ (ambientChordError i γ u.map) (s, t) =
      fderiv ℝ (i ∘ stripMap u.map) (s, t) -
        fderiv ℝ (fun z : Point ↦ i (γ (chordParameter z.2))) (s, t) :=
    (hud.hasFDerivAt.sub hvd.hasFDerivAt).fderiv
  rw [hSub]
  simpa only [ambientChordError, fderivWithin_of_mem_nhds hN] using
    hs t (Ioo_subset_Icc_self ht)

omit [FiniteDimensional ℝ A] in
private theorem firstJet_sub_le (f g : Point → A) (z : Point)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖(f - g) z‖ + ‖fderiv ℝ (f - g) z‖ ≤
      (‖f z‖ + ‖fderiv ℝ f z‖) + (‖g z‖ + ‖fderiv ℝ g z‖) := by
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  exact (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans_eq (by ring)

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The actual negative splice minus the unchanged ordinary component,
with exactly its production +R source shift. -/
def negativeOrdinaryAmbientDifference (i : M → A) (R : ℝ) (z : Point) : A :=
  i (stripMap (negativeBreakingPreglue C w u R) z) - i (stripMap u.map (z + (R, 0)))

/-- Matched original endpoint jets derive ambient value and first-jet
smallness against the original ordinary component on the splice window.
The rate stays strictly above the original retained weight. -/
theorem exists_negative_ordinaryAmbientDifference_exp_of_original_weight
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ 1 →
        ‖negativeOrdinaryAmbientDifference C w u i R z‖ +
          ‖fderiv ℝ (negativeOrdinaryAmbientDifference C w u i R) z‖ ≤
            B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hwJets, huJets⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate huJets
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hwJets
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨Bpre, hBpre, hPre⟩ := exists_negative_ambientChordError_exp C w u i
    hgood hrate (add_pos hBu hBw) hu' hw'
  obtain ⟨Bord, hBord, hOrd⟩ :=
    ambientChordError_tail_of_endJets u.toContinuation x.property.2.2.1 i huJets
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hOrd
  refine ⟨rate, hrate, hgap, Bpre + Bord * Real.exp rate,
    add_pos hBpre (mul_pos hBord (Real.exp_pos _)), ?_⟩
  filter_upwards [hPre, eventually_ge_atTop R₀,
    eventually_ge_atTop (2 * (max Su 0 + 1))] with R hPreR hR hLarge
  intro z hz hwindow
  have hzShift : z + (R, 0) ∈ openStrip := by
    change (z + (R, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hz
  have hS : max Su 0 ≤ (z + (R, 0)).1 := by
    have hh := abs_le.mp hwindow
    simp only [Prod.fst_add]
    linarith
  have hNonneg : 0 ≤ (z + (R, 0)).1 := (le_max_right Su 0).trans hS
  have hOrdZ := hSu (z + (R, 0)).1 ((le_max_left Su 0).trans hS)
    (z + (R, 0)).2 hzShift
  have hExp : Real.exp (-rate * |(z + (R, 0)).1|) ≤
      Real.exp rate * Real.exp (-(rate * (R / 2))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg hNonneg]
    have hh := abs_le.mp hwindow
    simp only [Prod.fst_add]
    nlinarith [mul_nonneg hrate.le (show 0 ≤ z.1 + R / 2 + 1 by linarith)]
  let f := ambientChordError i x.val (negativeBreakingPreglue C w u R)
  let g : Point → A := fun q ↦ ambientChordError i x.val u.map (q + (R, 0))
  have hfd : DifferentiableAt ℝ f z := ambientChordError_differentiableAt i _
    (hgood.at_length R hR).smooth x.property.2.2.1 hz
  have hgd : DifferentiableAt ℝ g z :=
    (ambientChordError_differentiableAt i u.map u.smooth x.property.2.2.1 hzShift).comp z
      ((hasFDerivAt_id z).add_const (R, 0)).differentiableAt
  have hgD : fderiv ℝ g z =
      fderiv ℝ (ambientChordError i x.val u.map) (z + (R, 0)) :=
    fderiv_comp_add_right (R, 0)
  have hgBound : ‖g z‖ + ‖fderiv ℝ g z‖ ≤
      (Bord * Real.exp rate) * Real.exp (-(rate * (R / 2))) := by
    rw [hgD]
    exact hOrdZ.trans ((mul_le_mul_of_nonneg_left hExp hBord.le).trans_eq (by ring))
  have hDiff : negativeOrdinaryAmbientDifference C w u i R = f - g := by
    funext q
    simp only [negativeOrdinaryAmbientDifference, f, g, ambientChordError, Pi.sub_apply,
      Prod.snd_add, add_zero]
    abel
  rw [hDiff]
  exact (firstJet_sub_le f g z hfd hgd).trans
    ((add_le_add (hPreR z hz hwindow) hgBound).trans_eq (by ring))

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The actual positive splice minus the same ordinary component,
with exactly the production -R source shift. -/
def positiveOrdinaryAmbientDifference (i : M → A) (R : ℝ) (z : Point) : A :=
  i (stripMap (positiveBreakingPreglue C w u R) z) - i (stripMap u.map (z - (R, 0)))

/-- The positive actual ambient difference has the same original
matched rate and the corresponding first-jet bound. -/
theorem exists_positive_ordinaryAmbientDifference_exp_of_original_weight
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ 1 →
        ‖positiveOrdinaryAmbientDifference C w u i R z‖ +
          ‖fderiv ℝ (positiveOrdinaryAmbientDifference C w u i R) z‖ ≤
            B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hwJets, huJets⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hwJets
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate huJets
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨Bpre, hBpre, hPre⟩ := exists_positive_ambientChordError_exp C w u i
    hgood hrate (add_pos hBu hBw) hw' hu'
  obtain ⟨Bord, hBord, hOrd⟩ :=
    ambientChordError_tail_of_endJets u.toContinuation x.property.2.2.1 i huJets
  obtain ⟨Su, hSu⟩ := eventually_atBot.1 hOrd
  refine ⟨rate, hrate, hgap, Bpre + Bord * Real.exp rate,
    add_pos hBpre (mul_pos hBord (Real.exp_pos _)), ?_⟩
  filter_upwards [hPre, eventually_ge_atTop R₀,
    eventually_ge_atTop (2 * (max (-Su) 0 + 1))] with R hPreR hR hLarge
  intro z hz hwindow
  have hzShift : z - (R, 0) ∈ openStrip := by
    change (z - (R, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using hz
  have hS : (z - (R, 0)).1 ≤ -(max (-Su) 0) := by
    have hh := abs_le.mp hwindow
    simp only [Prod.fst_sub]
    linarith
  have hNonpos : (z - (R, 0)).1 ≤ 0 := hS.trans (by have := le_max_right (-Su) 0; linarith)
  have hSu' : (z - (R, 0)).1 ≤ Su := hS.trans (by have := le_max_left (-Su) 0; linarith)
  have hOrdZ := hSu (z - (R, 0)).1 hSu' (z - (R, 0)).2 hzShift
  have hExp : Real.exp (-rate * |(z - (R, 0)).1|) ≤
      Real.exp rate * Real.exp (-(rate * (R / 2))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos hNonpos]
    have hh := abs_le.mp hwindow
    simp only [Prod.fst_sub]
    nlinarith [mul_nonneg hrate.le (show 0 ≤ 1 - (z.1 - R / 2) by linarith)]
  let f := ambientChordError i x.val (positiveBreakingPreglue C w u R)
  let g : Point → A := fun q ↦ ambientChordError i x.val u.map (q - (R, 0))
  have hfd : DifferentiableAt ℝ f z := ambientChordError_differentiableAt i _
    (hgood.at_length R hR).smooth x.property.2.2.1 hz
  have hgd : DifferentiableAt ℝ g z :=
    (ambientChordError_differentiableAt i u.map u.smooth x.property.2.2.1 hzShift).comp z
      ((hasFDerivAt_id z).sub_const (R, 0)).differentiableAt
  have hgD : fderiv ℝ g z =
      fderiv ℝ (ambientChordError i x.val u.map) (z - (R, 0)) :=
    fderiv_comp_sub (R, 0)
  have hgBound : ‖g z‖ + ‖fderiv ℝ g z‖ ≤
      (Bord * Real.exp rate) * Real.exp (-(rate * (R / 2))) := by
    rw [hgD]
    exact hOrdZ.trans ((mul_le_mul_of_nonneg_left hExp hBord.le).trans_eq (by ring))
  have hDiff : positiveOrdinaryAmbientDifference C w u i R = f - g := by
    funext q
    simp only [positiveOrdinaryAmbientDifference, f, g, ambientChordError, Pi.sub_apply,
      Prod.snd_sub, sub_zero]
    abel
  rw [hDiff]
  exact (firstJet_sub_le f g z hfd hgd).trans
    ((add_le_add (hPreR z hz hwindow) hgBound).trans_eq (by ring))

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
