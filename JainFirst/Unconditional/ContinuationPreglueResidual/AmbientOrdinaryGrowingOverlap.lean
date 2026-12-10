module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference

/-!
# Full first-jet comparison on the growing continuation overlaps

SOURCE CANDIDATE: not compiler accepted.

The actual negative and positive preglues are compared with their
original ordinary components on |s ± R/2| <= R/4. The fixed splice
window is closed, so the complementary regions supply strict source
germs of the original component formulas. The full time-dependent
chord, including its transverse derivative, cancels in the central
comparison. All constants and the positive rate above the original
weight are fixed before the neck length. No chart, frame or weight is
reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

omit [FiniteDimensional ℝ A] in
private theorem growing_firstJet_sub_le (f g : Point → A) (z : Point)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖(f - g) z‖ + ‖fderiv ℝ (f - g) z‖ ≤
      (‖f z‖ + ‖fderiv ℝ f z‖) + (‖g z‖ + ‖fderiv ℝ g z‖) := by
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  exact (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans_eq (by ring)

private theorem growing_exp_quarter_le {rate R s : ℝ} (hrate : 0 ≤ rate)
    (hDistance : R / 4 ≤ |s|) :
    Real.exp (-rate * |s|) ≤ Real.exp (-(rate * (R / 4))) :=
  Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hDistance hrate])

private theorem growing_exp_half_le {rate rate₀ R : ℝ}
    (hRate : rate ≤ rate₀) (hRate₀ : 0 ≤ rate₀) (hR : 0 ≤ R) :
    Real.exp (-(rate₀ * (R / 2))) ≤ Real.exp (-(rate * (R / 4))) := by
  apply Real.exp_le_exp.mpr
  have hQuarter : 0 ≤ R / 4 := by positivity
  have hScale : rate * (R / 4) ≤ rate₀ * (R / 2) :=
    (mul_le_mul_of_nonneg_right hRate hQuarter).trans
      (mul_le_mul_of_nonneg_left (by linarith : R / 4 ≤ R / 2) hRate₀)
  linarith

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The actual negative preglue and the unchanged ordinary component
are exponentially close in value and full first derivative on the
growing overlap. The source shift is exactly +R and the rate remains
above the original weight. -/
theorem exists_negative_ordinaryAmbientDifference_growingOverlap
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ R / 4 →
        ‖negativeOrdinaryAmbientDifference C w u i R z‖ +
          ‖fderiv ℝ (negativeOrdinaryAmbientDifference C w u i R) z‖ ≤
            B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨rate₀, hrate₀, hgap₀, B₀, hB₀, hFixed⟩ :=
    exists_negative_ordinaryAmbientDifference_exp_of_original_weight C w u i hgood hRate hcol
  obtain ⟨rate₁, hrate₁, hgap₁, hwJets, huJets⟩ := negative_matchedEndJets hRate hcol w u
  let rate := min rate₀ rate₁
  have hrate : 0 < rate := lt_min hrate₀ hrate₁
  have hgap : δ < rate := lt_min hgap₀ hgap₁
  have hwJets' : ContinuationEndJetsAt w true x.val rate :=
    endJetsAt_mono_rate hwJets (min_le_right _ _)
  have huJets' : ContinuationEndJetsAt u.toContinuation false x.val rate :=
    endJetsAt_mono_rate huJets (min_le_right _ _)
  obtain ⟨Bw, hBw, hwTail⟩ := ambientChordError_tail_of_endJets w x.property.2.2.1 i hwJets'
  obtain ⟨Bu, hBu, huTail⟩ :=
    ambientChordError_tail_of_endJets u.toContinuation x.property.2.2.1 i huJets'
  obtain ⟨Sw, hSw⟩ := eventually_atBot.1 hwTail
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 huTail
  have hB : 0 < B₀ + Bw + Bu := by positivity
  refine ⟨rate, hrate, hgap, B₀ + Bw + Bu, hB, ?_⟩
  filter_upwards [hFixed, eventually_ge_atTop R₀, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (4 * Su), eventually_ge_atTop (-4 * Sw)]
    with R hFixedR hR hRpos hRu hRw
  intro z hz hWindow
  by_cases hFixedZ : |z.1 + R / 2| ≤ 1
  · exact (hFixedR z hz hFixedZ).trans
      ((mul_le_mul_of_nonneg_left
        (growing_exp_half_le (min_le_left _ _) hrate₀.le hRpos) hB₀.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : B₀ ≤ B₀ + Bw + Bu)
          (Real.exp_pos _).le))
  have hLength := hgood.at_length R hR
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOutside : 1 < |z.1 + R / 2| := lt_of_not_ge hFixedZ
  rcases lt_abs.mp hOutside with hCentral | hOrdinary
  · have hStrict : -(R / 2) + 1 < z.1 := by linarith
    have hWindow' := abs_le.mp hWindow
    have hzShift : z + (R, 0) ∈ openStrip := by
      change (z + (R, 0)).2 ∈ Ioo (0 : ℝ) 1
      simpa only [Prod.snd_add, add_zero] using hz
    have hwSide : z.1 ≤ Sw := by linarith [hWindow'.2]
    have huSide : Su ≤ (z + (R, 0)).1 := by
      simp only [Prod.fst_add]
      linarith [hWindow'.1]
    have hwDistance : R / 4 ≤ |z.1| := by
      have hNonpos : z.1 ≤ 0 := by linarith [hWindow'.2]
      rw [abs_of_nonpos hNonpos]
      linarith [hWindow'.2]
    have huDistance : R / 4 ≤ |(z + (R, 0)).1| := by
      have hNonneg : 0 ≤ (z + (R, 0)).1 := by
        simp only [Prod.fst_add]
        linarith [hWindow'.1]
      rw [abs_of_nonneg hNonneg]
      simp only [Prod.fst_add]
      linarith [hWindow'.1]
    let f := ambientChordError i x.val w.map
    let g : Point → A := fun q ↦ ambientChordError i x.val u.map (q + (R, 0))
    have hf : DifferentiableAt ℝ f z :=
      ambientChordError_differentiableAt i w.map w.smooth x.property.2.2.1 hz
    have hg : DifferentiableAt ℝ g z :=
      (ambientChordError_differentiableAt i u.map u.smooth x.property.2.2.1 hzShift).comp z
        ((hasFDerivAt_id z).add_const (R, 0)).differentiableAt
    have hgD : fderiv ℝ g z =
        fderiv ℝ (ambientChordError i x.val u.map) (z + (R, 0)) :=
      fderiv_comp_add_right (R, 0)
    have hfBound : ‖f z‖ + ‖fderiv ℝ f z‖ ≤ Bw * Real.exp (-(rate * (R / 4))) :=
      (hSw z.1 hwSide z.2 hz).trans
        (mul_le_mul_of_nonneg_left (growing_exp_quarter_le hrate.le hwDistance) hBw.le)
    have hgBound : ‖g z‖ + ‖fderiv ℝ g z‖ ≤ Bu * Real.exp (-(rate * (R / 4))) := by
      rw [hgD]
      exact (hSu (z + (R, 0)).1 huSide (z + (R, 0)).2 hzShift).trans
        (mul_le_mul_of_nonneg_left (growing_exp_quarter_le hrate.le huDistance) hBu.le)
    have hGerm : negativeOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z] f - g := by
      filter_upwards [hOpen.mem_nhds hz,
        continuousAt_const.eventually_lt continuous_fst.continuousAt hStrict]
        with q hqOpen hqStrict
      change i (stripMap (negativeBreakingPreglue C w u R) q) -
          i (stripMap u.map (q + (R, 0))) =
        ambientChordError i x.val w.map q - ambientChordError i x.val u.map (q + (R, 0))
      rw [hLength.central q (Ioo_subset_Icc_self hqOpen) hqStrict.le]
      simp only [ambientChordError, Prod.snd_add, add_zero]
      abel
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    exact (growing_firstJet_sub_le f g z hf hg).trans
      ((add_le_add hfBound hgBound).trans
        (by nlinarith [mul_nonneg hB₀.le (Real.exp_pos (-(rate * (R / 4)))).le]))
  · have hStrict : z.1 < -(R / 2) - 1 := by linarith
    have hGerm : negativeOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z]
        (fun _ : Point ↦ (0 : A)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuous_fst.continuousAt.eventually_lt continuousAt_const hStrict]
        with q hqOpen hqStrict
      change i (stripMap (negativeBreakingPreglue C w u R) q) -
        i (stripMap u.map (q + (R, 0))) = 0
      rw [hLength.beyond q (Ioo_subset_Icc_self hqOpen) hqStrict.le, sub_self]
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_const_apply, norm_zero, zero_add]
    exact mul_nonneg hB.le (Real.exp_pos _).le

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The positive growing overlap has the corresponding actual
first-jet estimate with the original -R translation, one common
rate above the original weight, and constants fixed before R. -/
theorem exists_positive_ordinaryAmbientDifference_growingOverlap
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ R / 4 →
        ‖positiveOrdinaryAmbientDifference C w u i R z‖ +
          ‖fderiv ℝ (positiveOrdinaryAmbientDifference C w u i R) z‖ ≤
            B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨rate₀, hrate₀, hgap₀, B₀, hB₀, hFixed⟩ :=
    exists_positive_ordinaryAmbientDifference_exp_of_original_weight C w u i hgood hRate hcol
  obtain ⟨rate₁, hrate₁, hgap₁, hwJets, huJets⟩ := positive_matchedEndJets hRate hcol w u
  let rate := min rate₀ rate₁
  have hrate : 0 < rate := lt_min hrate₀ hrate₁
  have hgap : δ < rate := lt_min hgap₀ hgap₁
  have hwJets' : ContinuationEndJetsAt w false x.val rate :=
    endJetsAt_mono_rate hwJets (min_le_right _ _)
  have huJets' : ContinuationEndJetsAt u.toContinuation true x.val rate :=
    endJetsAt_mono_rate huJets (min_le_right _ _)
  obtain ⟨Bw, hBw, hwTail⟩ := ambientChordError_tail_of_endJets w x.property.2.2.1 i hwJets'
  obtain ⟨Bu, hBu, huTail⟩ :=
    ambientChordError_tail_of_endJets u.toContinuation x.property.2.2.1 i huJets'
  obtain ⟨Sw, hSw⟩ := eventually_atTop.1 hwTail
  obtain ⟨Su, hSu⟩ := eventually_atBot.1 huTail
  have hB : 0 < B₀ + Bw + Bu := by positivity
  refine ⟨rate, hrate, hgap, B₀ + Bw + Bu, hB, ?_⟩
  filter_upwards [hFixed, eventually_ge_atTop R₀, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (-4 * Su), eventually_ge_atTop (4 * Sw)]
    with R hFixedR hR hRpos hRu hRw
  intro z hz hWindow
  by_cases hFixedZ : |z.1 - R / 2| ≤ 1
  · exact (hFixedR z hz hFixedZ).trans
      ((mul_le_mul_of_nonneg_left
        (growing_exp_half_le (min_le_left _ _) hrate₀.le hRpos) hB₀.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : B₀ ≤ B₀ + Bw + Bu)
          (Real.exp_pos _).le))
  have hLength := hgood.at_length R hR
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOutside : 1 < |z.1 - R / 2| := lt_of_not_ge hFixedZ
  rcases lt_abs.mp hOutside with hOrdinary | hCentral
  · have hStrict : R / 2 + 1 < z.1 := by linarith
    have hGerm : positiveOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z]
        (fun _ : Point ↦ (0 : A)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuousAt_const.eventually_lt continuous_fst.continuousAt hStrict]
        with q hqOpen hqStrict
      change i (stripMap (positiveBreakingPreglue C w u R) q) -
        i (stripMap u.map (q - (R, 0))) = 0
      rw [hLength.beyond q (Ioo_subset_Icc_self hqOpen) hqStrict.le, sub_self]
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_const_apply, norm_zero, zero_add]
    exact mul_nonneg hB.le (Real.exp_pos _).le
  · have hStrict : z.1 < R / 2 - 1 := by linarith
    have hWindow' := abs_le.mp hWindow
    have hzShift : z - (R, 0) ∈ openStrip := by
      change (z - (R, 0)).2 ∈ Ioo (0 : ℝ) 1
      simpa only [Prod.snd_sub, sub_zero] using hz
    have hwSide : Sw ≤ z.1 := by linarith [hWindow'.1]
    have huSide : (z - (R, 0)).1 ≤ Su := by
      simp only [Prod.fst_sub]
      linarith [hWindow'.2]
    have hwDistance : R / 4 ≤ |z.1| := by
      have hNonneg : 0 ≤ z.1 := by linarith [hWindow'.1]
      rw [abs_of_nonneg hNonneg]
      linarith [hWindow'.1]
    have huDistance : R / 4 ≤ |(z - (R, 0)).1| := by
      have hNonpos : (z - (R, 0)).1 ≤ 0 := by
        simp only [Prod.fst_sub]
        linarith [hWindow'.2]
      rw [abs_of_nonpos hNonpos]
      simp only [Prod.fst_sub]
      linarith [hWindow'.2]
    let f := ambientChordError i x.val w.map
    let g : Point → A := fun q ↦ ambientChordError i x.val u.map (q - (R, 0))
    have hf : DifferentiableAt ℝ f z :=
      ambientChordError_differentiableAt i w.map w.smooth x.property.2.2.1 hz
    have hg : DifferentiableAt ℝ g z :=
      (ambientChordError_differentiableAt i u.map u.smooth x.property.2.2.1 hzShift).comp z
        ((hasFDerivAt_id z).sub_const (R, 0)).differentiableAt
    have hgD : fderiv ℝ g z =
        fderiv ℝ (ambientChordError i x.val u.map) (z - (R, 0)) :=
      fderiv_comp_sub (R, 0)
    have hfBound : ‖f z‖ + ‖fderiv ℝ f z‖ ≤ Bw * Real.exp (-(rate * (R / 4))) :=
      (hSw z.1 hwSide z.2 hz).trans
        (mul_le_mul_of_nonneg_left (growing_exp_quarter_le hrate.le hwDistance) hBw.le)
    have hgBound : ‖g z‖ + ‖fderiv ℝ g z‖ ≤ Bu * Real.exp (-(rate * (R / 4))) := by
      rw [hgD]
      exact (hSu (z - (R, 0)).1 huSide (z - (R, 0)).2 hzShift).trans
        (mul_le_mul_of_nonneg_left (growing_exp_quarter_le hrate.le huDistance) hBu.le)
    have hGerm : positiveOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z] f - g := by
      filter_upwards [hOpen.mem_nhds hz,
        continuous_fst.continuousAt.eventually_lt continuousAt_const hStrict]
        with q hqOpen hqStrict
      change i (stripMap (positiveBreakingPreglue C w u R) q) -
          i (stripMap u.map (q - (R, 0))) =
        ambientChordError i x.val w.map q - ambientChordError i x.val u.map (q - (R, 0))
      rw [hLength.central q (Ioo_subset_Icc_self hqOpen) hqStrict.le]
      simp only [ambientChordError, Prod.snd_sub, sub_zero]
      abel
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    exact (growing_firstJet_sub_le f g z hf hg).trans
      ((add_le_add hfBound hgBound).trans
        (by nlinarith [mul_nonneg hB₀.le (Real.exp_pos (-(rate * (R / 4)))).le]))

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
