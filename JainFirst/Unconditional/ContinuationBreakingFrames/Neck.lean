module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main

/-!
# Neck control of the continuation preglues uniform in the neck length

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
neck layer. Bounds uniform in `R` that the preglue lane does not state (coordinator note, point 3),
derived here from its exposed definitions only (`negativeSplice_window`, `positiveSplice_window`,
`tendsto_straight_atTop/atBot`, and the clauses of `NegativeBreakingPreglueAtLength` /
`PositiveBreakingPreglueAtLength`):

* `eventually_negativeWindow_small`, `eventually_positiveWindow_small`: for every `ε > 0`, for all
  large `R`, on the buffered splice window both straightened pieces lie in the chord chart with chart
  values of norm `< ε` (window convergence to the chord start, uniformly in the window);
* `exists_negative_compactImage`, `exists_positive_compactImage`: ONE compact set of the target that
  contains the whole compactified preglue for all large `R` — the images of the two fixed pieces and
  the flow of a closed chart ball around the chord start.

Only `R` beyond the preglue threshold is used (coordinator note, point 2).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}

/-- The chart neighbourhood of the chord start where the chart value has norm `< ε`. -/
theorem chordChart_small_nhds {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {ε : ℝ} (hε : 0 < ε) :
    C.chart.source ∩ C.chart ⁻¹' ball 0 ε ∈ 𝓝 (γ chordStart) := by
  have hO : IsOpen (C.chart.source ∩ C.chart ⁻¹' ball 0 ε) :=
    C.chart.toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball
  exact hO.mem_nhds ⟨C.center_mem, by
    change C.chart (γ chordStart) ∈ ball 0 ε
    rw [C.center_zero]
    exact mem_ball_self hε⟩

/-- A strip map converging to the chord start at `+∞` lies, from some point on, in the small chart
neighbourhood on the whole width. -/
theorem exists_atTop_small {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {f : Point → M} (hf : Tendsto f (atTop ×ˢ 𝓟 Width) (𝓝 (γ chordStart))) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≥ S, ∀ t ∈ Width, f (s, t) ∈ C.chart.source ∧ ‖C.chart (f (s, t))‖ < ε := by
  have h := eventually_prod_principal_iff.mp (hf (chordChart_small_nhds C hε))
  obtain ⟨S, hS⟩ := eventually_atTop.mp h
  exact ⟨S, fun s hs t ht ↦ ⟨(hS s hs t ht).1, mem_ball_zero_iff.mp (hS s hs t ht).2⟩⟩

/-- A strip map converging to the chord start at `-∞` lies, up to some point, in the small chart
neighbourhood on the whole width. -/
theorem exists_atBot_small {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    {f : Point → M} (hf : Tendsto f (atBot ×ˢ 𝓟 Width) (𝓝 (γ chordStart))) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≤ S, ∀ t ∈ Width, f (s, t) ∈ C.chart.source ∧ ‖C.chart (f (s, t))‖ < ε := by
  have h := eventually_prod_principal_iff.mp (hf (chordChart_small_nhds C hε))
  obtain ⟨S, hS⟩ := eventually_atBot.mp h
  exact ⟨S, fun s hs t ht ↦ ⟨(hS s hs t ht).1, mem_ball_zero_iff.mp (hS s hs t ht).2⟩⟩

/-- A combination with cutoff coefficients of two small chart values is small. -/
theorem norm_cutoff_combination_lt {a b : V} {ε : ℝ} (ha : ‖a‖ < ε) (hb : ‖b‖ < ε) (s : ℝ) :
    ‖TauCeti.Floer.pregluingCutoff s • a + TauCeti.Floer.pregluingCutoff (-s) • b‖ < 2 * ε := by
  have h1 := TauCeti.Floer.pregluingCutoff_nonneg s
  have h2 := TauCeti.Floer.pregluingCutoff_le_one s
  have h3 := TauCeti.Floer.pregluingCutoff_nonneg (-s)
  have h4 := TauCeti.Floer.pregluingCutoff_le_one (-s)
  calc ‖TauCeti.Floer.pregluingCutoff s • a + TauCeti.Floer.pregluingCutoff (-s) • b‖
      ≤ TauCeti.Floer.pregluingCutoff s * ‖a‖ + TauCeti.Floer.pregluingCutoff (-s) * ‖b‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_of_nonneg (by assumption)]
    _ ≤ 1 * ‖a‖ + 1 * ‖b‖ :=
        add_le_add (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    _ < 2 * ε := by linarith

/-- A point of the compactified square strictly between two finite longitudinal parameters is a
finite point with longitudinal coordinate strictly between them. -/
theorem exists_finite_between {p : Square} {a b : ℝ} (ha : stripParameter a < p.1)
    (hb : p.1 < stripParameter b) :
    ∃ s : ℝ, a < s ∧ s < b ∧ p = (stripParameter s, p.2) := by
  have ha' : ((stripParameter a : ChordInterval) : ℝ) < p.1 := ha
  have hb' : (p.1 : ℝ) < ((stripParameter b : ChordInterval) : ℝ) := hb
  have hI : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(V4.stripParameter_val_mem_Ioo a).1.trans ha', hb'.trans (V4.stripParameter_val_mem_Ioo b).2⟩
  have hp : p.1 = stripParameter (V4.finiteStripParameter p.1) := eq_stripParameter_of_mem_Ioo p.1 hI
  refine ⟨V4.finiteStripParameter p.1, ?_, ?_, Prod.ext hp rfl⟩
  · rw [hp] at ha
    exact stripParameter_strictMono.lt_iff_lt.mp ha
  · rw [hp] at hb
    exact stripParameter_strictMono.lt_iff_lt.mp hb

/-- The compact set reached by the chord flow from a closed chart ball. -/
def windowImage {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V) (ε : ℝ) : Set M :=
  (fun q : ℝ × V ↦ C.flow q.1 (C.chart.symm q.2)) '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) ε)

/-- The window image is compact when the closed chart ball lies in the chart target. -/
theorem isCompact_windowImage [ProperSpace V] {γ : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) {ε : ℝ} (hε : closedBall (0 : V) ε ⊆ C.chart.target) :
    IsCompact (windowImage C ε) := by
  refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
  have hsymm : ContinuousOn (fun q : ℝ × V ↦ C.chart.symm q.2) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 ε) :=
    C.chart.toOpenPartialHomeomorph.continuousOn_symm.comp continuous_snd.continuousOn
      (fun q hq ↦ hε hq.2)
  exact C.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hsymm)

/-- A small closed chart ball around `0` lies in the chart target. -/
theorem exists_closedBall_subset_target {γ : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) :
    ∃ ε > (0 : ℝ), closedBall (0 : V) (2 * ε) ⊆ C.chart.target := by
  have h0 : (0 : V) ∈ C.chart.target := by
    rw [← C.center_zero]
    exact C.chart.toOpenPartialHomeomorph.map_source C.center_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp C.chart.toOpenPartialHomeomorph.open_target 0 h0
  refine ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

/-! ## Negative breaking -/

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- **Window convergence (negative breaking).** For every `ε > 0` and all large `R`, on the buffered
window `|s + R/2| ≤ 1` both straightened pieces lie in the chord chart with chart values `< ε`. -/
theorem eventually_negativeWindow_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : Point, z.2 ∈ Width → |z.1 + R / 2| ≤ 1 →
      C.straight u.map (z + (R, 0)) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (z + (R, 0)))‖ < ε ∧
      C.straight w.map z ∈ C.chart.source ∧ ‖C.chart (C.straight w.map z)‖ < ε := by
  obtain ⟨S, hS⟩ := exists_atTop_small C (C.tendsto_straight_atTop u.map u.atInput) hε
  obtain ⟨S', hS'⟩ := exists_atBot_small C (C.tendsto_straight_atBot w.map w.atOutput) hε
  filter_upwards [eventually_ge_atTop (2 * S + 2), eventually_ge_atTop (2 - 2 * S')] with R hR hR'
  intro z hz2 hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hu := hS (z.1 + R) (by linarith) z.2 hz2
  have hw := hS' z.1 (by linarith) z.2 hz2
  have he : z + (R, 0) = (z.1 + R, z.2) := Prod.ext rfl (add_zero z.2)
  rw [he]
  exact ⟨hu.1, hu.2, hw.1, hw.2⟩

/-- **One compact image (negative breaking).** One compact set of the target contains the whole
compactified negative preglue for all large `R`. -/
theorem exists_negative_compactImage [ProperSpace V]
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ Kimg : Set M, IsCompact Kimg ∧
      ∀ᶠ R : ℝ in atTop, ∀ p : Square, negativeBreakingPreglue C w u R p ∈ Kimg := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  refine ⟨range w.map ∪ range u.map ∪ windowImage C (2 * ε),
    ((isCompact_range w.map.continuous).union (isCompact_range u.map.continuous)).union
      (isCompact_windowImage C hball), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro p
  by_cases hc : stripParameter (-(R / 2) + 1) ≤ p.1
  · rw [hA.central_compact p hc]
    exact Or.inl (Or.inl (mem_range_self p))
  by_cases hb : p.1 ≤ stripParameter (-(R / 2) - 1)
  · rw [hA.beyond_compact p hb, compactStripShift_apply]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (lt_of_not_ge hb) (lt_of_not_ge hc)
  have hz : ((s, (p.2 : ℝ)) : Point) ∈ Floer.closedStrip := p.2.property
  have hstrip : negativeBreakingPreglue C w u R p =
      stripMap (negativeBreakingPreglue C w u R) (s, (p.2 : ℝ)) := by
    rw [hp]
    change _ = negativeBreakingPreglue C w u R (stripParameter s, chordParameter (p.2 : ℝ))
    rw [show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  have hwin : |(s, (p.2 : ℝ)).1 + R / 2| < 1 := by
    change |s + R / 2| < 1
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨_, hu₁, _, hw₁⟩ := hW (s, (p.2 : ℝ)) p.2.property (le_of_lt hwin)
  rw [hstrip, hA.formula _ hz]
  unfold ChordFlowCoordinates.negativeFormula
  rw [C.negativeSplice_window w.map u.map hwin]
  refine Or.inr ⟨((p.2 : ℝ), _), ⟨p.2.property, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_cutoff_combination_lt hu₁ hw₁ _).le

end Negative

/-! ## Positive breaking -/

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- **Window convergence (positive breaking).** For every `ε > 0` and all large `R`, on the buffered
window `|s - R/2| ≤ 1` both straightened pieces lie in the chord chart with chart values `< ε`. -/
theorem eventually_positiveWindow_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : Point, z.2 ∈ Width → |z.1 - R / 2| ≤ 1 →
      C.straight w.map z ∈ C.chart.source ∧ ‖C.chart (C.straight w.map z)‖ < ε ∧
      C.straight u.map (z - (R, 0)) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (z - (R, 0)))‖ < ε := by
  obtain ⟨S, hS⟩ := exists_atTop_small C (C.tendsto_straight_atTop w.map w.atInput) hε
  obtain ⟨S', hS'⟩ := exists_atBot_small C (C.tendsto_straight_atBot u.map u.atOutput) hε
  filter_upwards [eventually_ge_atTop (2 * S + 2), eventually_ge_atTop (2 - 2 * S')] with R hR hR'
  intro z hz2 hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hw := hS z.1 (by linarith) z.2 hz2
  have hu := hS' (z.1 - R) (by linarith) z.2 hz2
  have he : z - (R, 0) = (z.1 - R, z.2) := Prod.ext rfl (sub_zero z.2)
  rw [he]
  exact ⟨hw.1, hw.2, hu.1, hu.2⟩

/-- **One compact image (positive breaking).** One compact set of the target contains the whole
compactified positive preglue for all large `R`. -/
theorem exists_positive_compactImage [ProperSpace V]
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ Kimg : Set M, IsCompact Kimg ∧
      ∀ᶠ R : ℝ in atTop, ∀ p : Square, positiveBreakingPreglue C w u R p ∈ Kimg := by
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  refine ⟨range w.map ∪ range u.map ∪ windowImage C (2 * ε),
    ((isCompact_range w.map.continuous).union (isCompact_range u.map.continuous)).union
      (isCompact_windowImage C hball), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u hε] with R hR hW
  have hA := hR₀.at_length R hR
  intro p
  by_cases hc : p.1 ≤ stripParameter (R / 2 - 1)
  · rw [hA.central_compact p hc]
    exact Or.inl (Or.inl (mem_range_self p))
  by_cases hb : stripParameter (R / 2 + 1) ≤ p.1
  · rw [hA.beyond_compact p hb, compactStripShift_apply]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨s, hs₁, hs₂, hp⟩ := exists_finite_between (lt_of_not_ge hc) (lt_of_not_ge hb)
  have hz : ((s, (p.2 : ℝ)) : Point) ∈ Floer.closedStrip := p.2.property
  have hstrip : positiveBreakingPreglue C w u R p =
      stripMap (positiveBreakingPreglue C w u R) (s, (p.2 : ℝ)) := by
    rw [hp]
    change _ = positiveBreakingPreglue C w u R (stripParameter s, chordParameter (p.2 : ℝ))
    rw [show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  have hwin : |(s, (p.2 : ℝ)).1 - R / 2| < 1 := by
    change |s - R / 2| < 1
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨_, hw₁, _, hu₁⟩ := hW (s, (p.2 : ℝ)) p.2.property (le_of_lt hwin)
  rw [hstrip, hA.formula _ hz]
  unfold ChordFlowCoordinates.positiveFormula
  rw [C.positiveSplice_window w.map u.map hwin]
  refine Or.inr ⟨((p.2 : ℝ), _), ⟨p.2.property, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_cutoff_combination_lt hw₁ hu₁ _).le

end Positive

end JainFirst.Unconditional.ContinuationBreakingFrames
