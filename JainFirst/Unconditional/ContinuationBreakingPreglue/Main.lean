module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The continuation breaking preglue: the generic theorem

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

Fix a continuation datum `K` with boundary tracks `lower`, `upper`, exact on its negative collar
(`NegativeExactCollar K lower upper P L₀ L₁`) with the endpoint datum `P` and boundary sets `L₀`,
`L₁`, a matched chord `x : HamiltonianChord P L₀ L₁` with chord-flow coordinates
`C : ChordFlowCoordinates P L₀ L₁ x.val V` (chosen from `P` and `x` only), a fixed `K`-strip
`w : ContinuationStrip K lower upper input x.val` and an endpoint strip `u : Strip P x y`.

`negativeBreakingPreglue C w u : ℝ → C(Square, M)` is ONE family of compactified maps, defined for
every neck length `R`: the compactification (`compactifyStrip`) of the formula
`negativeFormula C w.map u.map R`, equal to the translate `compactStripShift R u.map` near
`chordStart` and to `w.map` near `chordFinish`. `exists_negativeBreakingPreglueAt` proves that some
threshold `R₀ ≥ 4` makes every clause of `NegativeBreakingPreglueAt` true for all `R ≥ R₀`:
the formula on the whole closed strip, smoothness, the neck in the one chart, the original outer
chords and boundary conditions, equality with `w` on the central region `s ≥ -(R/2) + 1` and with
`u(s+R,t)` beyond the splice `s ≤ -(R/2) - 1` (also on the compactified square), the splice window
`[-(R/2) - 1, -(R/2) + 1]` inside `K`'s identical collar, and `K`'s equation off the window.
Only `u` is translated; `w` is never moved. The positive breaking is symmetric
(`positiveBreakingPreglue`, `exists_positiveBreakingPreglueAt`) with `u(s-R,t)` and the window
`[R/2 - 1, R/2 + 1]`. Thresholds may be increased (`NegativeBreakingPreglueAt.mono`).

No decay, end jet, index, nonstationarity or regularity hypothesis is used: the splice needs only
the exact collar, the chord-flow coordinates and continuity of the compactified pieces.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}

/-! ## Negative breaking -/

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The raw compactified negative preglue: the translate `compactStripShift R u.map` at the
`chordStart` face, `w.map` at the `chordFinish` face, the preglue formula at finite points. -/
def negativeRaw (R : ℝ) : Square → M :=
  compactifyStrip (C.negativeFormula w.map u.map R) (compactStripShift R u.map) w.map

open scoped Classical in
/-- The one retained family of negative breaking preglues, a function of the neck length `R`.
For every `R` above the threshold of `exists_negativeBreakingPreglueAt` it is the raw
compactified formula `negativeRaw`. -/
def negativeBreakingPreglue (R : ℝ) : C(Square, M) :=
  if h : Continuous (negativeRaw C w u R) then ⟨negativeRaw C w u R, h⟩ else w.map

/-- Every clause of the recorded statement for the negative breaking preglue at one neck length
`R`. -/
structure NegativeBreakingPreglueAtLength (R : ℝ) : Prop where
  /-- The raw formula is continuous, so the retained map is literally the raw formula. -/
  continuous_raw : Continuous (negativeRaw C w u R)
  /-- The literal formula on the whole closed strip: the splice `chartPreglue` of the two
  straightened pieces in the retained chart, flowed forward. -/
  formula : ∀ z ∈ Floer.closedStrip,
    stripMap (negativeBreakingPreglue C w u R) z = C.negativeFormula w.map u.map R z
  smooth : ContMDiffOn 𝓘(ℝ, Point) I ∞
    (stripMap (negativeBreakingPreglue C w u R)) Floer.closedStrip
  /-- The buffered neck lies in the retained chart. -/
  neck_chart : ∀ z : Point, z.2 ∈ Width → |z.1 + R / 2| ≤ 2 →
    C.straight u.map (z + (R, 0)) ∈ C.chart.source ∧ C.straight w.map z ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (R / 2) (z + (R / 2, 0)) ∈
          C.chart.target
  /-- The original outer output chord (that of `u`). -/
  atOutput : ∀ t, negativeBreakingPreglue C w u R (chordStart, t) = y.val t
  /-- The original outer input chord (that of `w`). -/
  atInput : ∀ t, negativeBreakingPreglue C w u R (chordFinish, t) = input t
  /-- The original lower boundary condition of `K`. -/
  atLower : ∀ c, negativeBreakingPreglue C w u R (c, chordStart) ∈ lower c
  /-- The original upper boundary condition of `K`. -/
  atUpper : ∀ c, negativeBreakingPreglue C w u R (c, chordFinish) ∈ upper c
  /-- Equal to the fixed `K`-component on the central region. -/
  central : ∀ z ∈ Floer.closedStrip, -(R / 2) + 1 ≤ z.1 →
    stripMap (negativeBreakingPreglue C w u R) z = stripMap w.map z
  /-- Equal to `u(s+R,t)` beyond the splice. -/
  beyond : ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
    stripMap (negativeBreakingPreglue C w u R) z = stripMap u.map (z + (R, 0))
  /-- The central identification on the compactified square, including the `chordFinish` face. -/
  central_compact : ∀ p : Square, stripParameter (-(R / 2) + 1) ≤ p.1 →
    negativeBreakingPreglue C w u R p = w.map p
  /-- The beyond identification on the compactified square, including the `chordStart` face. -/
  beyond_compact : ∀ p : Square, p.1 ≤ stripParameter (-(R / 2) - 1) →
    negativeBreakingPreglue C w u R p = compactStripShift R u.map p
  /-- The splice window lies in `K`'s exact autonomous collar: coefficients … -/
  splice_exact : K.ExactOnStripData P (Icc (-(R / 2) - 1) (-(R / 2) + 1))
  /-- … and both boundary tracks. -/
  splice_tracks : ∀ s ∈ Icc (-(R / 2) - 1) (-(R / 2) + 1),
    s ≤ 0 ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁
  /-- Off the splice window the map solves `K`'s equation. -/
  off_splice : ∀ z ∈ Floer.openStrip, 1 < |z.1 + R / 2| →
    continuationNativeResidual K (negativeBreakingPreglue C w u R) z = 0

/-- The negative breaking preglue satisfies every recorded clause for all neck lengths `R ≥ R₀`. -/
structure NegativeBreakingPreglueAt (R₀ : ℝ) : Prop where
  four_le : 4 ≤ R₀
  at_length : ∀ R ≥ R₀, NegativeBreakingPreglueAtLength C w u R

variable {C w u}

/-- Thresholds may be increased without reselecting anything. -/
theorem NegativeBreakingPreglueAt.mono {R₀ R₁ : ℝ} (h : NegativeBreakingPreglueAt C w u R₀)
    (hR : R₀ ≤ R₁) : NegativeBreakingPreglueAt C w u R₁ :=
  ⟨h.four_le.trans hR, fun R hR' ↦ h.at_length R (hR.trans hR')⟩

variable (C w u)

/-- Every clause at one neck length `R ≥ 4` at which the splice is smooth and its neck lies in
the chart. -/
theorem negativeBreakingPreglueAtLength_of_good (hcol : NegativeExactCollar K lower upper P L₀ L₁)
    {R : ℝ} (h4 : 4 ≤ R)
    (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.negativeFormula w.map u.map R) (univ ×ˢ Width))
    (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      C.straight u.map (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight w.map (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (R / 2) z ∈
          C.chart.toOpenPartialHomeomorph.target) :
    NegativeBreakingPreglueAtLength C w u R := by
  set f := C.negativeFormula w.map u.map R with hf_def
  have hfl : ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
      f z = stripMap (compactStripShift R u.map) z := fun z _ hz ↦ by
    rw [hf_def, C.negativeFormula_left w.map u.map hz, stripMap_compactStripShift]
    exact congrArg (stripMap u.map) (Prod.ext rfl (add_zero _))
  have hfr : ∀ z ∈ Floer.closedStrip, -(R / 2) + 1 ≤ z.1 → f z = stripMap w.map z :=
    fun z _ hz ↦ C.negativeFormula_right w.map u.map hz
  have hfc : ContinuousOn f Floer.closedStrip :=
    hS.continuousOn.mono fun z hz ↦ ⟨mem_univ _, hz⟩
  have hcont : Continuous (negativeRaw C w u R) := continuous_compactifyStrip hfc hfl hfr
  have hcoe : ∀ p, negativeBreakingPreglue C w u R p = negativeRaw C w u R p := fun p ↦ by
    simp only [negativeBreakingPreglue, hcont, ↓reduceDIte]
    rfl
  have hform : ∀ z ∈ Floer.closedStrip, stripMap (negativeBreakingPreglue C w u R) z = f z :=
    fun z hz ↦ (hcoe _).trans (compactifyStrip_stripParameter _ _ _ hz)
  have hR0 : (0 : ℝ) ≤ R := by linarith
  -- the neck in the chart, at an arbitrary time
  have hneck (t : ℝ) (ht : t ∈ Width) : ∀ s ∈ Icc (-1 : ℝ) 1,
      C.straight u.map ((s, t) + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight w.map ((s, t) - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (R / 2) (s, t) ∈
          C.chart.toOpenPartialHomeomorph.target := fun s hs ↦
    hN (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩
  -- the neck boundary values
  have hneckLower : ∀ s ∈ Icc (-1 : ℝ) 1,
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight u.map)
        (C.straight w.map) (R / 2) (s, 0) ∈ L₀ := by
    refine chartPreglue_neck_mem _ _ _ _ _ L₀ C.lowerPlane C.lower_image (hneck 0 (by simp))
      (fun s' _ ↦ ?_) (fun s' hs' ↦ ?_)
    · rw [show ((s', (0 : ℝ)) + (R / 2, 0) : Point) = (s' + R / 2, 0) from Prod.ext rfl (add_zero 0),
        C.straight_lower, stripMap_lower]
      exact u.atLower _
    · rw [show ((s', (0 : ℝ)) - (R / 2, 0) : Point) = (s' - R / 2, 0) from Prod.ext rfl (sub_zero 0),
        C.straight_lower, stripMap_lower]
      have hw := w.atLower (stripParameter (s' - R / 2))
      rwa [hcol.lower_eq _ (Or.inr ⟨s' - R / 2, by linarith [hs'.2], rfl⟩)] at hw
  have hneckUpper : ∀ s ∈ Icc (-1 : ℝ) 1,
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight u.map)
        (C.straight w.map) (R / 2) (s, 1) ∈ C.flow 1 ⁻¹' L₁ := by
    refine chartPreglue_neck_mem _ _ _ _ _ _ C.upperPlane C.upper_image (hneck 1 (by simp))
      (fun s' _ ↦ ?_) (fun s' hs' ↦ ?_)
    · rw [show ((s', (1 : ℝ)) + (R / 2, 0) : Point) = (s' + R / 2, 1) from Prod.ext rfl (add_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
    · rw [show ((s', (1 : ℝ)) - (R / 2, 0) : Point) = (s' - R / 2, 1) from Prod.ext rfl (sub_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      apply C.back_mem_upper
      have hw := w.atUpper (stripParameter (s' - R / 2))
      rwa [hcol.upper_eq _ (Or.inr ⟨s' - R / 2, by linarith [hs'.2], rfl⟩)] at hw
  have hspliceAt (s t : ℝ) : C.negativeSplice w.map u.map R (s, t) =
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight u.map)
        (C.straight w.map) (R / 2) (s + R / 2, t) := by
    unfold ChordFlowCoordinates.negativeSplice
    rw [show ((s, t) + (R / 2, 0) : Point) = (s + R / 2, t) from Prod.ext rfl (add_zero t)]
  refine ⟨hcont, hform, (hS.mono fun z hz ↦ ⟨mem_univ _, hz⟩).congr hform, ?_, ?_, ?_, ?_, ?_,
    fun z hz h ↦ (hform z hz).trans (hfr z hz h),
    fun z hz h ↦ (hform z hz).trans (C.negativeFormula_left w.map u.map h),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_right hfr p hp),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_left hfl p hp),
    exactOnStripData_mono hcol.coefficients fun s hs ↦ mem_Iic.mpr (by linarith [hs.2]),
    fun s hs ↦ ⟨by linarith [hs.2], hcol.lower_eq _ (Or.inr ⟨s, by linarith [hs.2], rfl⟩),
      hcol.upper_eq _ (Or.inr ⟨s, by linarith [hs.2], rfl⟩)⟩, ?_⟩
  · -- the neck in the chart
    intro z hz2 hz
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    have hmem : z + (R / 2, 0) ∈ Icc (-2 : ℝ) 2 ×ˢ Width :=
      ⟨⟨by rw [Prod.fst_add]; linarith, by rw [Prod.fst_add]; linarith⟩,
        by simpa using hz2⟩
    obtain ⟨a₁, a₂, a₃⟩ := hN _ hmem
    have hzu : z + (R / 2, 0) + (R / 2, 0) = z + (R, 0) :=
      Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)
    rw [hzu] at a₁
    rw [add_sub_cancel_right] at a₂
    exact ⟨a₁, a₂, a₃⟩
  · intro t
    rw [hcoe]
    unfold negativeRaw
    rw [compactifyStrip_start, ← Strip.longitudinalShift_map]
    exact (u.longitudinalShift R).atOutput t
  · intro t
    rw [hcoe]
    unfold negativeRaw
    rw [compactifyStrip_finish]
    exact w.atInput t
  · intro c
    rw [hcoe]
    unfold negativeRaw
    rcases chordInterval_cases c with rfl | rfl | ⟨s, rfl⟩
    · rw [compactifyStrip_start, hcol.lower_eq chordStart (Or.inl rfl),
        ← Strip.longitudinalShift_map]
      exact (u.longitudinalShift R).atLower chordStart
    · rw [compactifyStrip_finish]
      exact w.atLower chordFinish
    · rw [compactifyStrip_finite]
      change f (s, 0) ∈ lower (stripParameter s)
      by_cases hs1 : s ≤ -(R / 2) - 1
      · rw [hf_def, C.negativeFormula_left w.map u.map (z := (s, 0)) hs1,
          show ((s, (0 : ℝ)) + (R, 0) : Point) = (s + R, 0) from Prod.ext rfl (add_zero 0),
          stripMap_lower, hcol.lower_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
        exact u.atLower _
      by_cases hs2 : -(R / 2) + 1 ≤ s
      · rw [hf_def, C.negativeFormula_right w.map u.map (z := (s, 0)) hs2, stripMap_lower]
        exact w.atLower _
      have hs1' := not_le.mp hs1
      have hs2' := not_le.mp hs2
      rw [hcol.lower_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
      change C.flow 0 (C.negativeSplice w.map u.map R (s, 0)) ∈ L₀
      rw [C.flow_zero, hspliceAt]
      exact hneckLower (s + R / 2) ⟨by linarith, by linarith⟩
  · intro c
    rw [hcoe]
    unfold negativeRaw
    rcases chordInterval_cases c with rfl | rfl | ⟨s, rfl⟩
    · rw [compactifyStrip_start, hcol.upper_eq chordStart (Or.inl rfl),
        ← Strip.longitudinalShift_map]
      exact (u.longitudinalShift R).atUpper chordStart
    · rw [compactifyStrip_finish]
      exact w.atUpper chordFinish
    · rw [compactifyStrip_finite]
      change f (s, 1) ∈ upper (stripParameter s)
      by_cases hs1 : s ≤ -(R / 2) - 1
      · rw [hf_def, C.negativeFormula_left w.map u.map (z := (s, 1)) hs1,
          show ((s, (1 : ℝ)) + (R, 0) : Point) = (s + R, 1) from Prod.ext rfl (add_zero 1),
          stripMap_upper, hcol.upper_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
        exact u.atUpper _
      by_cases hs2 : -(R / 2) + 1 ≤ s
      · rw [hf_def, C.negativeFormula_right w.map u.map (z := (s, 1)) hs2, stripMap_upper]
        exact w.atUpper _
      have hs1' := not_le.mp hs1
      have hs2' := not_le.mp hs2
      rw [hcol.upper_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
      change C.flow 1 (C.negativeSplice w.map u.map R (s, 1)) ∈ L₁
      rw [hspliceAt]
      exact hneckUpper (s + R / 2) ⟨by linarith, by linarith⟩
  · -- off the splice window
    intro z hz h
    have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
    rcases lt_abs.mp h with h1 | h1
    · have hlt : -(R / 2) + 1 < z.1 := by linarith
      have he : stripMap (negativeBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap w.map := by
        filter_upwards [hopen.mem_nhds hz,
          continuousAt_const.eventually_lt continuous_fst.continuousAt hlt] with z' hz' hz''
        exact (hform z' (Ioo_subset_Icc_self hz')).trans (hfr z' (Ioo_subset_Icc_self hz') hz''.le)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans (w.equation z hz)
    · have hlt : z.1 < -(R / 2) - 1 := by linarith
      let mL : C(Square, M) := (u.longitudinalShift R).map
      have he : stripMap (negativeBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap mL := by
        filter_upwards [hopen.mem_nhds hz,
          continuous_fst.continuousAt.eventually_lt continuousAt_const hlt] with z' hz' hz''
        rw [hform z' (Ioo_subset_Icc_self hz'), hfl z' (Ioo_subset_Icc_self hz') hz''.le]
        simp only [mL, Strip.longitudinalShift_map]
      have hz1 : z.1 ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans
        ((continuationNativeResidual_eq_of_exact hcol.coefficients mL hz1).trans
          ((u.longitudinalShift R).equation z hz))

/-- **The negative continuation breaking preglue.** For an exact negative collar, chord-flow
coordinates at the matched chord, a fixed `K`-strip `w` and an endpoint strip `u` matched at that
chord, one threshold `R₀ ≥ 4` makes the retained family satisfy every recorded clause for all
`R ≥ R₀`. -/
theorem exists_negativeBreakingPreglueAt (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ R₀ : ℝ, NegativeBreakingPreglueAt C w u R₀ := by
  have hlimL := C.tendsto_straight_atTop u.map u.atInput
  have hlimR := C.tendsto_straight_atBot w.map w.atOutput
  obtain ⟨T, hT⟩ := eventually_atTop.mp (C.eventually_spliceGood (C.straight u.map)
    (C.straight w.map) (C.straight_smooth u.map u.smooth) (C.straight_smooth w.map w.smooth)
    hlimL hlimR)
  refine ⟨max 4 T, le_max_left _ _, fun R hR ↦ ?_⟩
  obtain ⟨hS, hN⟩ := hT R ((le_max_right _ _).trans hR)
  exact negativeBreakingPreglueAtLength_of_good C w u hcol ((le_max_left _ _).trans hR)
    (hS (R / 2)) hN

end Negative

/-! ## Positive breaking -/

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The raw compactified positive preglue: `w.map` at the `chordStart` face, the translate
`compactStripShift (-R) u.map` at the `chordFinish` face, the preglue formula at finite points. -/
def positiveRaw (R : ℝ) : Square → M :=
  compactifyStrip (C.positiveFormula w.map u.map R) w.map (compactStripShift (-R) u.map)

open scoped Classical in
/-- The one retained family of positive breaking preglues, a function of the neck length `R`.
For every `R` above the threshold of `exists_positiveBreakingPreglueAt` it is the raw
compactified formula `positiveRaw`. -/
def positiveBreakingPreglue (R : ℝ) : C(Square, M) :=
  if h : Continuous (positiveRaw C w u R) then ⟨positiveRaw C w u R, h⟩ else w.map

/-- Every clause of the recorded statement for the positive breaking preglue at one neck length
`R`. -/
structure PositiveBreakingPreglueAtLength (R : ℝ) : Prop where
  /-- The raw formula is continuous, so the retained map is literally the raw formula. -/
  continuous_raw : Continuous (positiveRaw C w u R)
  /-- The literal formula on the whole closed strip: the splice `chartPreglue` of the two
  straightened pieces in the retained chart, flowed forward. -/
  formula : ∀ z ∈ Floer.closedStrip,
    stripMap (positiveBreakingPreglue C w u R) z = C.positiveFormula w.map u.map R z
  smooth : ContMDiffOn 𝓘(ℝ, Point) I ∞
    (stripMap (positiveBreakingPreglue C w u R)) Floer.closedStrip
  /-- The buffered neck lies in the retained chart. -/
  neck_chart : ∀ z : Point, z.2 ∈ Width → |z.1 - R / 2| ≤ 2 →
    C.straight w.map z ∈ C.chart.source ∧ C.straight u.map (z - (R, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map) (R / 2) (z - (R / 2, 0)) ∈
          C.chart.target
  /-- The original outer output chord (that of `w`). -/
  atOutput : ∀ t, positiveBreakingPreglue C w u R (chordStart, t) = output t
  /-- The original outer input chord (that of `u`). -/
  atInput : ∀ t, positiveBreakingPreglue C w u R (chordFinish, t) = y.val t
  /-- The original lower boundary condition of `K`. -/
  atLower : ∀ c, positiveBreakingPreglue C w u R (c, chordStart) ∈ lower c
  /-- The original upper boundary condition of `K`. -/
  atUpper : ∀ c, positiveBreakingPreglue C w u R (c, chordFinish) ∈ upper c
  /-- Equal to the fixed `K`-component on the central region. -/
  central : ∀ z ∈ Floer.closedStrip, z.1 ≤ R / 2 - 1 →
    stripMap (positiveBreakingPreglue C w u R) z = stripMap w.map z
  /-- Equal to `u(s-R,t)` beyond the splice. -/
  beyond : ∀ z ∈ Floer.closedStrip, R / 2 + 1 ≤ z.1 →
    stripMap (positiveBreakingPreglue C w u R) z = stripMap u.map (z - (R, 0))
  /-- The central identification on the compactified square, including the `chordStart` face. -/
  central_compact : ∀ p : Square, p.1 ≤ stripParameter (R / 2 - 1) →
    positiveBreakingPreglue C w u R p = w.map p
  /-- The beyond identification on the compactified square, including the `chordFinish` face. -/
  beyond_compact : ∀ p : Square, stripParameter (R / 2 + 1) ≤ p.1 →
    positiveBreakingPreglue C w u R p = compactStripShift (-R) u.map p
  /-- The splice window lies in `K`'s exact autonomous collar: coefficients … -/
  splice_exact : K.ExactOnStripData P (Icc (R / 2 - 1) (R / 2 + 1))
  /-- … and both boundary tracks. -/
  splice_tracks : ∀ s ∈ Icc (R / 2 - 1) (R / 2 + 1),
    1 ≤ s ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁
  /-- Off the splice window the map solves `K`'s equation. -/
  off_splice : ∀ z ∈ Floer.openStrip, 1 < |z.1 - R / 2| →
    continuationNativeResidual K (positiveBreakingPreglue C w u R) z = 0

/-- The positive breaking preglue satisfies every recorded clause for all neck lengths `R ≥ R₀`. -/
structure PositiveBreakingPreglueAt (R₀ : ℝ) : Prop where
  four_le : 4 ≤ R₀
  at_length : ∀ R ≥ R₀, PositiveBreakingPreglueAtLength C w u R

variable {C w u}

/-- Thresholds may be increased without reselecting anything. -/
theorem PositiveBreakingPreglueAt.mono {R₀ R₁ : ℝ} (h : PositiveBreakingPreglueAt C w u R₀)
    (hR : R₀ ≤ R₁) : PositiveBreakingPreglueAt C w u R₁ :=
  ⟨h.four_le.trans hR, fun R hR' ↦ h.at_length R (hR.trans hR')⟩

variable (C w u)

/-- Every clause at one neck length `R ≥ 4` at which the splice is smooth and its neck lies in
the chart. -/
theorem positiveBreakingPreglueAtLength_of_good (hcol : PositiveExactCollar K lower upper P L₀ L₁)
    {R : ℝ} (h4 : 4 ≤ R)
    (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.positiveFormula w.map u.map R) (univ ×ˢ Width))
    (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      C.straight w.map (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight u.map (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map) (R / 2) z ∈
          C.chart.toOpenPartialHomeomorph.target) :
    PositiveBreakingPreglueAtLength C w u R := by
  set f := C.positiveFormula w.map u.map R with hf_def
  have hfl : ∀ z ∈ Floer.closedStrip, z.1 ≤ R / 2 - 1 → f z = stripMap w.map z :=
    fun z _ hz ↦ C.positiveFormula_left w.map u.map hz
  have hfr : ∀ z ∈ Floer.closedStrip, R / 2 + 1 ≤ z.1 →
      f z = stripMap (compactStripShift (-R) u.map) z := fun z _ hz ↦ by
    rw [hf_def, C.positiveFormula_right w.map u.map hz, stripMap_compactStripShift]
    exact congrArg (stripMap u.map) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
  have hfc : ContinuousOn f Floer.closedStrip :=
    hS.continuousOn.mono fun z hz ↦ ⟨mem_univ _, hz⟩
  have hcont : Continuous (positiveRaw C w u R) := continuous_compactifyStrip hfc hfl hfr
  have hcoe : ∀ p, positiveBreakingPreglue C w u R p = positiveRaw C w u R p := fun p ↦ by
    simp only [positiveBreakingPreglue, hcont, ↓reduceDIte]
    rfl
  have hform : ∀ z ∈ Floer.closedStrip, stripMap (positiveBreakingPreglue C w u R) z = f z :=
    fun z hz ↦ (hcoe _).trans (compactifyStrip_stripParameter _ _ _ hz)
  have hneck (t : ℝ) (ht : t ∈ Width) : ∀ s ∈ Icc (-1 : ℝ) 1,
      C.straight w.map ((s, t) + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight u.map ((s, t) - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map) (R / 2) (s, t) ∈
          C.chart.toOpenPartialHomeomorph.target := fun s hs ↦
    hN (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩
  have hneckLower : ∀ s ∈ Icc (-1 : ℝ) 1,
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight w.map)
        (C.straight u.map) (R / 2) (s, 0) ∈ L₀ := by
    refine chartPreglue_neck_mem _ _ _ _ _ L₀ C.lowerPlane C.lower_image (hneck 0 (by simp))
      (fun s' hs' ↦ ?_) (fun s' _ ↦ ?_)
    · rw [show ((s', (0 : ℝ)) + (R / 2, 0) : Point) = (s' + R / 2, 0) from Prod.ext rfl (add_zero 0),
        C.straight_lower, stripMap_lower]
      have hw := w.atLower (stripParameter (s' + R / 2))
      rwa [hcol.lower_eq _ (Or.inr ⟨s' + R / 2, by linarith [hs'.1], rfl⟩)] at hw
    · rw [show ((s', (0 : ℝ)) - (R / 2, 0) : Point) = (s' - R / 2, 0) from Prod.ext rfl (sub_zero 0),
        C.straight_lower, stripMap_lower]
      exact u.atLower _
  have hneckUpper : ∀ s ∈ Icc (-1 : ℝ) 1,
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight w.map)
        (C.straight u.map) (R / 2) (s, 1) ∈ C.flow 1 ⁻¹' L₁ := by
    refine chartPreglue_neck_mem _ _ _ _ _ _ C.upperPlane C.upper_image (hneck 1 (by simp))
      (fun s' hs' ↦ ?_) (fun s' _ ↦ ?_)
    · rw [show ((s', (1 : ℝ)) + (R / 2, 0) : Point) = (s' + R / 2, 1) from Prod.ext rfl (add_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      apply C.back_mem_upper
      have hw := w.atUpper (stripParameter (s' + R / 2))
      rwa [hcol.upper_eq _ (Or.inr ⟨s' + R / 2, by linarith [hs'.1], rfl⟩)] at hw
    · rw [show ((s', (1 : ℝ)) - (R / 2, 0) : Point) = (s' - R / 2, 1) from Prod.ext rfl (sub_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (u.atUpper _)
  have hspliceAt (s t : ℝ) : C.positiveSplice w.map u.map R (s, t) =
      StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight w.map)
        (C.straight u.map) (R / 2) (s - R / 2, t) := by
    unfold ChordFlowCoordinates.positiveSplice
    rw [show ((s, t) - (R / 2, 0) : Point) = (s - R / 2, t) from Prod.ext rfl (sub_zero t)]
  refine ⟨hcont, hform, (hS.mono fun z hz ↦ ⟨mem_univ _, hz⟩).congr hform, ?_, ?_, ?_, ?_, ?_,
    fun z hz h ↦ (hform z hz).trans (hfl z hz h),
    fun z hz h ↦ (hform z hz).trans (C.positiveFormula_right w.map u.map h),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_left hfl p hp),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_right hfr p hp),
    exactOnStripData_mono hcol.coefficients fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]),
    fun s hs ↦ ⟨by linarith [hs.1], hcol.lower_eq _ (Or.inr ⟨s, by linarith [hs.1], rfl⟩),
      hcol.upper_eq _ (Or.inr ⟨s, by linarith [hs.1], rfl⟩)⟩, ?_⟩
  · intro z hz2 hz
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    have hmem : z - (R / 2, 0) ∈ Icc (-2 : ℝ) 2 ×ˢ Width :=
      ⟨⟨by rw [Prod.fst_sub]; linarith, by rw [Prod.fst_sub]; linarith⟩,
        by simpa using hz2⟩
    obtain ⟨a₁, a₂, a₃⟩ := hN _ hmem
    have hzu : z - (R / 2, 0) - (R / 2, 0) = z - (R, 0) :=
      Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)
    rw [sub_add_cancel] at a₁
    rw [hzu] at a₂
    exact ⟨a₁, a₂, a₃⟩
  · intro t
    rw [hcoe]
    unfold positiveRaw
    rw [compactifyStrip_start]
    exact w.atOutput t
  · intro t
    rw [hcoe]
    unfold positiveRaw
    rw [compactifyStrip_finish, ← Strip.longitudinalShift_map]
    exact (u.longitudinalShift (-R)).atInput t
  · intro c
    rw [hcoe]
    unfold positiveRaw
    rcases chordInterval_cases c with rfl | rfl | ⟨s, rfl⟩
    · rw [compactifyStrip_start]
      exact w.atLower chordStart
    · rw [compactifyStrip_finish, hcol.lower_eq chordFinish (Or.inl rfl),
        ← Strip.longitudinalShift_map]
      exact (u.longitudinalShift (-R)).atLower chordFinish
    · rw [compactifyStrip_finite]
      change f (s, 0) ∈ lower (stripParameter s)
      by_cases hs1 : R / 2 + 1 ≤ s
      · rw [hf_def, C.positiveFormula_right w.map u.map (z := (s, 0)) hs1,
          show ((s, (0 : ℝ)) - (R, 0) : Point) = (s - R, 0) from Prod.ext rfl (sub_zero 0),
          stripMap_lower, hcol.lower_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
        exact u.atLower _
      by_cases hs2 : s ≤ R / 2 - 1
      · rw [hf_def, C.positiveFormula_left w.map u.map (z := (s, 0)) hs2, stripMap_lower]
        exact w.atLower _
      have hs1' := not_le.mp hs1
      have hs2' := not_le.mp hs2
      rw [hcol.lower_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
      change C.flow 0 (C.positiveSplice w.map u.map R (s, 0)) ∈ L₀
      rw [C.flow_zero, hspliceAt]
      exact hneckLower (s - R / 2) ⟨by linarith, by linarith⟩
  · intro c
    rw [hcoe]
    unfold positiveRaw
    rcases chordInterval_cases c with rfl | rfl | ⟨s, rfl⟩
    · rw [compactifyStrip_start]
      exact w.atUpper chordStart
    · rw [compactifyStrip_finish, hcol.upper_eq chordFinish (Or.inl rfl),
        ← Strip.longitudinalShift_map]
      exact (u.longitudinalShift (-R)).atUpper chordFinish
    · rw [compactifyStrip_finite]
      change f (s, 1) ∈ upper (stripParameter s)
      by_cases hs1 : R / 2 + 1 ≤ s
      · rw [hf_def, C.positiveFormula_right w.map u.map (z := (s, 1)) hs1,
          show ((s, (1 : ℝ)) - (R, 0) : Point) = (s - R, 1) from Prod.ext rfl (sub_zero 1),
          stripMap_upper, hcol.upper_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
        exact u.atUpper _
      by_cases hs2 : s ≤ R / 2 - 1
      · rw [hf_def, C.positiveFormula_left w.map u.map (z := (s, 1)) hs2, stripMap_upper]
        exact w.atUpper _
      have hs1' := not_le.mp hs1
      have hs2' := not_le.mp hs2
      rw [hcol.upper_eq _ (Or.inr ⟨s, by linarith, rfl⟩)]
      change C.flow 1 (C.positiveSplice w.map u.map R (s, 1)) ∈ L₁
      rw [hspliceAt]
      exact hneckUpper (s - R / 2) ⟨by linarith, by linarith⟩
  · intro z hz h
    have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
    rcases lt_abs.mp h with h1 | h1
    · have hlt : R / 2 + 1 < z.1 := by linarith
      let mR : C(Square, M) := (u.longitudinalShift (-R)).map
      have he : stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap mR := by
        filter_upwards [hopen.mem_nhds hz,
          continuousAt_const.eventually_lt continuous_fst.continuousAt hlt] with z' hz' hz''
        rw [hform z' (Ioo_subset_Icc_self hz'), hfr z' (Ioo_subset_Icc_self hz') hz''.le]
        simp only [mR, Strip.longitudinalShift_map]
      have hz1 : z.1 ∈ Ici (1 : ℝ) := mem_Ici.mpr (by linarith)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans
        ((continuationNativeResidual_eq_of_exact hcol.coefficients mR hz1).trans
          ((u.longitudinalShift (-R)).equation z hz))
    · have hlt : z.1 < R / 2 - 1 := by linarith
      have he : stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap w.map := by
        filter_upwards [hopen.mem_nhds hz,
          continuous_fst.continuousAt.eventually_lt continuousAt_const hlt] with z' hz' hz''
        exact (hform z' (Ioo_subset_Icc_self hz')).trans (hfl z' (Ioo_subset_Icc_self hz') hz''.le)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans (w.equation z hz)

/-- **The positive continuation breaking preglue.** For an exact positive collar, chord-flow
coordinates at the matched chord, a fixed `K`-strip `w` and an endpoint strip `u` matched at that
chord, one threshold `R₀ ≥ 4` makes the retained family satisfy every recorded clause for all
`R ≥ R₀`. -/
theorem exists_positiveBreakingPreglueAt (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ R₀ : ℝ, PositiveBreakingPreglueAt C w u R₀ := by
  have hlimL := C.tendsto_straight_atTop w.map w.atInput
  have hlimR := C.tendsto_straight_atBot u.map u.atOutput
  obtain ⟨T, hT⟩ := eventually_atTop.mp (C.eventually_spliceGood (C.straight w.map)
    (C.straight u.map) (C.straight_smooth w.map w.smooth) (C.straight_smooth u.map u.smooth)
    hlimL hlimR)
  refine ⟨max 4 T, le_max_left _ _, fun R hR ↦ ?_⟩
  obtain ⟨hS, hN⟩ := hT R ((le_max_right _ _).trans hR)
  have hS' : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.positiveFormula w.map u.map R) (univ ×ˢ Width) := by
    refine (hS (-(R / 2))).congr fun z _ ↦ ?_
    have e : z - (R / 2, 0) = z + (-(R / 2), 0) := by
      rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    unfold ChordFlowCoordinates.positiveFormula ChordFlowCoordinates.positiveSplice
    rw [e]
  exact positiveBreakingPreglueAtLength_of_good C w u hcol ((le_max_left _ _).trans hR) hS' hN

end Positive

end JainFirst.Unconditional.ContinuationBreakingPreglue
