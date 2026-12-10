module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# End-breaking preglues on an arbitrary exact tail

The retained homotopy is autonomous only beyond its two translated windows.
Its negative and positive tails begin at `-T` and `T + 1`, rather than the
fixed cutoffs used by the comparison pregluing theorem. This file extends
that theorem to those actual tails without translating the central solution
or changing the original preglue formula.

Both conclusions are the original `NegativeBreakingPreglueAt` and
`PositiveBreakingPreglueAt` certificates. They retain the same chord-flow
coordinates, central continuation map and autonomous component; the common
cutoff `2 * T + 4` places the literal splice in the original autonomous tail.
The proofs adapt the established at-length arguments from
`ContinuationBreakingPreglue.Main`, preserving their entire conclusion.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.HomotopyEndBreakingPreglue

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue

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

/-- The actual negative autonomous tail, including its compactified endpoint. -/
structure NegativeExactTail (K : ContinuationData form)
    (lower upper : ChordInterval → Set M) (P : StripData form)
    (L₀ L₁ : Set M) (T : ℝ) : Prop where
  coefficients : K.ExactOnStripData P (Iic (-T))
  lower_eq : ∀ c, (c = chordStart ∨ ∃ s : ℝ, s ≤ -T ∧ c = stripParameter s) →
    lower c = L₀
  upper_eq : ∀ c, (c = chordStart ∨ ∃ s : ℝ, s ≤ -T ∧ c = stripParameter s) →
    upper c = L₁

/-- The actual positive autonomous tail, including its compactified endpoint. -/
structure PositiveExactTail (K : ContinuationData form)
    (lower upper : ChordInterval → Set M) (P : StripData form)
    (L₀ L₁ : Set M) (T : ℝ) : Prop where
  coefficients : K.ExactOnStripData P (Ici (T + 1))
  lower_eq : ∀ c, (c = chordFinish ∨ ∃ s : ℝ, T + 1 ≤ s ∧ c = stripParameter s) →
    lower c = L₀
  upper_eq : ∀ c, (c = chordFinish ∨ ∃ s : ℝ, T + 1 ≤ s ∧ c = stripParameter s) →
    upper c = L₁

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The original negative certificate at a neck whose splice lies in the
actual negative tail. The centre, formula and component maps are unchanged. -/
theorem negativeBreakingPreglueAtLength_of_tail (T : ℝ) (hT : 0 ≤ T)
    (hcol : NegativeExactTail K lower upper P L₀ L₁ T)
    {R : ℝ} (hcut : 2 * T + 4 ≤ R)
    (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.negativeFormula w.map u.map R) (univ ×ˢ Width))
    (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      C.straight u.map (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight w.map (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (R / 2) z ∈
          C.chart.toOpenPartialHomeomorph.target) :
    NegativeBreakingPreglueAtLength C w u R := by
  have h4 : 4 ≤ R := by linarith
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
      have hz1 : z.1 ∈ Iic (-T) := mem_Iic.mpr (by linarith)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans
        ((continuationNativeResidual_eq_of_exact hcol.coefficients mL hz1).trans
          ((u.longitudinalShift R).equation z hz))

/-- One threshold for the original negative preglue, on the given exact
tail and with the original component representatives and full end paths. -/
theorem exists_negativeBreakingPreglueAt_of_tail (T : ℝ) (hT : 0 ≤ T)
    (hcol : NegativeExactTail K lower upper P L₀ L₁ T) :
    ∃ R₀ : ℝ, 2 * T + 4 ≤ R₀ ∧ NegativeBreakingPreglueAt C w u R₀ := by
  have hlimL := C.tendsto_straight_atTop u.map u.atInput
  have hlimR := C.tendsto_straight_atBot w.map w.atOutput
  obtain ⟨S, hS⟩ := eventually_atTop.mp (C.eventually_spliceGood (C.straight u.map)
    (C.straight w.map) (C.straight_smooth u.map u.smooth) (C.straight_smooth w.map w.smooth)
    hlimL hlimR)
  refine ⟨max (2 * T + 4) S, le_max_left _ _, ?_, fun R hR ↦ ?_⟩
  · have := le_max_left (2 * T + 4) S
    linarith
  · obtain ⟨hSmooth, hN⟩ := hS R ((le_max_right _ _).trans hR)
    exact negativeBreakingPreglueAtLength_of_tail C w u T hT hcol
      ((le_max_left _ _).trans hR) (hSmooth (R / 2)) hN

end Negative

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The original positive certificate at a neck whose splice lies in the
actual positive tail. The centre, formula and component maps are unchanged. -/
theorem positiveBreakingPreglueAtLength_of_tail (T : ℝ) (hT : 0 ≤ T)
    (hcol : PositiveExactTail K lower upper P L₀ L₁ T)
    {R : ℝ} (hcut : 2 * T + 4 ≤ R)
    (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.positiveFormula w.map u.map R) (univ ×ˢ Width))
    (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      C.straight w.map (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      C.straight u.map (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map) (R / 2) z ∈
          C.chart.toOpenPartialHomeomorph.target) :
    PositiveBreakingPreglueAtLength C w u R := by
  have h4 : 4 ≤ R := by linarith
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
      have hz1 : z.1 ∈ Ici (T + 1) := mem_Ici.mpr (by linarith)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans
        ((continuationNativeResidual_eq_of_exact hcol.coefficients mR hz1).trans
          ((u.longitudinalShift (-R)).equation z hz))
    · have hlt : z.1 < R / 2 - 1 := by linarith
      have he : stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap w.map := by
        filter_upwards [hopen.mem_nhds hz,
          continuous_fst.continuousAt.eventually_lt continuousAt_const hlt] with z' hz' hz''
        exact (hform z' (Ioo_subset_Icc_self hz')).trans (hfl z' (Ioo_subset_Icc_self hz') hz''.le)
      exact (continuationNativeResidual_eq_of_germ K _ _ he).trans (w.equation z hz)

/-- One threshold for the original positive preglue, on the given exact
tail and with the original component representatives and full end paths. -/
theorem exists_positiveBreakingPreglueAt_of_tail (T : ℝ) (hT : 0 ≤ T)
    (hcol : PositiveExactTail K lower upper P L₀ L₁ T) :
    ∃ R₀ : ℝ, 2 * T + 4 ≤ R₀ ∧ PositiveBreakingPreglueAt C w u R₀ := by
  have hlimL := C.tendsto_straight_atTop w.map w.atInput
  have hlimR := C.tendsto_straight_atBot u.map u.atOutput
  obtain ⟨S, hS⟩ := eventually_atTop.mp (C.eventually_spliceGood (C.straight w.map)
    (C.straight u.map) (C.straight_smooth w.map w.smooth) (C.straight_smooth u.map u.smooth)
    hlimL hlimR)
  refine ⟨max (2 * T + 4) S, le_max_left _ _, ?_, fun R hR ↦ ?_⟩
  · have := le_max_left (2 * T + 4) S
    linarith
  · obtain ⟨hSmooth, hN⟩ := hS R ((le_max_right _ _).trans hR)
    have hSmooth' : ContMDiffOn 𝓘(ℝ, Point) I ∞
        (C.positiveFormula w.map u.map R) (univ ×ˢ Width) := by
      refine (hSmooth (-(R / 2))).congr fun z _ ↦ ?_
      have e : z - (R / 2, 0) = z + (-(R / 2), 0) := by
        rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
      unfold ChordFlowCoordinates.positiveFormula ChordFlowCoordinates.positiveSplice
      rw [e]
    exact positiveBreakingPreglueAtLength_of_tail C w u T hT hcol
      ((le_max_left _ _).trans hR) hSmooth' hN

end Positive

end JainFirst.Unconditional.HomotopyEndBreakingPreglue
