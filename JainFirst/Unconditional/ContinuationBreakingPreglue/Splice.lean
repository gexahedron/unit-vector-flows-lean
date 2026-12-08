module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The straightened splice of a continuation breaking

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

In the retained chord-flow coordinates `C` the two pieces of a breaking are moved back to time `0`
(`C.straight`), spliced by `StripGluing.chartPreglue` in the one chart `C.chart` with the fixed
TauCeti cutoff `TauCeti.Floer.pregluingCutoff`, and flowed forward again by `C.flow`.

* Negative breaking: `negativeSplice C w u R z = chartPreglue C.chart (C.straight u) (C.straight w)
  (R/2) (z + (R/2, 0))`; the splice window is `[-(R/2) - 1, -(R/2) + 1]`; left of it the formula is
  `u(s+R,t)` (`negativeFormula_left`), right of it the formula is `w(s,t)` (`negativeFormula_right`);
  on the window it is the explicit cutoff combination (`negativeSplice_window`).
* Positive breaking: `positiveSplice C w u R z = chartPreglue C.chart (C.straight w) (C.straight u)
  (R/2) (z - (R/2, 0))`; window `[R/2 - 1, R/2 + 1]`; left of it `w(s,t)`, right of it `u(s-R,t)`.
* `eventually_spliceGood`: for all large `R`, the formula is smooth on the closed strip for every
  offset, and the whole buffered neck lies in the chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}

/-- The lower side of a compactified map in strip coordinates. -/
theorem stripMap_lower {N : Type} [TopologicalSpace N] (m : C(Square, N)) (s : ℝ) :
    stripMap m (s, 0) = m (stripParameter s, chordStart) := by
  change m (stripParameter s, chordParameter 0) = m (stripParameter s, chordStart)
  rw [show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one]

/-- The upper side of a compactified map in strip coordinates. -/
theorem stripMap_upper {N : Type} [TopologicalSpace N] (m : C(Square, N)) (s : ℝ) :
    stripMap m (s, 1) = m (stripParameter s, chordFinish) := by
  change m (stripParameter s, chordParameter 1) = m (stripParameter s, chordFinish)
  rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_right zero_le_one]

/-- Every compactified length coordinate is an end or a finite point. -/
theorem chordInterval_cases (c : ChordInterval) :
    c = chordStart ∨ c = chordFinish ∨ ∃ s : ℝ, c = stripParameter s := by
  by_cases h : (c : ℝ) ∈ Ioo (0 : ℝ) 1
  · exact Or.inr (Or.inr ⟨_, eq_stripParameter_of_mem_Ioo c h⟩)
  rcases le_or_gt (c : ℝ) 0 with h0 | h0
  · exact Or.inl (Subtype.ext (le_antisymm h0 c.2.1))
  · exact Or.inr (Or.inl (Subtype.ext (le_antisymm c.2.2 (not_lt.mp fun h1 ↦ h ⟨h0, h1⟩))))

namespace ChordFlowCoordinates

variable (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- The straightened splice of a negative breaking: the moved-back endpoint strip `u` on the left
(translated by `R`), the moved-back continuation strip `w` on the right, glued in the one chart with
the fixed cutoff on the window `[-(R/2) - 1, -(R/2) + 1]`. -/
def negativeSplice (w u : C(Square, M)) (R : ℝ) (z : Point) : M :=
  StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight u) (C.straight w) (R / 2)
    (z + (R / 2, 0))

/-- The negative preglue formula on the strip: the straightened splice flowed forward to time `t`. -/
def negativeFormula (w u : C(Square, M)) (R : ℝ) (z : Point) : M :=
  C.flow z.2 (C.negativeSplice w u R z)

/-- The straightened splice of a positive breaking: the moved-back continuation strip `w` on the
left, the moved-back endpoint strip `u` on the right (translated by `-R`), glued in the one chart
with the fixed cutoff on the window `[R/2 - 1, R/2 + 1]`. -/
def positiveSplice (w u : C(Square, M)) (R : ℝ) (z : Point) : M :=
  StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight w) (C.straight u) (R / 2)
    (z - (R / 2, 0))

/-- The positive preglue formula on the strip: the straightened splice flowed forward to time `t`. -/
def positiveFormula (w u : C(Square, M)) (R : ℝ) (z : Point) : M :=
  C.flow z.2 (C.positiveSplice w u R z)

variable (w u : C(Square, M)) {R : ℝ} {z : Point}

/-- Left of the negative window the splice is the moved-back translate `û(s+R,t)`. -/
theorem negativeSplice_left (hz : z.1 ≤ -(R / 2) - 1) :
    C.negativeSplice w u R z = C.straight u (z + (R, 0)) := by
  unfold negativeSplice
  have hz' : (z + (R / 2, 0)).1 ≤ (-1 : ℝ) := by
    rw [Prod.fst_add]
    linarith
  rw [StripGluing.chartPreglue_left _ _ _ hz']
  congr 1
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)

/-- Right of the negative window the splice is the moved-back continuation strip `ŵ(s,t)`. -/
theorem negativeSplice_right (hz : -(R / 2) + 1 ≤ z.1) :
    C.negativeSplice w u R z = C.straight w z := by
  unfold negativeSplice
  have hz' : (1 : ℝ) ≤ (z + (R / 2, 0)).1 := by
    rw [Prod.fst_add]
    linarith
  rw [StripGluing.chartPreglue_right _ _ _ hz', add_sub_cancel_right]

/-- Left of the negative window the preglue formula is the translate `u(s+R,t)`. -/
theorem negativeFormula_left (hz : z.1 ≤ -(R / 2) - 1) :
    C.negativeFormula w u R z = stripMap u (z + (R, 0)) := by
  unfold negativeFormula
  rw [C.negativeSplice_left w u hz]
  unfold straight
  have h2 : (z + (R, 0)).2 = z.2 := by simp
  rw [h2, C.flow_back]

/-- Right of the negative window the preglue formula is the continuation strip `w(s,t)`. -/
theorem negativeFormula_right (hz : -(R / 2) + 1 ≤ z.1) :
    C.negativeFormula w u R z = stripMap w z := by
  unfold negativeFormula
  rw [C.negativeSplice_right w u hz]
  exact C.flow_back _ _

/-- On the negative window the splice is the explicit chart combination with the fixed cutoff,
on the whole open window (no chart condition is needed for this identity). -/
theorem negativeSplice_window (hz : |z.1 + R / 2| < 1) :
    C.negativeSplice w u R z = C.chart.toOpenPartialHomeomorph.symm
      (TauCeti.Floer.pregluingCutoff (z.1 + R / 2) • C.chart (C.straight u (z + (R, 0))) +
        TauCeti.Floer.pregluingCutoff (-(z.1 + R / 2)) • C.chart (C.straight w z)) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
  have hl : ¬ (z + (R / 2, 0)).1 ≤ (-1 : ℝ) := by
    rw [Prod.fst_add]
    linarith
  have hr : ¬ (1 : ℝ) ≤ (z + (R / 2, 0)).1 := by
    rw [Prod.fst_add]
    linarith
  have hzu : z + (R / 2, 0) + (R / 2, 0) = z + (R, 0) :=
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)
  have hzw : z + (R / 2, 0) - (R / 2, 0) = z := add_sub_cancel_right _ _
  unfold negativeSplice
  simp only [StripGluing.chartPreglue, hl, hr, ↓reduceIte, TauCeti.Floer.preglue, comp_apply,
    sub_zero, zero_add, hzu, hzw]
  rfl

/-- Left of the positive window the splice is the moved-back continuation strip `ŵ(s,t)`. -/
theorem positiveSplice_left (hz : z.1 ≤ R / 2 - 1) :
    C.positiveSplice w u R z = C.straight w z := by
  unfold positiveSplice
  have hz' : (z - (R / 2, 0)).1 ≤ (-1 : ℝ) := by
    rw [Prod.fst_sub]
    linarith
  rw [StripGluing.chartPreglue_left _ _ _ hz', sub_add_cancel]

/-- Right of the positive window the splice is the moved-back translate `û(s-R,t)`. -/
theorem positiveSplice_right (hz : R / 2 + 1 ≤ z.1) :
    C.positiveSplice w u R z = C.straight u (z - (R, 0)) := by
  unfold positiveSplice
  have hz' : (1 : ℝ) ≤ (z - (R / 2, 0)).1 := by
    rw [Prod.fst_sub]
    linarith
  rw [StripGluing.chartPreglue_right _ _ _ hz']
  congr 1
  exact Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)

/-- Left of the positive window the preglue formula is the continuation strip `w(s,t)`. -/
theorem positiveFormula_left (hz : z.1 ≤ R / 2 - 1) :
    C.positiveFormula w u R z = stripMap w z := by
  unfold positiveFormula
  rw [C.positiveSplice_left w u hz]
  exact C.flow_back _ _

/-- Right of the positive window the preglue formula is the translate `u(s-R,t)`. -/
theorem positiveFormula_right (hz : R / 2 + 1 ≤ z.1) :
    C.positiveFormula w u R z = stripMap u (z - (R, 0)) := by
  unfold positiveFormula
  rw [C.positiveSplice_right w u hz]
  unfold straight
  have h2 : (z - (R, 0)).2 = z.2 := by simp
  rw [h2, C.flow_back]

/-- On the positive window the splice is the explicit chart combination with the fixed cutoff,
on the whole open window (no chart condition is needed for this identity). -/
theorem positiveSplice_window (hz : |z.1 - R / 2| < 1) :
    C.positiveSplice w u R z = C.chart.toOpenPartialHomeomorph.symm
      (TauCeti.Floer.pregluingCutoff (z.1 - R / 2) • C.chart (C.straight w z) +
        TauCeti.Floer.pregluingCutoff (-(z.1 - R / 2)) • C.chart (C.straight u (z - (R, 0)))) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
  have hl : ¬ (z - (R / 2, 0)).1 ≤ (-1 : ℝ) := by
    rw [Prod.fst_sub]
    linarith
  have hr : ¬ (1 : ℝ) ≤ (z - (R / 2, 0)).1 := by
    rw [Prod.fst_sub]
    linarith
  have hzw : z - (R / 2, 0) + (R / 2, 0) = z := sub_add_cancel _ _
  have hzu : z - (R / 2, 0) - (R / 2, 0) = z - (R, 0) :=
    Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)
  unfold positiveSplice
  simp only [StripGluing.chartPreglue, hl, hr, ↓reduceIte, TauCeti.Floer.preglue, comp_apply,
    sub_zero, zero_add, hzu, hzw]
  rfl

/-- For all large `R` the forward-flowed splice of two smooth straightened pieces with the common
limit `γ 0` is smooth on the closed strip, for EVERY offset `c`, and the whole buffered neck lies in
the chart. -/
theorem eventually_spliceGood (A_L A_R : Point → M)
    (hL : ContMDiffOn 𝓘(ℝ, Point) I ∞ A_L (univ ×ˢ Width))
    (hR : ContMDiffOn 𝓘(ℝ, Point) I ∞ A_R (univ ×ˢ Width))
    (hlimL : Tendsto A_L (atTop ×ˢ 𝓟 Width) (𝓝 (γ chordStart)))
    (hlimR : Tendsto A_R (atBot ×ˢ 𝓟 Width) (𝓝 (γ chordStart))) :
    ∀ᶠ R : ℝ in atTop,
      (∀ c : ℝ, ContMDiffOn 𝓘(ℝ, Point) I ∞
        (fun z ↦ C.flow z.2 (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph A_L A_R
          (R / 2) (z + (c, 0)))) (univ ×ˢ Width)) ∧
      ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
        A_L (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
        A_R (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
        TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ A_L)
          (C.chart.toOpenPartialHomeomorph ∘ A_R) (R / 2) z ∈
            C.chart.toOpenPartialHomeomorph.target := by
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hS := hhalf.eventually (StripGluing.eventually_contMDiffOn_chartPreglue C.chart
    C.center_mem C.center_zero hL hR hlimL hlimR)
  have hN := hhalf.eventually (StripGluing.eventually_commonChart_preglue_mem_target
    C.chart.toOpenPartialHomeomorph C.center_mem C.center_zero hlimL hlimR)
  filter_upwards [hS, hN] with R hRS hRN
  refine ⟨fun c ↦ ?_, hRN⟩
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) := contDiff_snd.contMDiff
  have hshift : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (fun z : Point ↦ StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph A_L A_R (R / 2)
        (z + (c, 0))) (univ ×ˢ Width) :=
    hRS.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  exact C.flow_smooth.comp_contMDiffOn (ht.contMDiffOn.prodMk hshift)

/-- The moved-back endpoint strip converges to the chord start at the end whose face is the
matched chord `γ` (`chordFinish` face). -/
theorem tendsto_straight_atTop (m : C(Square, M)) (hm : ∀ t, m (chordFinish, t) = γ t) :
    Tendsto (C.straight m) (atTop ×ˢ 𝓟 Width) (𝓝 (γ chordStart)) := by
  have hface : ∀ t, C.straightC m (chordFinish, t) = γ chordStart := fun t ↦ by
    change C.back t.val (m (chordFinish, t)) = γ chordStart
    rw [hm t, C.back_chord]
  refine (tendsto_stripMap_atTop_of_face (C.straightC m) hface).congr' ?_
  exact eventually_prod_principal_iff.mpr
    (Eventually.of_forall fun s t ht ↦ C.stripMap_straightC m (z := (s, t)) ht)

/-- The moved-back strip converges to the chord start at the end whose face is the matched chord
`γ` (`chordStart` face). -/
theorem tendsto_straight_atBot (m : C(Square, M)) (hm : ∀ t, m (chordStart, t) = γ t) :
    Tendsto (C.straight m) (atBot ×ˢ 𝓟 Width) (𝓝 (γ chordStart)) := by
  have hface : ∀ t, C.straightC m (chordStart, t) = γ chordStart := fun t ↦ by
    change C.back t.val (m (chordStart, t)) = γ chordStart
    rw [hm t, C.back_chord]
  refine (tendsto_stripMap_atBot_of_face (C.straightC m) hface).congr' ?_
  exact eventually_prod_principal_iff.mpr
    (Eventually.of_forall fun s t ht ↦ C.stripMap_straightC m (z := (s, t)) ht)

end ChordFlowCoordinates

end JainFirst.Unconditional.ContinuationBreakingPreglue
