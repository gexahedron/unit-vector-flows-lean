module

public import JainFirst.Unconditional.ContinuationPreglueClass.NegativeNeckDisplacement
import all JainFirst.Unconditional.ContinuationPreglueClass.NegativeNeckDisplacement
import all JainFirst.StripGluingSmooth
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Physical values of the original continuation preglue

The middle of the retained preglue approaches its full matching chord.
The argument applies to the original moving boundary tracks as well as
fixed boundaries: it only uses the two literal component maps and their
full matching face.  The shared chart displacement estimate is reused
from `ContinuationPreglueClass.NegativeNeckDisplacement`.

The final two statements assemble physical exterior and middle estimates
on the entire compactified square, including both infinite end faces.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationBreakingPreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)
local notation "Point" => (ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {lower upper : CI → Set M} {middle : HamiltonianChord P L₀ L₁}

/-- The retained chord-flow splice of any two compactified maps with
the original common full face approaches that face on the whole splice
window.  No fixed-boundary assumption is needed. -/
theorem eventually_flowedSplice_close_chord
    (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
    (left right : C(Square, M))
    (hLeft : ∀ t, left (chordFinish, t) = middle.val t)
    (hRight : ∀ t, right (chordStart, t) = middle.val t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : CI,
      dist (C.flow t.val (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
        (C.straight left) (C.straight right) R (s, t.val))) (middle.val t) < ε := by
  obtain ⟨η, hη, hTube⟩ :=
    ContinuationPreglueClass.exists_negativeChordChart_small_displacement C hε
  filter_upwards [StripGluing.eventually_commonChart_neck C.chart.toOpenPartialHomeomorph
    C.center_mem C.center_zero (C.tendsto_straight_atTop left hLeft)
    (C.tendsto_straight_atBot right hRight) (half_pos hη)] with R hR
  intro s hs t
  have hz : (s, t.val) ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, t.property⟩
  have h := hR (s, t.val) hz
  rw [StripGluing.chartPreglue_eq_inverse C.chart.toOpenPartialHomeomorph
    (C.straight left) (C.straight right) h.1 h.2.1]
  apply hTube t
  have hn := TauCeti.Floer.norm_preglue_sub_le
    (x := fun _ ↦ (0 : V))
    (u := C.chart.toOpenPartialHomeomorph ∘ C.straight left)
    (v := C.chart.toOpenPartialHomeomorph ∘ C.straight right)
    (R := R) (z := (s, t.val))
  simp only [comp_apply, sub_zero] at hn
  linarith [h.2.2.1, h.2.2.2]

/-- Uniform physical middle-window control for the same negative
preglue, with the original generally moving boundary tracks. -/
theorem eventually_negativePreglue_splice_values
    (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
    {input : C(CI, M)} {output : HamiltonianChord P L₀ L₁}
    (w : ContinuationStrip K lower upper input middle.val) (u : Strip P middle output)
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s + R / 2| ≤ 1 → ∀ t : CI,
      dist (negativeBreakingPreglue C w u R (stripParameter s, t)) (middle.val t) < ε := by
  have hHalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  filter_upwards [hAt, hHalf.eventually
    (eventually_flowedSplice_close_chord C u.map w.map u.atInput w.atOutput ε hε)]
    with R hR hClose
  intro s hs t
  have hf := hR.formula (s, t.val) (show (s, t.val) ∈ closedStrip from t.property)
  simp only [stripMap, projIcc_of_mem zero_le_one t.property,
    ChordFlowCoordinates.negativeFormula, ChordFlowCoordinates.negativeSplice] at hf
  rw [hf]
  simpa only [Prod.mk_add_mk, add_zero] using hClose (s + R / 2) (abs_le.mp hs) t

/-- Uniform physical middle-window control for the same positive
preglue, with the original generally moving boundary tracks. -/
theorem eventually_positivePreglue_splice_values
    (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
    {input : HamiltonianChord P L₀ L₁} {output : C(CI, M)}
    (w : ContinuationStrip K lower upper middle.val output) (u : Strip P input middle)
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s - R / 2| ≤ 1 → ∀ t : CI,
      dist (positiveBreakingPreglue C w u R (stripParameter s, t)) (middle.val t) < ε := by
  have hHalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  filter_upwards [hAt, hHalf.eventually
    (eventually_flowedSplice_close_chord C w.map u.map w.atInput u.atOutput ε hε)]
    with R hR hClose
  intro s hs t
  have hf := hR.formula (s, t.val) (show (s, t.val) ∈ closedStrip from t.property)
  simp only [stripMap, projIcc_of_mem zero_le_one t.property,
    ChordFlowCoordinates.positiveFormula, ChordFlowCoordinates.positiveSplice] at hf
  rw [hf]
  simpa only [Prod.mk_sub_mk, sub_zero] using hClose (s - R / 2) (abs_le.mp hs) t

omit [ProperSpace V] in
/-- Exact exterior formulas and middle comparison give closeness of
the original negative preglue on every point of the compactified square. -/
theorem negativePreglue_global_closeness_of_windows
    (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
    {input : C(CI, M)} {output : HamiltonianChord P L₀ L₁}
    (w : ContinuationStrip K lower upper input middle.val) (u : Strip P middle output)
    (v : ContinuationStrip K lower upper input output.val) {R ε : ℝ}
    (hAt : NegativeBreakingPreglueAtLength C w u R) (hε : 0 < ε)
    (hLeft : ∀ s ≤ -(R / 2) - 1, ∀ t : CI,
      dist (v.map (stripParameter s, t)) (u.map (stripParameter (s + R), t)) < ε / 2)
    (hRight : ∀ s ≥ -(R / 2) + 1, ∀ t : CI,
      dist (v.map (stripParameter s, t)) (w.map (stripParameter s, t)) < ε / 2)
    (hMiddle : ∀ s : ℝ, |s + R / 2| ≤ 1 → ∀ t : CI,
      dist (v.map (stripParameter s, t)) (middle.val t) < ε / 2)
    (hPreglue : ∀ s : ℝ, |s + R / 2| ≤ 1 → ∀ t : CI,
      dist (negativeBreakingPreglue C w u R (stripParameter s, t)) (middle.val t) < ε / 2) :
    ∀ q : Square, dist (v.map q) (negativeBreakingPreglue C w u R q) < ε := by
  rintro ⟨x, t⟩
  rcases chordInterval_cases x with rfl | rfl | ⟨s, rfl⟩
  · rw [v.atOutput, hAt.atOutput, dist_self]
    exact hε
  · rw [v.atInput, hAt.atInput, dist_self]
    exact hε
  · have hs : (s, t.val) ∈ closedStrip := t.property
    by_cases hL : s ≤ -(R / 2) - 1
    · have h := hAt.beyond (s, t.val) hs hL
      simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero,
        projIcc_of_mem zero_le_one t.property] at h
      rw [h]
      exact (hLeft s hL t).trans (half_lt_self hε)
    · by_cases hR : -(R / 2) + 1 ≤ s
      · have h := hAt.central (s, t.val) hs hR
        simp only [stripMap, projIcc_of_mem zero_le_one t.property] at h
        rw [h]
        exact (hRight s hR t).trans (half_lt_self hε)
      · have hM : |s + R / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        apply (dist_triangle _ (middle.val t) _).trans_lt
        have hP := hPreglue s hM t
        rw [dist_comm] at hP
        exact (add_lt_add (hMiddle s hM t) hP).trans_eq (by ring)

omit [ProperSpace V] in
/-- The same entire-square assembly for positive breaking, retaining
the literal positive translate and both original full end faces. -/
theorem positivePreglue_global_closeness_of_windows
    (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
    {input : HamiltonianChord P L₀ L₁} {output : C(CI, M)}
    (w : ContinuationStrip K lower upper middle.val output) (u : Strip P input middle)
    (v : ContinuationStrip K lower upper input.val output) {R ε : ℝ}
    (hAt : PositiveBreakingPreglueAtLength C w u R) (hε : 0 < ε)
    (hLeft : ∀ s ≤ R / 2 - 1, ∀ t : CI,
      dist (v.map (stripParameter s, t)) (w.map (stripParameter s, t)) < ε / 2)
    (hRight : ∀ s ≥ R / 2 + 1, ∀ t : CI,
      dist (v.map (stripParameter s, t)) (u.map (stripParameter (s - R), t)) < ε / 2)
    (hMiddle : ∀ s : ℝ, |s - R / 2| ≤ 1 → ∀ t : CI,
      dist (v.map (stripParameter s, t)) (middle.val t) < ε / 2)
    (hPreglue : ∀ s : ℝ, |s - R / 2| ≤ 1 → ∀ t : CI,
      dist (positiveBreakingPreglue C w u R (stripParameter s, t)) (middle.val t) < ε / 2) :
    ∀ q : Square, dist (v.map q) (positiveBreakingPreglue C w u R q) < ε := by
  rintro ⟨x, t⟩
  rcases chordInterval_cases x with rfl | rfl | ⟨s, rfl⟩
  · rw [v.atOutput, hAt.atOutput, dist_self]
    exact hε
  · rw [v.atInput, hAt.atInput, dist_self]
    exact hε
  · have hs : (s, t.val) ∈ closedStrip := t.property
    by_cases hL : s ≤ R / 2 - 1
    · have h := hAt.central (s, t.val) hs hL
      simp only [stripMap, projIcc_of_mem zero_le_one t.property] at h
      rw [h]
      exact (hLeft s hL t).trans (half_lt_self hε)
    · by_cases hR : R / 2 + 1 ≤ s
      · have h := hAt.beyond (s, t.val) hs hR
        simp only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero,
          projIcc_of_mem zero_le_one t.property] at h
        rw [h]
        exact (hRight s hR t).trans (half_lt_self hε)
      · have hM : |s - R / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        apply (dist_triangle _ (middle.val t) _).trans_lt
        have hP := hPreglue s hM t
        rw [dist_comm] at hP
        exact (add_lt_add (hMiddle s hM t) hP).trans_eq (by ring)

end JainFirst.Unconditional.ContinuationPreglueCloseness
