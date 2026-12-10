module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main

/-!
# Exact native collar data from the same retained continuation preglue

The retained preglue certificate supplies `splice_exact` and `splice_tracks`
at every neck beyond its stored start. Their windows cover a whole half-line:
for the negative breaking use `max start (-2*s)`, and for the positive breaking
use `max start (2*s)`. Consequently the original continuation datum is exactly
the endpoint datum at every target point on the entire exterior plateau.
No additional collar hypothesis or replacement family is used.

The final two theorems retain the same original preglue map.
The endpoint component is shifted by `+R` for a negative breaking and by `-R`
for a positive breaking; the continuation component stays at its original
source coordinate. The stored `start` itself is a sufficient neck threshold.
This establishes native coefficient data, not operator conjugacy or an inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

private theorem negative_splice_windows_cover {start s : ℝ}
    (hs : s ∈ Iic (-(start / 2) + 1)) :
    ∃ R : ℝ, start ≤ R ∧ s ∈ Icc (-(R / 2) - 1) (-(R / 2) + 1) := by
  change s ≤ -(start / 2) + 1 at hs
  let R := max start (-2 * s)
  have hStart : start ≤ R := le_max_left _ _
  have hLower : -2 * s ≤ R := le_max_right _ _
  have hUpper : R ≤ -2 * s + 2 := max_le (by linarith [hs]) (by linarith)
  exact ⟨R, hStart, by constructor <;> linarith⟩

private theorem positive_splice_windows_cover {start s : ℝ}
    (hs : s ∈ Ici (start / 2 - 1)) :
    ∃ R : ℝ, start ≤ R ∧ s ∈ Icc (R / 2 - 1) (R / 2 + 1) := by
  change start / 2 - 1 ≤ s at hs
  let R := max start (2 * s)
  have hStart : start ≤ R := le_max_left _ _
  have hLower : 2 * s ≤ R := le_max_right _ _
  have hUpper : R ≤ 2 * s + 2 := max_le (by linarith [hs]) (by linarith)
  exact ⟨R, hStart, by constructor <;> linarith⟩

variable {X H M V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set M} {lower upper : ChordInterval → Set M}

/-- Every target value of the original datum, and both original tracks,
are exactly the endpoint data on the whole negative half-collar forced by
the retained all-neck certificate. The datum equality is not restricted
to the image of the preglue or to its zero residual. -/
theorem negative_retained_collar_data
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    {start : ℝ} (h : NegativeBreakingPreglueAt C w u start) :
    K.ExactOnStripData P (Iic (-(start / 2) + 1)) ∧
      ∀ s ∈ Iic (-(start / 2) + 1),
        s ≤ 0 ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁ := by
  constructor
  · constructor
    · intro s hs
      obtain ⟨R, hR, hWindow⟩ := negative_splice_windows_cover hs
      exact (h.at_length R hR).splice_exact.hamiltonian s hWindow
    · intro s hs
      obtain ⟨R, hR, hWindow⟩ := negative_splice_windows_cover hs
      exact (h.at_length R hR).splice_exact.complexStructure s hWindow
  · intro s hs
    obtain ⟨R, hR, hWindow⟩ := negative_splice_windows_cover hs
    exact (h.at_length R hR).splice_tracks s hWindow

/-- The positive half-collar, with all target values and both original
tracks, follows from the same retained windows and their stored start. -/
theorem positive_retained_collar_data
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    {start : ℝ} (h : PositiveBreakingPreglueAt C w u start) :
    K.ExactOnStripData P (Ici (start / 2 - 1)) ∧
      ∀ s ∈ Ici (start / 2 - 1),
        1 ≤ s ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁ := by
  constructor
  · constructor
    · intro s hs
      obtain ⟨R, hR, hWindow⟩ := positive_splice_windows_cover hs
      exact (h.at_length R hR).splice_exact.hamiltonian s hWindow
    · intro s hs
      obtain ⟨R, hR, hWindow⟩ := positive_splice_windows_cover hs
      exact (h.at_length R hR).splice_exact.complexStructure s hWindow
  · intro s hs
    obtain ⟨R, hR, hWindow⟩ := positive_splice_windows_cover hs
    exact (h.at_length R hR).splice_tracks s hWindow

/-- Exact data on the full negative exterior of the same original preglue
family, together with its actual centre readbacks. This holds for every
`R ≥ start`, without increasing the threshold or shifting `w`. A retained
frame family supplies exactly `T.preglue_at`; its `centre_map` is this same
literal preglue, so no frame choice is needed to use the conclusion. -/
theorem negative_retained_preglue_plateau
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    {start : ℝ} (h : NegativeBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) :
    K.ExactOnStripData P (Iic (-(R / 2) - 1)) ∧
      (∀ s ∈ Iic (-(R / 2) - 1),
        s ≤ 0 ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁) ∧
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
        stripMap (negativeBreakingPreglue C w u R) z = stripMap u.map (z + (R, 0))) ∧
      (∀ z ∈ Floer.closedStrip, -(R / 2) + 1 ≤ z.1 →
        stripMap (negativeBreakingPreglue C w u R) z = stripMap w.map z) := by
  obtain ⟨hData, hTracks⟩ := negative_retained_collar_data h
  have hSubset : Iic (-(R / 2) - 1) ⊆ Iic (-(start / 2) + 1) := by
    intro s hs
    change s ≤ -(start / 2) + 1
    have hs' : s ≤ -(R / 2) - 1 := hs
    linarith
  exact ⟨exactOnStripData_mono hData hSubset,
    fun s hs ↦ hTracks s (hSubset hs),
    (h.at_length R hR).beyond, (h.at_length R hR).central⟩

/-- The positive exterior of the same retained family uses `u(s-R,t)`
and the unchanged central `w(s,t)`, at the literal stored start threshold. -/
theorem positive_retained_preglue_plateau
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    {start : ℝ} (h : PositiveBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) :
    K.ExactOnStripData P (Ici (R / 2 + 1)) ∧
      (∀ s ∈ Ici (R / 2 + 1),
        1 ≤ s ∧ lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁) ∧
      (∀ z ∈ Floer.closedStrip, R / 2 + 1 ≤ z.1 →
        stripMap (positiveBreakingPreglue C w u R) z = stripMap u.map (z - (R, 0))) ∧
      (∀ z ∈ Floer.closedStrip, z.1 ≤ R / 2 - 1 →
        stripMap (positiveBreakingPreglue C w u R) z = stripMap w.map z) := by
  obtain ⟨hData, hTracks⟩ := positive_retained_collar_data h
  have hSubset : Ici (R / 2 + 1) ⊆ Ici (start / 2 - 1) := by
    intro s hs
    change start / 2 - 1 ≤ s
    have hs' : R / 2 + 1 ≤ s := hs
    linarith
  exact ⟨exactOnStripData_mono hData hSubset,
    fun s hs ↦ hTracks s (hSubset hs),
    (h.at_length R hR).beyond, (h.at_length R hR).central⟩

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
