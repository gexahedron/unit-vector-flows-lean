module

public import JainFirst.Floer.StripCore
public import JainFirst.Floer.CompactLengthShiftCore
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Exact metric data of a two-level strip cut -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false

open JainFirst.Native.BlockG2 (lengthShift)

local notation "CI" => ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord D L₀ L₁}

/-- The geometric controls required on a compactified strip near a break.
The comparisons are on the literal maps, with actual longitudinal translations.
The unbroken comparison includes the two exterior tails, not merely a bounded
window, and a bound on the entire neck rather than just on the two cuts. -/
structure TwoLevelCutControl (w : Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle) (ε : ℝ) where
  leftShift : ℝ
  rightShift : ℝ
  leftCut : CI
  rightCut : CI
  seam : CI
  leftCut_lt_one : leftCut < 1
  rightCut_pos : 0 < rightCut
  left_le_seam : lengthShift leftShift leftCut ≤ seam
  seam_le_right : seam ≤ lengthShift rightShift rightCut
  leftComparison : ∀ s ≤ leftCut, ∀ t,
    dist (w.map (lengthShift leftShift s, t)) (u.map (s, t)) < ε
  rightComparison : ∀ s ≥ rightCut, ∀ t,
    dist (w.map (lengthShift rightShift s, t)) (v.map (s, t)) < ε
  neckComparison : ∀ s ∈ Icc (lengthShift leftShift leftCut) (lengthShift rightShift rightCut),
    ∀ t, dist (w.map (s, t)) (middle.val t) < ε / 2
  leftTail : ∀ s ≥ leftCut, ∀ t, dist (u.map (s, t)) (middle.val t) < ε / 2
  rightTail : ∀ s ≤ rightCut, ∀ t, dist (v.map (s, t)) (middle.val t) < ε / 2

end JainFirst.Floer
