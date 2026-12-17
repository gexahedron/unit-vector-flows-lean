module

public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.StripBreakCutControl
public import JainFirst.Floer.StripBreakClassConservation
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.SignedSquareReparametrization

/-!
# Labelled classes from actual translated level and neck controls

The unbroken strip is compared on two translated exterior pieces. An
ordered cut in the intervening neck, whose entire image is close to the
matching chord, joins the exterior clocks. No homotopy or class equality
is stipulated by this comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start lengthShift_finish)

local notation "CI" => ChordInterval

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord D L₀ L₁}

/-- An actual cut comparison constructs an end-fixing reparametrization whose
compactified unbroken square is uniformly close to the genuine sewn square. -/
theorem TwoLevelCutControl.exists_close_sewn_reparam
    {w : Strip D input output} {u : Strip D middle output} {v : Strip D input middle}
    {ε : ℝ} (C : TwoLevelCutControl w u v ε) (hε : 0 < ε) :
    ∃ (q : C(CI, CI)), q 0 = 0 ∧ q 1 = 1 ∧
      dist (w.map.comp (squareLengthReparam q)) (u.concatenationMap v) < ε := by
  let shift (a : ℝ) : C(CI, CI) :=
    ⟨lengthShift a, continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  exact exists_squareLengthReparam_close_of_two_level_controls w.map u.compactifiedPath v.compactifiedPath
    (shift C.leftShift) (shift C.rightShift) (lengthShift_start _) (lengthShift_finish _)
    C.leftCut_lt_one C.rightCut_pos C.left_le_seam C.seam_le_right hε
    C.leftComparison C.rightComparison C.neckComparison C.leftTail C.rightTail

variable [CompactSpace M]

/-- Sufficiently good actual translated cut comparisons prove eventual equality
of the integral class with the sum of the two literal levels. The class clause
of bubble-free convergence can thus be deduced from these metric controls. -/
theorem Strip.eventually_polygonClass_eq_two_level_of_cut_controls
    {P : Type} {p : Filter P} (R : SquareNeighborhoodRetracts M F L₀ L₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (w : P → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  obtain ⟨ε, hε, hclose⟩ := Strip.exists_pos_polygonClass_eq_concatenation_of_close
    (D := D) (input := input) (middle := middle) (output := output) R hc₀ hc₁
  filter_upwards [hctrl ε hε] with n hn
  obtain ⟨H⟩ := hn
  obtain ⟨q, hq₀, hq₁, hdist⟩ := H.exists_close_sewn_reparam hε
  exact hclose (w n) u v q hq₀ hq₁ hdist

end JainFirst.Floer
