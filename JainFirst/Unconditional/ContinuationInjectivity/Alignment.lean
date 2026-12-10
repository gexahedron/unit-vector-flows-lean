module

public import JainFirst.Floer.StripFiniteWindowSeparation

/-!
# Alignment of the autonomous component of a continuation breaking

The continuation component is fixed in the source.  At the negative end
the autonomous component has position `-R`; at the positive end it has
position `R`.  Uniform comparison on the original entire exterior regions
therefore detects the difference of two neck lengths from equality of
the literal recovered maps.  Neither a phase, a slice inverse, an index,
nor a replacement of the supplied map family is used in this step.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Square" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Equality of two negative-breaking maps forces their necks to be
arbitrarily close on a sufficiently late ray.  The comparison hypothesis
is uniform on the whole exterior `s ≤ -R/2 - 1`, including its infinite
tail.  No component-position readout or injectivity is assumed. -/
theorem negative_necks_close_of_outer_approximation
    (u : Strip A input output) (hu : u.Nonstationary)
    (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), s ≤ -(R / 2) - 1 →
        dist (g R hR (stripParameter s, t))
          (u.map (stripParameter (s + R), t)) < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        g R (hB.trans hR) = g R' (hB.trans hR') → |R - R'| < η := by
  obtain ⟨W, _, d, hd, hDetect⟩ := u.exists_finiteWindow_translation_small hu hη
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (hOuter (d / 3) (div_pos hd (by norm_num)))
  let B := max N (max B₀ (2 * (W + 1)))
  have hB : N ≤ B := le_max_left _ _
  have hLate (R : ℝ) (hR : B ≤ R) : B₀ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hLength (R : ℝ) (hR : B ≤ R) : 2 * (W + 1) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hOrdered (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R') (hOrder : R' ≤ R)
      (hEq : g R (hB.trans hR) = g R' (hB.trans hR')) : |R - R'| < η := by
    have hSmall : |R' - R| < η := by
      apply hDetect (R' - R)
      intro s hs t
      have hFirst := hB₀ R (hLate R hR) (hB.trans hR) (s - R) t
        (by linarith [(abs_le.1 hs).2, hLength R hR])
      have hSecond := hB₀ R' (hLate R' hR') (hB.trans hR') (s - R) t
        (by linarith [(abs_le.1 hs).2, hLength R hR])
      rw [sub_add_cancel] at hFirst
      have hShift : s - R + R' = s + (R' - R) := by ring
      rw [hShift] at hSecond
      calc
        dist (u.map (stripParameter (s + (R' - R)), t))
            (u.map (stripParameter s, t)) ≤
          dist (u.map (stripParameter (s + (R' - R)), t))
              (g R' (hB.trans hR') (stripParameter (s - R), t)) +
            dist (g R' (hB.trans hR') (stripParameter (s - R), t))
              (u.map (stripParameter s, t)) := dist_triangle _ _ _
        _ < d / 3 + d / 3 := add_lt_add (by simpa only [dist_comm] using hSecond)
          (by rw [← hEq]; exact hFirst)
        _ < d := by linarith
    simpa only [abs_sub_comm R' R] using hSmall
  refine ⟨B, hB, fun R R' hR hR' hEq ↦ ?_⟩
  rcases le_total R' R with hOrder | hOrder
  · exact hOrdered R R' hR hR' hOrder hEq
  · simpa only [abs_sub_comm R' R] using hOrdered R' R hR' hR hOrder hEq.symm

/-- The corresponding alignment statement for positive breakings.  Its
outer formula and source position retain their original signs. -/
theorem positive_necks_close_of_outer_approximation
    (u : Strip A input output) (hu : u.Nonstationary)
    (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), R / 2 + 1 ≤ s →
        dist (g R hR (stripParameter s, t))
          (u.map (stripParameter (s - R), t)) < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        g R (hB.trans hR) = g R' (hB.trans hR') → |R - R'| < η := by
  obtain ⟨W, _, d, hd, hDetect⟩ := u.exists_finiteWindow_translation_small hu hη
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (hOuter (d / 3) (div_pos hd (by norm_num)))
  let B := max N (max B₀ (2 * (W + 1)))
  have hB : N ≤ B := le_max_left _ _
  have hLate (R : ℝ) (hR : B ≤ R) : B₀ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hLength (R : ℝ) (hR : B ≤ R) : 2 * (W + 1) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hOrdered (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R') (hOrder : R' ≤ R)
      (hEq : g R (hB.trans hR) = g R' (hB.trans hR')) : |R - R'| < η := by
    apply hDetect (R - R')
    intro s hs t
    have hFirst := hB₀ R (hLate R hR) (hB.trans hR) (s + R) t
      (by linarith [(abs_le.1 hs).1, hLength R hR])
    have hSecond := hB₀ R' (hLate R' hR') (hB.trans hR') (s + R) t
      (by linarith [(abs_le.1 hs).1, hLength R hR])
    rw [add_sub_cancel_right] at hFirst
    have hShift : s + R - R' = s + (R - R') := by ring
    rw [hShift] at hSecond
    calc
      dist (u.map (stripParameter (s + (R - R')), t))
          (u.map (stripParameter s, t)) ≤
        dist (u.map (stripParameter (s + (R - R')), t))
            (g R' (hB.trans hR') (stripParameter (s + R), t)) +
          dist (g R' (hB.trans hR') (stripParameter (s + R), t))
            (u.map (stripParameter s, t)) := dist_triangle _ _ _
      _ < d / 3 + d / 3 := add_lt_add (by simpa only [dist_comm] using hSecond)
        (by rw [← hEq]; exact hFirst)
      _ < d := by linarith
  refine ⟨B, hB, fun R R' hR hR' hEq ↦ ?_⟩
  rcases le_total R' R with hOrder | hOrder
  · exact hOrdered R R' hR hR' hOrder hEq
  · simpa only [abs_sub_comm R' R] using hOrdered R' R hR' hR hOrder hEq.symm

end JainFirst.Unconditional.ContinuationInjectivity
