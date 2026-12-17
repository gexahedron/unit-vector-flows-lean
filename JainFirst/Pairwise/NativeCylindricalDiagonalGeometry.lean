module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration

/-!
# Actual cylindrical test graphs and their forbidden regions

Both constructed test graphs lie outside the actual central trace rectangle.
The entire region below the incoming graph and the entire region above the
outgoing graph lie there as well. The literal completed trace can meet these
forbidden regions only at its finite cylindrical end heights. These facts
discharge the geometric boundary hypotheses of the one-sided image barrier.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer GraphTrace

set_option autoImplicit false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The actual complement of the closed central trace rectangle. -/
def exteriorRegion : Set ℂ :=
  {z | z.re < -W.C ∨ W.C < z.re ∨ z.im < -W.B ∨ W.B < z.im}

theorem exteriorRegion_isOpen : IsOpen (exteriorRegion W) :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    ((isOpen_lt continuous_const Complex.continuous_re).union
      ((isOpen_lt Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_im)))

/-- The constructed descending profile is globally antitone, including
both horizontal tails. -/
theorem profile_antitone {H : ℝ} (hH : 0 ≤ H) (a : ℝ) :
    Antitone (cylindricalTestProfile H a) := by
  intro x y hxy
  have hh := Real.smoothTransition.monotone (sub_le_sub_right hxy a)
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * H by positivity)
  dsimp [cylindricalTestProfile]
  linarith

theorem incomingProfile_antitone : Antitone W.incomingProfile :=
  profile_antitone W.Hpos.le (-W.C - 2)

theorem outgoingProfile_antitone : Antitone W.outgoingProfile :=
  profile_antitone W.Hpos.le (W.C + 1)

theorem incomingProfile_differentiable : Differentiable ℝ W.incomingProfile :=
  (contDiff_cylindricalTestProfile W.H (-W.C - 2)).differentiable (by simp)

theorem outgoingProfile_differentiable : Differentiable ℝ W.outgoingProfile :=
  (contDiff_cylindricalTestProfile W.H (W.C + 1)).differentiable (by simp)

theorem incomingProfile_central {x : ℝ} (hx : -W.C ≤ x) :
    W.incomingProfile x = -W.H :=
  cylindricalTestProfile_right W.H (-W.C - 2) (by linarith)

theorem outgoingProfile_central {x : ℝ} (hx : x ≤ W.C) :
    W.outgoingProfile x = W.H :=
  cylindricalTestProfile_left W.H (W.C + 1) (by linarith)

/-- Every point of the entire incoming lower graph is in the concrete
exterior region, not merely its asymptotic or crossing points. -/
theorem incomingGraph_exterior :
    {z : ℂ | z.im = W.incomingProfile z.re} ⊆ exteriorRegion W := by
  intro z hz
  by_cases hx : z.re < -W.C
  · exact Or.inl hx
  · right; right; left
    rw [hz, incomingProfile_central W (le_of_not_gt hx)]
    exact neg_lt_neg W.band_lt_H

/-- The whole outgoing lower graph has the same exterior splitting region. -/
theorem outgoingGraph_exterior :
    {z : ℂ | z.im = W.outgoingProfile z.re} ⊆ exteriorRegion W := by
  intro z hz
  by_cases hx : W.C < z.re
  · exact Or.inr (Or.inl hx)
  · right; right; right
    rw [hz, outgoingProfile_central W (le_of_not_gt hx)]
    exact W.band_lt_H

/-- The forbidden side of the incoming graph lies entirely outside the
central trace rectangle. -/
theorem below_incoming_exterior {z : ℂ} (hz : z.im < W.incomingProfile z.re) :
    z ∈ exteriorRegion W := by
  by_cases hx : z.re < -W.C
  · exact Or.inl hx
  · right; right; left
    rw [incomingProfile_central W (le_of_not_gt hx)] at hz
    exact hz.trans (neg_lt_neg W.band_lt_H)

/-- The forbidden side of the outgoing graph is in that same concrete
exterior region. -/
theorem above_outgoing_exterior {z : ℂ} (hz : W.outgoingProfile z.re < z.im) :
    z ∈ exteriorRegion W := by
  by_cases hx : W.C < z.re
  · exact Or.inr (Or.inl hx)
  · right; right; right
    rw [outgoingProfile_central W (le_of_not_gt hx)] at hz
    exact W.band_lt_H.trans hz

/-- Below the actual incoming graph, the full completed trace has only
its two literal incoming heights. Polar caps and remaining factors are
retained by the original trace membership. -/
theorem incoming_trace_forbidden_height {p : ℂ × (UnitSphere × UnitSphere)}
    (hp : p ∈ cylindricalTrace hR) (hz : p.1.im < W.incomingProfile p.1.re) :
    p.1.im ∈ ({0, 8 * R * horizontalTraceRotation.im} : Finset ℝ) := by
  classical
  by_cases hx : p.1.re < -W.C
  · rcases (W.left p hx).mp hp with h | h <;> simp [h.1]
  · rw [incomingProfile_central W (le_of_not_gt hx)] at hz
    have hb := (abs_le.mp (W.band p hp)).1
    have hh := W.band_lt_H
    linarith

/-- Above the actual outgoing graph, the full completed trace has only
its single literal outgoing height. -/
theorem outgoing_trace_forbidden_height {p : ℂ × (UnitSphere × UnitSphere)}
    (hp : p ∈ cylindricalTrace hR) (hz : W.outgoingProfile p.1.re < p.1.im) :
    p.1.im ∈ ({-4 * R * horizontalTraceRotation.im} : Finset ℝ) := by
  classical
  by_cases hx : W.C < p.1.re
  · simp [((W.right p hx).mp hp).1]
  · rw [outgoingProfile_central W (le_of_not_gt hx)] at hz
    have hb := (abs_le.mp (W.band p hp)).2
    have hh := W.band_lt_H
    linarith

end JainFirst.Pairwise.NativeCylindricalDiagonal
