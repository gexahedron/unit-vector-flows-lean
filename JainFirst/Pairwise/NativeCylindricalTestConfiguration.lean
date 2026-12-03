module

public import JainFirst.Pairwise.NativeCylindricalTestProfiles
public import JainFirst.Pairwise.NativeCylindricalTraceEnds
public import JainFirst.Pairwise.NativeCylindricalTraceBounds

/-!
# Actual one-outgoing / two-incoming test graphs

The only geometric inputs to the public selection are the radius and its
existing native-trace hypotheses. The end threshold and whole-trace height
bound come from the actual completed trace, then the smooth profiles and their
unique transverse crossing coordinates are constructed. The incidence formulas
retain the entire compact outgoing/incoming fibres, including the polar caps.

This is the planar configuration prerequisite. A simultaneous compatible split
datum, admissible regular perturbations, planar exclusion for actual strips,
and the weighted end-complex identifications remain separate obligations.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false

local notation "Pair" => (UnitSphere × UnitSphere)

/-- Certificates already proved for the literal completed native trace. This
record contains neither desired lower graph nor desired crossing conclusions. -/
structure NativeCylindricalTestWindow {R : ℝ} (hR : 0 < R) where
  C : ℝ
  B : ℝ
  Cpos : 0 < C
  Bpos : 0 < B
  left : ∀ p : ℂ × Pair, p.1.re < -C → (p ∈ cylindricalTrace hR ↔
    (p.1.im = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0) ∨
    (p.1.im = 8 * R * horizontalTraceRotation.im ∧ p.2.1 = -p.2.2))
  right : ∀ p : ℂ × Pair, C < p.1.re → (p ∈ cylindricalTrace hR ↔
    p.1.im = -4 * R * horizontalTraceRotation.im ∧ p.2 ∈ nativeSmoothedSurgerySphere R)
  band : ∀ p : ℂ × Pair, p ∈ cylindricalTrace hR → |p.1.im| ≤ B

/-- The window is obtained from the two existing exact native-trace theorems. -/
def nativeCylindricalTestWindow {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    NativeCylindricalTestWindow hR := by
  let ends := cylindricalTrace_cylindrical_ends hR hsmall
  let bound := cylindricalTrace_planar_im_bounded hR hsmall
  exact ⟨Classical.choose ends, Classical.choose bound,
    (Classical.choose_spec ends).1, (Classical.choose_spec bound).1,
    (Classical.choose_spec ends).2.1, (Classical.choose_spec ends).2.2,
    (Classical.choose_spec bound).2⟩

namespace NativeCylindricalTestWindow

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- One height strictly outside both the complete trace band and all three
literal end heights. No point of a desired graph is an input. -/
def H : ℝ := W.B + |8 * R * horizontalTraceRotation.im| +
  |-4 * R * horizontalTraceRotation.im| + 1

theorem Hpos : 0 < W.H := by
  have hB := W.Bpos
  dsimp [H]
  positivity

theorem band_lt_H : W.B < W.H := by
  dsimp [H]
  linarith [abs_nonneg (8 * R * horizontalTraceRotation.im),
    abs_nonneg (-4 * R * horizontalTraceRotation.im)]

theorem outgoing_height_mem : -W.H < -4 * R * horizontalTraceRotation.im ∧
    -4 * R * horizontalTraceRotation.im < W.H := by
  have hB := W.Bpos
  have habs : |-4 * R * horizontalTraceRotation.im| < W.H := by
    dsimp [H]
    linarith [abs_nonneg (8 * R * horizontalTraceRotation.im)]
  exact abs_lt.mp habs

theorem antidiagonal_height_mem : -W.H < 8 * R * horizontalTraceRotation.im ∧
    8 * R * horizontalTraceRotation.im < W.H := by
  have hB := W.Bpos
  have habs : |8 * R * horizontalTraceRotation.im| < W.H := by
    dsimp [H]
    linarith [abs_nonneg (-4 * R * horizontalTraceRotation.im)]
  exact abs_lt.mp habs

theorem torus_height_mem : -W.H < (0 : ℝ) ∧ (0 : ℝ) < W.H :=
  ⟨neg_neg_of_pos W.Hpos, W.Hpos⟩

def outgoingProfile : ℝ → ℝ := cylindricalTestOutgoingProfile W.C W.H
def incomingProfile : ℝ → ℝ := cylindricalTestIncomingProfile W.C W.H

def outgoingCrossing : ℝ := cylindricalTestProfileLevel W.Hpos (W.C + 1)
  (-4 * R * horizontalTraceRotation.im) W.outgoing_height_mem

def torusCrossing : ℝ := cylindricalTestProfileLevel W.Hpos (-W.C - 2) 0 W.torus_height_mem

def antidiagonalCrossing : ℝ := cylindricalTestProfileLevel W.Hpos (-W.C - 2)
  (8 * R * horizontalTraceRotation.im) W.antidiagonal_height_mem

theorem outgoingCrossing_mem : W.outgoingCrossing ∈ Ioo (W.C + 1) (W.C + 2) := by
  simpa only [outgoingCrossing, show W.C + 1 + 1 = W.C + 2 by ring] using
    cylindricalTestProfileLevel_mem W.Hpos (W.C + 1)
    (-4 * R * horizontalTraceRotation.im) W.outgoing_height_mem

theorem torusCrossing_mem : W.torusCrossing ∈ Ioo (-W.C - 2) (-W.C - 1) := by
  simpa only [torusCrossing, show -W.C - 2 + 1 = -W.C - 1 by ring] using
    cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2) 0
    W.torus_height_mem

theorem antidiagonalCrossing_mem :
    W.antidiagonalCrossing ∈ Ioo (-W.C - 2) (-W.C - 1) := by
  simpa only [antidiagonalCrossing, show -W.C - 2 + 1 = -W.C - 1 by ring] using
    cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2)
    (8 * R * horizontalTraceRotation.im) W.antidiagonal_height_mem

theorem outgoing_level_iff (x : ℝ) :
    W.outgoingProfile x = -4 * R * horizontalTraceRotation.im ↔ x = W.outgoingCrossing :=
  cylindricalTestProfile_level_iff W.Hpos (W.C + 1)
    (-4 * R * horizontalTraceRotation.im) W.outgoing_height_mem x

theorem torus_level_iff (x : ℝ) : W.incomingProfile x = 0 ↔ x = W.torusCrossing :=
  cylindricalTestProfile_level_iff W.Hpos (-W.C - 2) 0 W.torus_height_mem x

theorem antidiagonal_level_iff (x : ℝ) :
    W.incomingProfile x = 8 * R * horizontalTraceRotation.im ↔ x = W.antidiagonalCrossing :=
  cylindricalTestProfile_level_iff W.Hpos (-W.C - 2)
    (8 * R * horizontalTraceRotation.im) W.antidiagonal_height_mem x

theorem incoming_crossing_order : W.antidiagonalCrossing < W.torusCrossing := by
  have hp : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have ha := (W.antidiagonal_level_iff W.antidiagonalCrossing).mpr rfl
  have ht := (W.torus_level_iff W.torusCrossing).mpr rfl
  by_contra hn
  rcases (le_of_not_gt hn).eq_or_lt with he | hl
  · rw [he] at ht
    linarith [ha]
  · have hh := cylindricalTestProfile_strictAntiOn W.Hpos (-W.C - 2)
      (cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2) 0 W.torus_height_mem)
      (cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2)
        (8 * R * horizontalTraceRotation.im) W.antidiagonal_height_mem) hl
    change W.incomingProfile W.antidiagonalCrossing < W.incomingProfile W.torusCrossing at hh
    linarith

theorem crossing_derivatives_neg :
    deriv W.outgoingProfile W.outgoingCrossing < 0 ∧
      deriv W.incomingProfile W.torusCrossing < 0 ∧
        deriv W.incomingProfile W.antidiagonalCrossing < 0 := by
  exact ⟨cylindricalTestProfile_deriv_neg W.Hpos
      (cylindricalTestProfileLevel_mem W.Hpos (W.C + 1)
        (-4 * R * horizontalTraceRotation.im) W.outgoing_height_mem),
    cylindricalTestProfile_deriv_neg W.Hpos
      (cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2) 0 W.torus_height_mem),
    cylindricalTestProfile_deriv_neg W.Hpos
      (cylindricalTestProfileLevel_mem W.Hpos (-W.C - 2)
        (8 * R * horizontalTraceRotation.im) W.antidiagonal_height_mem)⟩

/-- The first graph meets the entire actual trace at exactly one outgoing
compact fibre. In particular there are no hidden central generators. -/
theorem outgoing_incidence (x : ℝ) (p : Pair) :
    (cobordismFixedPlanarParam W.outgoingProfile x, p) ∈ cylindricalTrace hR ↔
      x = W.outgoingCrossing ∧ p ∈ nativeSmoothedSurgerySphere R := by
  constructor
  · intro hm
    by_cases hx : W.C < x
    · have h := (W.right (cobordismFixedPlanarParam W.outgoingProfile x, p) hx).mp hm
      exact ⟨(W.outgoing_level_iff x).mp h.1, h.2⟩
    · have hy : W.outgoingProfile x = W.H :=
        cylindricalTestProfile_left W.H (W.C + 1) (by linarith [le_of_not_gt hx])
      have hb := W.band (cobordismFixedPlanarParam W.outgoingProfile x, p) hm
      change |W.outgoingProfile x| ≤ W.B at hb
      rw [hy, abs_of_pos W.Hpos] at hb
      linarith [W.band_lt_H]
  · rintro ⟨rfl, hp⟩
    apply (W.right (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing, p)
      (by change W.C < W.outgoingCrossing; linarith [W.outgoingCrossing_mem.1])).mpr
    exact ⟨(W.outgoing_level_iff W.outgoingCrossing).mpr rfl, hp⟩

/-- The second graph meets the entire actual trace at exactly the two
incoming compact fibres, in their proved horizontal order. -/
theorem incoming_incidence (x : ℝ) (p : Pair) :
    (cobordismFixedPlanarParam W.incomingProfile x, p) ∈ cylindricalTrace hR ↔
      (x = W.torusCrossing ∧ (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0) ∨
      (x = W.antidiagonalCrossing ∧ p.1 = -p.2) := by
  constructor
  · intro hm
    by_cases hx : x < -W.C
    · rcases (W.left (cobordismFixedPlanarParam W.incomingProfile x, p) hx).mp hm with ht | ha
      · exact Or.inl ⟨(W.torus_level_iff x).mp ht.1, ht.2⟩
      · exact Or.inr ⟨(W.antidiagonal_level_iff x).mp ha.1, ha.2⟩
    · have hy : W.incomingProfile x = -W.H :=
        cylindricalTestProfile_right W.H (-W.C - 2) (by linarith [le_of_not_gt hx])
      have hb := W.band (cobordismFixedPlanarParam W.incomingProfile x, p) hm
      change |W.incomingProfile x| ≤ W.B at hb
      rw [hy, abs_neg, abs_of_pos W.Hpos] at hb
      linarith [W.band_lt_H]
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · apply (W.left (cobordismFixedPlanarParam W.incomingProfile W.torusCrossing, p)
        (by change W.torusCrossing < -W.C; linarith [W.torusCrossing_mem.2])).mpr
      exact Or.inl ⟨(W.torus_level_iff W.torusCrossing).mpr rfl, hp⟩
    · apply (W.left (cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing, p)
        (by change W.antidiagonalCrossing < -W.C; linarith [W.antidiagonalCrossing_mem.2])).mpr
      exact Or.inr ⟨(W.antidiagonal_level_iff W.antidiagonalCrossing).mpr rfl, hp⟩

/-- Literal outgoing intersection after including all remaining factors and
the same selected moved-brane support. No finite generator set is substituted
for either complete compact end fibre. -/
theorem outgoing_incidence_with_remaining {N : Type} (P' : Set (Pair × N))
    (rest : Set N) (x : ℝ) (p : Pair) (n : N) :
    ((cobordismFixedPlanarParam W.outgoingProfile x, p), n) ∈
      cobordismFixedBoundaryLower W.outgoingProfile P' ∩
        cobordismFixedBoundaryUpper hR rest ↔
      x = W.outgoingCrossing ∧ p ∈ nativeSmoothedSurgerySphere R ∧
        n ∈ rest ∧ (p, n) ∈ P' := by
  change (((cobordismFixedPlanarParam W.outgoingProfile x) ∈
      range (cobordismFixedPlanarParam W.outgoingProfile) ∧ (p, n) ∈ P') ∧
    ((cobordismFixedPlanarParam W.outgoingProfile x, p) ∈ cylindricalTrace hR ∧ n ∈ rest)) ↔ _
  rw [W.outgoing_incidence]
  simp only [mem_range_self, true_and]
  tauto

theorem incoming_incidence_with_remaining {N : Type} (P' : Set (Pair × N))
    (rest : Set N) (x : ℝ) (p : Pair) (n : N) :
    ((cobordismFixedPlanarParam W.incomingProfile x, p), n) ∈
      cobordismFixedBoundaryLower W.incomingProfile P' ∩
        cobordismFixedBoundaryUpper hR rest ↔
      ((x = W.torusCrossing ∧ (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0) ∨
        (x = W.antidiagonalCrossing ∧ p.1 = -p.2)) ∧ n ∈ rest ∧ (p, n) ∈ P' := by
  change (((cobordismFixedPlanarParam W.incomingProfile x) ∈
      range (cobordismFixedPlanarParam W.incomingProfile) ∧ (p, n) ∈ P') ∧
    ((cobordismFixedPlanarParam W.incomingProfile x, p) ∈ cylindricalTrace hR ∧ n ∈ rest)) ↔ _
  rw [W.incoming_incidence]
  simp only [mem_range_self, true_and]
  tauto

end NativeCylindricalTestWindow

/-- Public actual selection: no curve, incidence, crossing, decay, regularity
or split-datum conclusion is assumed. The returned profiles are the explicit
ones constructed from the native trace's own end and band bounds. -/
theorem exists_nativeCylindricalTestConfiguration {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ W : NativeCylindricalTestWindow hR,
      ContDiff ℝ ∞ W.outgoingProfile ∧ ContDiff ℝ ∞ W.incomingProfile ∧
      HasCompactSupport (fun x ↦ W.incomingProfile x - W.outgoingProfile x) ∧
      W.antidiagonalCrossing < W.torusCrossing ∧
      (∀ x p, (cobordismFixedPlanarParam W.outgoingProfile x, p) ∈ cylindricalTrace hR ↔
        x = W.outgoingCrossing ∧ p ∈ nativeSmoothedSurgerySphere R) ∧
      (∀ x p, (cobordismFixedPlanarParam W.incomingProfile x, p) ∈ cylindricalTrace hR ↔
        (x = W.torusCrossing ∧ (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0) ∨
        (x = W.antidiagonalCrossing ∧ p.1 = -p.2)) ∧
      deriv W.outgoingProfile W.outgoingCrossing < 0 ∧
      deriv W.incomingProfile W.torusCrossing < 0 ∧
      deriv W.incomingProfile W.antidiagonalCrossing < 0 := by
  let W := nativeCylindricalTestWindow hR hsmall
  exact ⟨W, contDiff_cylindricalTestProfile W.H (W.C + 1),
    contDiff_cylindricalTestProfile W.H (-W.C - 2),
    cylindricalTestProfiles_difference_hasCompactSupport W.Cpos W.H,
    W.incoming_crossing_order, W.outgoing_incidence, W.incoming_incidence,
    W.crossing_derivatives_neg⟩

end JainFirst.Pairwise
