module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
public import JainFirst.Pairwise.NativeFloerConfinement

/-!
# One rectangle for the original cylindrical boundary tracks and chords

The rectangle is selected from the same actual trace window before any
perturbation, strip or interpolation parameter.  Its horizontal radius is
`W.C + 2` and its vertical radius is `W.H`.  The entire affine moving family
of lower graphs, both stationary lower graphs and the full upper trace have
bounded heights and a common finite set of horizontal tail levels.

The full zero-Hamiltonian chord paths lie in that same rectangle.  Their
bound follows from the literal lower/upper intersection and the proved
trace band: beyond either common tail the lower graph has height `±W.H`,
strictly outside the trace.  No confined chord carrier or endpoint bound is
assumed.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Floer GraphTrace NativeFloerConfinement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The horizontal radius retains both complete transition intervals. -/
def windowRadius : ℝ := W.C + 2

/-- The finite tail heights of the whole original moving-boundary family. -/
def tailHeights : Finset ℝ := by
  classical
  exact {-W.H, W.H, 0, 8 * R * horizontalTraceRotation.im,
    -4 * R * horizontalTraceRotation.im}

/-- The prescribed compact rectangle, independent of all strip choices. -/
def commonWindow : Set ℂ := window (windowRadius W) W.H

theorem isCompact_commonWindow : IsCompact (commonWindow W) :=
  isCompact_window _ _

theorem windowRadius_pos : 0 < windowRadius W := by
  have h := W.Cpos
  dsimp [windowRadius]
  linarith

/-- The original interpolation parameter and profiles, with no new curves. -/
def movingProfile (r : ℝ) : ℝ → ℝ :=
  PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r

theorem movingProfile_zero : movingProfile W 0 = W.outgoingProfile := by
  funext x
  simp [movingProfile, PlanarGraphContinuation.height]

theorem movingProfile_one : movingProfile W 1 = W.incomingProfile := by
  funext x
  simp [movingProfile, PlanarGraphContinuation.height]

theorem movingProfile_height_bound {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |movingProfile W r x| ≤ W.H :=
  cylindricalTestProfiles_moving_bounds W.Hpos.le W.C hr x

/-- On each common tail every moving graph has one of the same two heights. -/
theorem movingProfile_tail_height (r : ℝ) {x : ℝ}
    (hx : windowRadius W < |x|) : movingProfile W r x ∈ tailHeights W := by
  classical
  rcases (lt_abs.mp hx) with hl | hr
  · have he := (cylindricalTestProfiles_moving_tails W.Cpos W.H r).2 x
      (show W.C + 2 ≤ x by exact hl.le)
    change movingProfile W r x = -W.H at he
    rw [he]
    simp [tailHeights]
  · have he := (cylindricalTestProfiles_moving_tails W.Cpos W.H r).1 x
      (show x ≤ -W.C - 2 by dsimp [windowRadius] at hr; linarith)
    change movingProfile W r x = W.H at he
    rw [he]
    simp [tailHeights]

section BoundarySets

variable {N : Type} (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)

/-- All lower tracks obey one height bound and one finite horizontal-tail set. -/
theorem lower_track_bounds {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {x : CobordismFixedBoundaryAmbient N}
    (hx : x ∈ cobordismFixedBoundaryLower (movingProfile W r) P') :
    |x.1.1.im| ≤ W.H ∧
      (windowRadius W < |x.1.1.re| → x.1.1.im ∈ tailHeights W) := by
  rcases hx.1 with ⟨y, hy⟩
  rw [← hy]
  exact ⟨movingProfile_height_bound W hr y, movingProfile_tail_height W r⟩

/-- The complete upper trace, including its polar caps, has the same bounds. -/
theorem upper_track_bounds {x : CobordismFixedBoundaryAmbient N}
    (hx : x ∈ cobordismFixedBoundaryUpper hR rest) :
    |x.1.1.im| ≤ W.H ∧
      (windowRadius W < |x.1.1.re| → x.1.1.im ∈ tailHeights W) := by
  classical
  refine ⟨(W.band x.1 hx.1).trans W.band_lt_H.le, ?_⟩
  intro htail
  rcases lt_abs.mp htail with hr | hl
  · have hr' : W.C < x.1.1.re := by dsimp [windowRadius] at hr; linarith
    have he := ((W.right x.1 hr').mp hx.1).1
    rw [he]
    simp [tailHeights]
  · have hl' : x.1.1.re < -W.C := by dsimp [windowRadius] at hl; linarith
    rcases (W.left x.1 hl').mp hx.1 with ht | ha
    · rw [ht.1]
      simp [tailHeights]
    · rw [ha.1]
      simp [tailHeights]

/-- The actual intersection cannot reach either common graph tail.  This
uses the original trace band and both unbounded lower graph tails. -/
theorem intersection_mem_commonWindow (r : ℝ)
    {x : CobordismFixedBoundaryAmbient N}
    (hlower : x ∈ cobordismFixedBoundaryLower (movingProfile W r) P')
    (hupper : x ∈ cobordismFixedBoundaryUpper hR rest) :
    x.1.1 ∈ commonWindow W := by
  have hb := W.band x.1 hupper.1
  refine ⟨?_, hb.trans W.band_lt_H.le⟩
  by_contra hn
  have htail : windowRadius W < |x.1.1.re| := lt_of_not_ge hn
  rcases hlower.1 with ⟨y, hy⟩
  have hyre : x.1.1.re = y := by simpa using congrArg Complex.re hy.symm
  have hyim : x.1.1.im = movingProfile W r y := by
    simpa using congrArg Complex.im hy.symm
  rw [hyre] at htail
  rcases lt_abs.mp htail with hr | hl
  · have he := (cylindricalTestProfiles_moving_tails W.Cpos W.H r).2 y
      (show W.C + 2 ≤ y from hr.le)
    change movingProfile W r y = -W.H at he
    rw [hyim, he, abs_neg, abs_of_pos W.Hpos] at hb
    exact not_le_of_gt W.band_lt_H hb
  · have he := (cylindricalTestProfiles_moving_tails W.Cpos W.H r).1 y
      (show y ≤ -W.C - 2 by dsimp [windowRadius] at hl; linarith)
    change movingProfile W r y = W.H at he
    rw [hyim, he, abs_of_pos W.Hpos] at hb
    exact not_le_of_gt W.band_lt_H hb

end BoundarySets

section Chords

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "IA" => ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) I
local notation "Ambient" => CobordismFixedBoundaryAmbient N

variable (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2))) I)
    (CobordismFixedBoundaryAmbient N)} (A : StripData form)
  (hZero : ∀ t x, A.hamiltonian (t, x) = 0)

include hZero in
/-- Every complete original zero-H chord, including every interpolation
boundary, lies in the same preselected planar rectangle. -/
theorem chord_mem_commonWindow (r : ℝ)
    (g : HamiltonianChord A (cobordismFixedBoundaryLower (movingProfile W r) P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    (g.val t).1.1 ∈ commonWindow W := by
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g t]
  apply intersection_mem_commonWindow W P' rest r g.property.1
  have h := g.property.2.1
  rwa [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish] at h

include hZero in
/-- The complete outgoing chord carrier has the original same-window bound. -/
theorem outgoing_chord_mem_commonWindow
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    (g.val t).1.1 ∈ commonWindow W := by
  have h := chord_mem_commonWindow W P' rest A hZero 0
  rw [movingProfile_zero] at h
  exact h g t

include hZero in
/-- Both complete incoming chord carriers have the same window, without
restricting to one of the two compact ends. -/
theorem incoming_chord_mem_commonWindow
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    (g.val t).1.1 ∈ commonWindow W := by
  have h := chord_mem_commonWindow W P' rest A hZero 1
  rw [movingProfile_one] at h
  exact h g t

end Chords

end JainFirst.Pairwise.NativeCylindricalAdmissible
