module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeIncomingGraphCollar

/-! A relatively compact crossing region, with a genuine spatial
neighborhood of the lower graph frozen and exact endpoint-time values.
The upper boundary may still meet its closure in time. -/

public noncomputable section

open Set Metric Manifold TauCeti
open scoped ContDiff Topology Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift

set_option autoImplicit false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Time" N:max => (ℝ × CobordismFixedBoundaryAmbient N)

/-- Fixed planar rectangle with clearance from both the flat lower tail
and the incoming intersections. Its active times are strictly interior. -/
def cobordismFixedBoundary_upperGraphClearWindow (N : Type)
    (C B H₀ a : ℝ) : Set (Time N) :=
  {q | q.1 ∈ Ioo a 1 ∧ |q.2.1.1.re+C| < 1/2 ∧ |q.2.1.1.im| < (B+H₀)/2}

section Window

variable {N : Type} [TopologicalSpace N]

omit [TopologicalSpace N] in
theorem time_mem_of_mem_cobordismFixedBoundary_upperGraphClearWindow
    {C B H₀ a : ℝ} {q : Time N}
    (hq : q ∈ cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a) :
    q.1 ∈ Ioo a 1 :=
  hq.1

theorem isOpen_cobordismFixedBoundary_upperGraphClearWindow (C B H₀ a : ℝ) :
    IsOpen (cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt ((Complex.continuous_re.comp continuous_snd.fst.fst).add continuous_const).abs
      continuous_const).inter
    (isOpen_lt (Complex.continuous_im.comp continuous_snd.fst.fst).abs continuous_const))

theorem closure_cobordismFixedBoundary_upperGraphClearWindow_le (C B H₀ a : ℝ) :
    closure (cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a) ⊆
      {q | a ≤ q.1 ∧ q.1 ≤ 1 ∧ |q.2.1.1.re+C| ≤ 1/2 ∧ |q.2.1.1.im| ≤ (B+H₀)/2} := by
  apply closure_minimal
  · intro q hq
    exact ⟨hq.1.1.le,hq.1.2.le,hq.2.1.le,hq.2.2.le⟩
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le ((Complex.continuous_re.comp continuous_snd.fst.fst).add continuous_const).abs
        continuous_const).inter
      (isClosed_le (Complex.continuous_im.comp continuous_snd.fst.fst).abs continuous_const)))

/-- The window closure misses every point of the lower graph, not only
the two selected intersection positions. -/
theorem cobordismFixedBoundary_upperGraphClearWindow_avoids_lower
    {C B H₀ a : ℝ} (hBH : B < H₀) {σ : ℝ → ℝ}
    (hFlat : ∀ x ≥ -C-1, σ x = -H₀) {q : Time N}
    (hq : q.2.1.1.im = σ q.2.1.1.re) :
    q ∉ closure (cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a) := by
  intro hc
  obtain ⟨_,_,hRe,hIm⟩ := closure_cobordismFixedBoundary_upperGraphClearWindow_le C B H₀ a hc
  have hh : -C-1 ≤ q.2.1.1.re := by linarith [(abs_le.mp hRe).1]
  rw [hFlat _ hh] at hq
  have hLow := (abs_le.mp hIm).1
  linarith

theorem cobordismFixedBoundary_upperGraphClearWindow_avoids_incoming
    {C B H₀ a : ℝ} {q : Time N} (hq : q.2.1.1.re < -C-1) :
    q ∉ closure (cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a) := by
  intro hc
  have hRe := (closure_cobordismFixedBoundary_upperGraphClearWindow_le C B H₀ a hc).2.2.1
  linarith [(abs_le.mp hRe).1]

theorem isCompact_closure_cobordismFixedBoundary_upperGraphClearWindow [CompactSpace N]
    (C B H₀ a : ℝ) :
    IsCompact (closure (cobordismFixedBoundary_upperGraphClearWindow N C B H₀ a)) := by
  let L := |C| + 1/2 + (B+H₀)/2
  let K : Set (Time N) := Icc a (1 : ℝ) ×ˢ
    ((closedBall (0 : ℂ) L ×ˢ (univ : Set Pair)) ×ˢ (univ : Set N))
  have hK : IsCompact K := isCompact_Icc.prod
    (((isCompact_closedBall (0 : ℂ) L).prod isCompact_univ).prod isCompact_univ)
  refine hK.of_isClosed_subset isClosed_closure ?_
  intro q hq
  obtain ⟨ha,hb,hRe,hIm⟩ := closure_cobordismFixedBoundary_upperGraphClearWindow_le C B H₀ a hq
  refine ⟨⟨ha,hb⟩,⟨⟨mem_closedBall_zero_iff.mpr ?_,mem_univ _⟩,mem_univ _⟩⟩
  let z := q.2.1.1
  have h' : |z.re| ≤ |C| + 1/2 := calc
    |z.re| = |(z.re+C)+(-C)| := by congr 1; ring
    _ ≤ |z.re+C| + |-C| := abs_add_le _ _
    _ ≤ |C| + 1/2 := by rw [abs_neg]; linarith
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h' hIm)

end Window

section Native

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {R : ℝ} (hR : 0 < R) (window : NativeCylindricalTestWindow hR)
  (P' : Set (Pair × N)) (rest : Set N)
  {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)}
  (A : StripData form)

/-- Every point of every complete native zero-H chord is in the open
complement of the closed cutoff region, including both time boundaries. -/
theorem cobordismFixedBoundary_nativeIncoming_clearWindow_protects_chord
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (g : HamiltonianChord A
      (cobordismFixedBoundaryLower window.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)) (a : ℝ) (t : ChordInterval) :
    ((t : ℝ),g.val t) ∉ closure (cobordismFixedBoundary_upperGraphClearWindow N window.C window.B window.H a) := by
  apply cobordismFixedBoundary_upperGraphClearWindow_avoids_lower window.band_lt_H
    (σ := window.incomingProfile)
  · intro x hx
    exact cylindricalTestProfile_right window.H (-window.C-2) (by linarith)
  · rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g t]
    obtain ⟨x,hx⟩ := g.property.1.1
    change cobordismFixedPlanarParam window.incomingProfile x = (g.val chordStart).1.1 at hx
    rw [← hx, cobordismFixedPlanarParam_re, cobordismFixedPlanarParam_im]

/-- Every actual cross-incoming strip in the literal configuration
hits this same relatively compact open planar window. -/
theorem cobordismFixedBoundary_nativeIncoming_clearWindow_visits
    {input output : HamiltonianChord A
      (cobordismFixedBoundaryLower window.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    {a : ℝ} (ha : a < 1) :
    ∃ z ∈ openStrip, (z.2,stripMap u.map z) ∈ (cobordismFixedBoundary_upperGraphClearWindow N window.C window.B window.H a) := by
  obtain ⟨z,hz,hza,hre,him,_⟩ :=
    cobordismFixedBoundary_nativeIncoming_graphCollarVisit hR window P' rest A u hZero hEnds ha
  exact ⟨z,hz,⟨hza,hz.2⟩,hre,him⟩

end Native

end JainFirst.Pairwise
