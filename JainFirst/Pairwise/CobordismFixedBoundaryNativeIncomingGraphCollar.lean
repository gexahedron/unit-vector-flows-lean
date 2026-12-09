module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingGraphCollar
public import JainFirst.Pairwise.NativeCylindricalTestConfiguration

/-! The spatial visit lemma with all of its geometric hypotheses supplied
by the literal native test configuration. -/

public noncomputable section

open Set Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

/-- Uniform clearance for cross-incoming visits in the canonical incoming
profile, without supplying geometry for the lower graph or upper trace. -/
theorem cobordismFixedBoundary_nativeIncoming_graphCollarVisit
    {R : ℝ} (hR : 0 < R) (window : NativeCylindricalTestWindow hR)
    (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM M} (A : StripData form)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower window.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    {a : ℝ} (ha : a < 1) :
    ∃ z ∈ openStrip, a < z.2 ∧
      |(stripMap u.map z).1.1.re + window.C| < 1/2 ∧
      |(stripMap u.map z).1.1.im| < (window.B+window.H)/2 ∧
      ∀ x : ℝ, min (1/2 : ℝ) ((window.H-window.B)/2) <
        max |(stripMap u.map z).1.1.re - x|
          |(stripMap u.map z).1.1.im - window.incomingProfile x| := by
  let σ := window.incomingProfile
  have hReal (y : M) (hy : y ∈ cobordismFixedBoundaryLower σ P' ∩
      cobordismFixedBoundaryUpper hR rest) : y.1.1.re < -window.C-1 := by
    rcases y with ⟨⟨z,p⟩,n⟩
    obtain ⟨x,hx⟩ := hy.1.1
    change cobordismFixedPlanarParam σ x = z at hx
    subst z
    have h := (window.incoming_incidence_with_remaining P' rest x p n).mp hy
    change x < -window.C-1
    rcases h.1 with h | h
    · rw [h.1]; exact window.torusCrossing_mem.2
    · rw [h.1]; exact window.antidiagonalCrossing_mem.2
  obtain ⟨hout,hin⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hInput := hReal (input.val chordStart) ⟨by simpa only [hin] using u.atLower chordFinish,
    by simpa only [hin] using u.atUpper chordFinish⟩
  have hOutput := hReal (output.val chordStart) ⟨by simpa only [hout] using u.atLower chordStart,
    by simpa only [hout] using u.atUpper chordStart⟩
  refine cobordismFixedBoundary_crossIncoming_graphCollarVisit hR σ P' rest A u hZero hEnds
    window.band_lt_H hInput hOutput ?_ window.band ?_ ha
  · intro p hp hx
    exact ((window.left p hx).mp hp).imp And.left And.left
  · intro x hx
    exact cylindricalTestProfile_right window.H (-window.C-2) (by linarith)

end JainFirst.Pairwise
