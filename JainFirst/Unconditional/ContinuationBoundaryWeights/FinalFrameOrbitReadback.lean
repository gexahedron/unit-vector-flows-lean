module

public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.StripQuotientClass

/-! Index the literal final-time strip orbit by the canonical chord
equivalence. Applying the equivalence returns the given final chord,
including its entire path; reindexing does not change the orbit's class. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L U : Set M}

def finalFrameOrbitReadAtEqualChords {P : StripData form}
    {x y x' y' : HamiltonianChord P L U}
    (hx : x = x') (hy : y = y') (q : StripModuli x y) : StripModuli x' y' := by
  cases hx
  cases hy
  exact q

theorem finalFrameOrbitReadAtEqualChords_polygonClass {P : StripData form}
    {x y x' y' : HamiltonianChord P L U}
    (hx : x = x') (hy : y = y') (q : StripModuli x y) :
    (finalFrameOrbitReadAtEqualChords hx hy q).polygonClass = q.polygonClass := by
  cases hx
  cases hy
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [BoundarylessManifold I M] [CompactSpace M]
  (P : StripData form) (hω : form.IsSymplectic)

/-- The inverse image under the original final-frame chord equivalence
returns the *given* full final chord, not an independently chosen point. -/
theorem finalFrameChord_roundtrip
    (x : HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L) U) :
    chordFinalFrameChord P hω ((chordFinalFrameChordEquiv P hω).symm x) = x :=
  (chordFinalFrameChordEquiv_apply P hω _).symm.trans
    ((chordFinalFrameChordEquiv P hω).apply_symm_apply x)

/-- Read a native final-frame orbit with the canonical image presentation
of the same two final chord paths. -/
def finalFrameOrbitReadback
    {x y : HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L) U}
    (q : StripModuli x y) :
    StripModuli
      (chordFinalFrameChord P hω ((chordFinalFrameChordEquiv P hω).symm x))
      (chordFinalFrameChord P hω ((chordFinalFrameChordEquiv P hω).symm y)) :=
  finalFrameOrbitReadAtEqualChords (finalFrameChord_roundtrip P hω x).symm
    (finalFrameChord_roundtrip P hω y).symm q

/-- Reindexing via exactly those equal full endpoints keeps the signed
class of the actual final-frame orbit. -/
theorem finalFrameOrbitReadback_polygonClass
    {x y : HamiltonianChord (chordFinalFrameData P hω) (chordFinalLower P L) U}
    (q : StripModuli x y) :
    (finalFrameOrbitReadback P hω q).polygonClass = q.polygonClass :=
  finalFrameOrbitReadAtEqualChords_polygonClass _ _ q

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.finalFrameOrbitReadback_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.finalFrameOrbitReadback_polygonClass
