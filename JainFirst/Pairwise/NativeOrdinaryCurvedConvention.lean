module

public import JainFirst.Pairwise.NativeOrdinaryCurvedBoundary

/-!
# Ordinary counts in the manuscript's negative-to-positive convention

The manuscript writes a strip from its negative end to its positive end
and places the latter in the matrix row.  The native `Strip` carrier takes
the positive end as `input` and the negative end as `output`, while the
native stage matrix puts `output` in the row.

The directly defined manuscript entry below counts exactly the same maps
and the same oriented integral classes, with the positive end in the row.
It is the transpose of the native matrix.  No map is reversed, and no
coefficient is inverted.  Both the curved identity and square zero carry
over to the manuscript convention on the same complete finite carriers.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCurved

open Floer Floer.V4 Floer.SplitProduct GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  {stage : Finset E} (hs : stage ≠ ∅)
  {K : Type} [Field K] (f : E → Kˣ)

local notation "Chord" => mixedStageChord G (P.data stage) stage
local notation "C" => NativeRestoredStage.retainedRegular_properStageCounts
  G φ P hw hRegular stage hs

/-- Direct finite count of the manuscript's arrow `negative → positive`,
with row `positive`, column `negative`, and unchanged native coefficients. -/
def paperCountMatrix : Matrix Chord Chord K := by
  letI : ∀ x y : Chord, Fintype (IsolatedStrip x y) := (C).rigid
  exact fun positive negative ↦
    ∑ q : IsolatedStrip positive negative, (stageModuliWeight G φ f q.val : K)

/-- The directly defined paper count is the native matrix transpose,
solely because the endpoints occupy opposite row/column positions. -/
theorem paperCountMatrix_eq_transpose :
    paperCountMatrix G φ P hw hRegular hs f = ((C).matrixOver f).transpose := rfl

/-- Each original strip in a paper matrix entry has the claimed
physical asymptotic ends, without reversing its source or class. -/
theorem paperCountMatrix_representative_ends
    {negative positive : Chord} (u : Strip (P.data stage) positive negative)
    (t : ChordInterval) :
    u.map (chordStart, t) = negative.val t ∧
      u.map (chordFinish, t) = positive.val t :=
  ⟨u.atOutput t, u.atInput t⟩

/-- The original compactification gives the curved identity in the
manuscript convention, with the same lower and upper potentials. -/
theorem paperCountMatrix_square_eq_diagonal_of_compactification [CharP K 2]
    (hcompact : BoundaryCompactification G φ P hw hs) :
    letI : DecidableEq Chord := Classical.decEq _
    letI : Fintype Chord := (C).chords
    paperCountMatrix G φ P hw hRegular hs f * paperCountMatrix G φ P hw hRegular hs f =
      Matrix.diagonal (fun input : Chord ↦
        lowerPotential G φ P f input + upperPotential G φ P f input) := by
  let _ : DecidableEq Chord := Classical.decEq _
  let _ : Fintype Chord := (C).chords
  rw [paperCountMatrix_eq_transpose, ← Matrix.transpose_mul,
    matrix_square_eq_diagonal_of_compactification G φ P hw hRegular hs f hcompact,
    Matrix.diagonal_transpose]

/-- Same-data potential cancellation gives the literal paper matrix
square zero, under exactly the original compactification premise. -/
theorem paperCountMatrix_square_eq_zero_of_compactification [CharP K 2]
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hcompact : BoundaryCompactification G φ P hw hs) :
    letI : Fintype Chord := (C).chords
    paperCountMatrix G φ P hw hRegular hs f * paperCountMatrix G φ P hw hRegular hs f = 0 := by
  let _ : Fintype Chord := (C).chords
  rw [paperCountMatrix_eq_transpose, ← Matrix.transpose_mul,
    matrix_square_eq_zero_of_compactification G φ P hw hRegular hs f hflow hcompact,
    Matrix.transpose_zero]

/-- The paper's finite count as a linear differential. -/
def paperDifferential : (Chord → K) →ₗ[K] (Chord → K) := by
  letI : Fintype Chord := (C).chords
  exact (paperCountMatrix G φ P hw hRegular hs f).mulVecLin

/-- The paper differential squares to zero on the same full actual
generator carrier, with no independently assumed square identity. -/
theorem paperDifferential_square_eq_zero_of_compactification [CharP K 2]
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hcompact : BoundaryCompactification G φ P hw hs) :
    (paperDifferential G φ P hw hRegular hs f).comp
      (paperDifferential G φ P hw hRegular hs f) = 0 := by
  let _ : Fintype Chord := (C).chords
  change (paperCountMatrix G φ P hw hRegular hs f).mulVecLin.comp
    (paperCountMatrix G φ P hw hRegular hs f).mulVecLin = 0
  rw [← Matrix.mulVecLin_mul,
    paperCountMatrix_square_eq_zero_of_compactification G φ P hw hRegular hs f hflow hcompact,
    Matrix.mulVecLin_zero]

end JainFirst.Pairwise.NativeOrdinaryCurved
