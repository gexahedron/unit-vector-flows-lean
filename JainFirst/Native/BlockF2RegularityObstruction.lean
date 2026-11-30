module

public import JainFirst.DiscSplit
public import JainFirst.DiscRotatingFredholm
import all JainFirst.DiscSplit
import all Mathlib.Basic.Real.Basic

/-!
# A numerical low index does not imply rank-three regularity

The existing scalar rotating-boundary theory gives explicit rank-three Fredholm
operators of index one and two with a nonzero cokernel. The obstruction is the
partial index `-2` in one summand. Consequently an integer index bound does not
replace control of the coupled partial indices or a genuine strip classification.

These are compact model boundary problems, not claimed linearizations of native
block strips. The actual block obstruction to applying scalar regularity is the
full two-dimensional projection proved in `BlockF2Coupling`.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JainFirst.DiscSobolev

local instance : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def testPartialIndices (m : ℤ) : Fin 3 → ℤ := ![m, 0, -2]

private theorem test_not_surjective (m : ℤ) :
    ¬ Surjective (splitRotatingDbarL (p := 4) (by norm_num) (testPartialIndices m)) := by
  intro h
  have hs : Surjective (rotatingDbarL (q := 4) (by norm_num) (-2)) := by
    intro f
    obtain ⟨u, hu⟩ := h (fun _ ↦ f)
    exact ⟨u 2, congrFun hu 2⟩
  have he := (rotatingDbarL_surjective_iff (p := 4) (by norm_num) (-2)).mp hs
  norm_num at he

/-- A genuine six-real-dimensional split boundary operator is Fredholm of index one
and fails surjectivity. Its partial indices are exactly `(0, 0, -2)`. -/
theorem rankThree_index_one_not_regular :
    let D := splitRotatingDbarL (p := 4) (by norm_num) ![(0 : ℤ), 0, -2]
    D.IsFredholm ∧ D.index = 1 ∧ ¬ Surjective D := by
  obtain ⟨hF, hI⟩ := splitRotatingDbarL_isFredholm_index (p := 4) (by norm_num)
    (testPartialIndices 0)
  refine ⟨hF, ?_, test_not_surjective 0⟩
  simpa [testPartialIndices, Fin.sum_univ_three] using hI

/-- Index two also fails to force rank-three regularity. The partial indices are
exactly `(1, 0, -2)`, retaining the same nonzero cokernel. -/
theorem rankThree_index_two_not_regular :
    let D := splitRotatingDbarL (p := 4) (by norm_num) ![(1 : ℤ), 0, -2]
    D.IsFredholm ∧ D.index = 2 ∧ ¬ Surjective D := by
  obtain ⟨hF, hI⟩ := splitRotatingDbarL_isFredholm_index (p := 4) (by norm_num)
    (testPartialIndices 1)
  refine ⟨hF, ?_, test_not_surjective 1⟩
  simpa [testPartialIndices, Fin.sum_univ_three] using hI

end JainFirst.Native.Slice.Block
