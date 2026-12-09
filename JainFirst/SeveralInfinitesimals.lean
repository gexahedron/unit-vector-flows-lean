module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.Pi

/-!
# One square-zero coefficient ring carrying several boundary bits

The module of first-order labels is `ι → K`; all products of two such labels
vanish. A single mixed complex can therefore carry every vertex label without
introducing quadratic relations between distinct infinitesimal operators.
-/

@[expose] public section
namespace SeveralInfinitesimals

section Coefficients

variable {K ι : Type*} [CommRing K] [CharP K 2]

/-- Simultaneous boundary transport for a vector of mod-two path labels. -/
def pathWeight (b : ι → Bool) : TrivSqZeroExt K (ι → K) :=
  ⟨1, fun i => if b i then 1 else 0⟩

/-- Path labels compose coordinatewise by xor. -/
theorem pathWeight_xor (b c : ι → Bool) :
    pathWeight (K := K) (fun i => (b i).xor (c i)) = pathWeight b * pathWeight c := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul]
    simp [pathWeight]
  · rw [TrivSqZeroExt.snd_mul]
    funext i
    cases hb : b i <;> cases hc : c i <;>
      simp [pathWeight, hb, hc, CharTwo.add_self_eq_zero]

/-- Every simultaneous boundary transport has order dividing two. -/
theorem pathWeight_square (b : ι → Bool) :
    pathWeight (K := K) b * pathWeight b = 1 := by
  rw [← pathWeight_xor]
  apply TrivSqZeroExt.ext
  · rfl
  · funext i
    simp [pathWeight]

end Coefficients

section Operators

variable {A ι : Type*} [Ring A] [CharP A 2]

/-- Extract all first-order commutators from a single square-zero deformation.
There is no equation involving products of different first-order operators. -/
theorem commute_of_square_zero
    (z : TrivSqZeroExt A (ι → A)) (hz : z * z = 0) (i : ι) :
    z.fst * z.snd i = z.snd i * z.fst := by
  apply CharTwo.add_eq_zero.mp
  simpa using congrArg (fun w : TrivSqZeroExt A (ι → A) => w.snd i) hz

end Operators

end SeveralInfinitesimals
