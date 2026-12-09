module

public import JainFirst.Floer.LocalPearlReduction

/-!
# The two-marked sweep predicate of §4.2

`JainFirst.Floer.TriangleTwoMarkedCycles n ev` is a predicate in two free variables,
the counts `n` and the classes `ev`, neither of which is tied to holomorphic discs.
This file records what can and cannot be proved about it as stated.

* Its universal closure is false (`not_forall_triangleTwoMarkedCycles`), since every
  disc boundary class is nonzero.
* For each `n` it has exactly one witness, the family `n i • ∂Bᵢ`
  (`existsUnique_triangleTwoMarkedCycles`), so its existential closure is vacuous.
* It determines the pairing used in the first differential of Lemma 4.2:
  the nonzero degree-one class pairs with `ev i` to `n i`
  (`TriangleTwoMarkedCycles.kronecker`).
-/

@[expose] public noncomputable section

namespace JainFirst.Floer

/-- The canonical family `i ↦ n i • ∂Bᵢ` in `H₁(L; 𝔽₂)`. -/
def triangleTwoMarkedClass (n : Fin 3 → ZMod 2) : Fin 3 → TrineModTwoH₁ :=
  fun i ↦ n i • trineDiscBoundaryModTwo i

theorem triangleTwoMarkedCycles_iff (n : Fin 3 → ZMod 2) (ev : Fin 3 → TrineModTwoH₁) :
    TriangleTwoMarkedCycles n ev ↔ ev = triangleTwoMarkedClass n :=
  funext_iff.symm

theorem triangleTwoMarkedCycles_triangleTwoMarkedClass (n : Fin 3 → ZMod 2) :
    TriangleTwoMarkedCycles n (triangleTwoMarkedClass n) :=
  fun _ ↦ rfl

/-- For each family of counts, the predicate has exactly one witness. -/
theorem existsUnique_triangleTwoMarkedCycles (n : Fin 3 → ZMod 2) :
    ∃! ev, TriangleTwoMarkedCycles n ev :=
  ⟨_, triangleTwoMarkedCycles_triangleTwoMarkedClass n,
    fun ev h ↦ (triangleTwoMarkedCycles_iff n ev).mp h⟩

/-- The predicate is not valid for arbitrary inputs: with all counts one and the zero
family of cycles it fails, because each `∂Bᵢ` is nonzero. -/
theorem not_triangleTwoMarkedCycles_one_zero : ¬ TriangleTwoMarkedCycles 1 0 := by
  intro h
  apply trineDiscBoundaryModTwo_ne_zero 0
  simpa using (h 0).symm

/-- The universal closure of the card is false. -/
theorem not_forall_triangleTwoMarkedCycles :
    ¬ ∀ n ev, TriangleTwoMarkedCycles n ev :=
  fun h ↦ not_triangleTwoMarkedCycles_one_zero (h 1 0)

/-- Under the predicate, the `i`-th cycle vanishes exactly when the `i`-th count does. -/
theorem TriangleTwoMarkedCycles.eq_zero_iff {n : Fin 3 → ZMod 2} {ev : Fin 3 → TrineModTwoH₁}
    (h : TriangleTwoMarkedCycles n ev) (i : Fin 3) : ev i = 0 ↔ n i = 0 := by
  rw [h i]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (n i) with h0 | h1
  · exact h0
  · exact absurd (by simpa [h1] using hz) (trineDiscBoundaryModTwo_ne_zero i)

/-- The pairing used in the first differential of Lemma 4.2: the nonzero
degree-one class evaluates to `n i` on the `i`-th sweep cycle. -/
theorem TriangleTwoMarkedCycles.kronecker {n : Fin 3 → ZMod 2} {ev : Fin 3 → TrineModTwoH₁}
    (h : TriangleTwoMarkedCycles n ev)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0) (i : Fin 3) :
    (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 a (ev i) = n i := by
  rw [h i, map_smul, trine_kronecker_discBoundaryModTwo i a ha, smul_eq_mul, mul_one]

end JainFirst.Floer
