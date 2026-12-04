module

public import JainFirst.NativeInterface.V2.OrdinaryStripIndex

/-!
# Retained matched chains of native strips

Blueprint action `cross-block-bubbles--nonstationary-residual-level` (manuscript §3.1, "a constant strip cannot
join generators in different end fibres").

A `MatchedChain` is a nonempty finite chain of actual native strips of one datum and one pair of boundary supports:
the output chord of the first level and the input chord of the last level are the two given exterior chords, and
consecutive levels are joined by equality of the complete intermediate Hamiltonian chords. Stationary levels are
allowed and nothing is asserted about indices, energies or regularity.

* `MatchedChain.exists_nonstationary`: a chain whose exterior chords are distinct has a nonstationary level.
* `MatchedChain.single`: one strip, as a chain of one level; `MatchedChain.energy`: the total energy.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A nonempty finite chain of actual native strips of the datum `A` on the supports `L₀`, `L₁`, joining the
exterior chords `input` (at positive infinity of the last level) and `output` (at negative infinity of the first
level), with equality of the complete intermediate chords. Stationary levels are allowed. -/
structure MatchedChain (A : StripData form) (L₀ L₁ : Set M) (input output : HamiltonianChord A L₀ L₁) where
  /-- The number of levels is `length + 1`. -/
  length : ℕ
  /-- The input chord of each level. -/
  inputs : Fin (length + 1) → HamiltonianChord A L₀ L₁
  /-- The output chord of each level. -/
  outputs : Fin (length + 1) → HamiltonianChord A L₀ L₁
  /-- The levels. -/
  level : ∀ i, Strip A (inputs i) (outputs i)
  /-- Consecutive levels share their complete intermediate chord. -/
  matched : ∀ i : Fin length, inputs i.castSucc = outputs i.succ
  /-- The first level ends at the exterior output chord. -/
  output_eq : outputs 0 = output
  /-- The last level starts at the exterior input chord. -/
  input_eq : inputs (Fin.last length) = input

namespace MatchedChain

variable {A : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}

/-- The total energy of the levels. -/
def energy (c : MatchedChain A L₀ L₁ input output) : ℝ := ∑ i, (c.level i).energy

/-- One strip, as a chain with a single level. -/
def single (u : Strip A input output) : MatchedChain A L₀ L₁ input output where
  length := 0
  inputs := fun _ ↦ input
  outputs := fun _ ↦ output
  level := fun _ ↦ u
  matched := fun i ↦ i.elim0
  output_eq := rfl
  input_eq := rfl

@[simp] theorem single_energy (u : Strip A input output) : (single u).energy = u.energy := by
  change ∑ _i : Fin (0 + 1), u.energy = u.energy
  simp

/-- If every level is stationary, the two exterior chords coincide. -/
theorem input_eq_output_of_stationary (c : MatchedChain A L₀ L₁ input output)
    (h : ∀ i, ¬ (c.level i).Nonstationary) : input = output := by
  have hSelf (i : Fin (c.length + 1)) : c.inputs i = c.outputs i := by
    by_contra hne
    exact h i (NativeInterface.V2.nonstationary_of_distinct_chords (c.level i) hne)
  have hOut : ∀ i : Fin (c.length + 1), c.outputs i = c.outputs 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (c.matched i).symm.trans ((hSelf i.castSucc).trans ih)
  exact c.input_eq.symm.trans ((hSelf (Fin.last c.length)).trans
    ((hOut (Fin.last c.length)).trans c.output_eq))

/-- **A chain joining two distinct exterior chords has a nonstationary level.** No level is removed and no
nonstationarity is assumed. -/
theorem exists_nonstationary (c : MatchedChain A L₀ L₁ input output) (h : input ≠ output) :
    ∃ i, (c.level i).Nonstationary := by
  by_contra hNone
  exact h (c.input_eq_output_of_stationary fun i hi ↦ hNone ⟨i, hi⟩)

end MatchedChain

end JainFirst.Unconditional.CrossBlock
