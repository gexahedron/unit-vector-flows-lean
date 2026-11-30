module

public import JainFirst.StrictifySeidelConditions
import all JainFirst.CurvedAInfinity

/-!
# Arity-wise limits of parity A∞ structures

For a sequence of structures on one fixed parity quiver, changes starting above the
stage number imply that each operation stabilises. The diagonal choice of operations
is again an uncurved A∞ category. All Stasheff equations and grading constraints are
proved from a finite stage. If those stages satisfy Seidel's completed unit conditions,
the limit has actual strict units.

The construction takes a sequence of actual A∞ categories. Constructing this sequence
by (2.4)--(2.5) is a separate obligation, not a field of an assumed strict-model structure.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Seidel

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O}

omit [CharP K 2] in
private theorem extend_eq_of_component_eq {m m' : Q.Operations} {n : ℕ}
    (X : Fin (n + 1) → O) (h : m n X = m' n X) : m.extend X = m'.extend X := by
  simp only [ParityLinearQuiver.Operations.extend, h]

omit [CharP K 2] in
/-- A positive-arity Stasheff expression in order `n` depends only on operations through `n`. -/
theorem positiveStasheff_eq_of_le (m m' : Q.Operations) (n : ℕ)
    (h : ∀ k, k ≤ n → ∀ X, m k X = m' k X) (X : Fin (n + 1) → O)
    (x : Fin n → Q.ambient) : m.positiveStasheff X x = m'.positiveStasheff X x := by
  unfold ParityLinearQuiver.Operations.positiveStasheff
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  let b : AInfinityBlock n := ⟨s.succ, p⟩
  have hi : b.length ≤ n := by have := s.isLt; exact Nat.succ_le_of_lt this
  have ho : b.outerArity ≤ n := by
    have ha := b.arity
    have hb : 0 < b.length := Nat.succ_pos _
    dsimp only [AInfinityBlock.outerArity]
    omega
  rw [ParityLinearQuiver.Operations.insertion_apply,
    ParityLinearQuiver.Operations.insertion_apply]
  rw [extend_eq_of_component_eq (b.innerPath X) (h _ hi _),
    extend_eq_of_component_eq (b.outerPath X) (h _ ho _)]

/-- Operations obtained by taking the arity-`n` operation from stage `n`. -/
@[expose]
def limitOperations (C : ℕ → AInfinityCategory Q) : Q.Operations := fun n ↦ (C n).m n

/-- Stability below successive stage numbers propagates to all later stages. -/
theorem stage_operation_eq_of_le (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X)
    {k s : ℕ} (hks : k ≤ s) (X : Fin (k + 1) → O) :
    (C s).m k X = (C k).m k X := by
  induction s, hks using Nat.le_induction with
  | base => rfl
  | succ s hks ih => rw [h s k hks X, ih]

/-- The limit operation agrees with every stage beyond its arity. -/
theorem limitOperations_eq_stage (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X)
    {k s : ℕ} (hks : k ≤ s) (X : Fin (k + 1) → O) :
    limitOperations C k X = (C s).m k X :=
  (stage_operation_eq_of_le C h hks X).symm

/-- The arity-wise limit retains zero curvature. -/
theorem limitOperations_curvature_zero (C : ℕ → AInfinityCategory Q) (X : O) :
    (limitOperations C).curvature X = 0 := (C 0).curvature_zero X

/-- The arity-wise limit of stabilising uncurved structures is an uncurved A∞ category. -/
@[expose]
def limitCategory (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X) :
    AInfinityCategory Q where
  m := limitOperations C
  respectsGrading n X p x hx := (C n).respectsGrading n X p x hx
  stasheff n X := by
    apply MultilinearMap.ext
    intro x
    change (limitOperations C).stasheff X x = 0
    rw [ParityLinearQuiver.Operations.stasheff_eq_positive _ _ _
      (limitOperations_curvature_zero C)]
    rw [positiveStasheff_eq_of_le _ (C n).m n
      (fun k hk Y ↦ limitOperations_eq_stage C h hk Y)]
    exact (C n).positiveStasheff_eq_zero X x
  curvature_zero := limitOperations_curvature_zero C

/-- Every operation of the limit is precisely the chosen diagonal operation. -/
theorem limitCategory_m (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X) (n : ℕ) :
    (limitCategory C h).m n = (C n).m n := rfl

/-- The differential in the limit is the stage-one differential. -/
theorem limitCategory_differential (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X) (X Y : O) :
    (limitCategory C h).m.differential X Y = (C 1).m.differential X Y := by rfl

/-- Binary composition in the limit is the stage-two binary composition. -/
theorem limitCategory_comp (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X) (X Y Z : O) :
    (limitCategory C h).m.comp X Y Z = (C 2).m.comp X Y Z := by rfl

/-- Completed finite unit conditions, with binary chain unit laws, give strict units on the
actual limit category. The stability and finite-stage unit conditions are explicit premises. -/
def limitStrictUnits (C : ℕ → AInfinityCategory Q)
    (h : ∀ s k, k ≤ s → ∀ X, (C (s + 1)).m k X = (C s).m k X)
    (e : ∀ X, Q.hom X X) (heven : ∀ X, e X ∈ (Q.grading X X).piece 0)
    (hclosed : ∀ X, (C 1).m.differential X X (e X) = 0)
    (hleft : ∀ X Y (a : Q.hom X Y), (C 2).m.comp X X Y (e X) a = a)
    (hright : ∀ X Y (a : Q.hom X Y), (C 2).m.comp X Y Y a (e Y) = a)
    (hunit : ∀ d, 3 ≤ d → UnitCondition (C d).m e d d) : (limitCategory C h).StrictUnits where
  unit := e
  even := heven
  differential_unit := hclosed
  unit_comp := hleft
  comp_unit := hright
  higher {k} X x p hX hx := hunit (k + 3) (by omega) (k + 3) (by omega) X x p
    (Or.inr ⟨rfl, p.isLt⟩) hX hx

end JainFirst.AInfinityCategory.Seidel
