module

public import JainFirst.ParityStrictFunctor
public import JainFirst.TwistedUnits
import Mathlib.Algebra.BigOperators.Fin

/-!
# Seidel's unit conditions and insertion cochains

`UnitCondition m e d n` is the condition `(U_{d,n})` of Lemma 2.1: all higher
operations below `d` kill units, and the first `n` unit slots in arity `d` vanish.
The binary unit laws are separate; they are identities rather than vanishing conditions.
Inputs are in the project's source-to-target order, so the slot numbered `n` is
immediately after the first `n` inputs.

`unitInsertion` is the multilinear cochain obtained by inserting the chosen unit into
an operation. `stepComponents` gives exactly the two corrections in (2.4), with all
other components except the identity unary component zero.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Seidel

universe u v w

variable {K : Type w} [CommRing K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O}

/-- Seidel's condition `(U_{d,n})`, with the binary laws kept separate. -/
@[expose]
def UnitCondition (m : Q.Operations) (e : ∀ X, Q.hom X X) (d n : ℕ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (X : Fin (k + 1) → O) (x : Fin k → Q.ambient)
    (p : Fin k), (k < d ∨ k = d ∧ p.val < n) →
    X p.castSucc = X p.succ →
    x p = Q.ι (X p.castSucc) (X p.castSucc) (e (X p.castSucc)) →
    m.extend X x = 0

/-- The starting condition is automatic once the binary laws have been arranged. -/
theorem unitCondition_three_zero (m : Q.Operations) (e : ∀ X, Q.hom X X) :
    UnitCondition m e 3 0 := by
  intro k hk X x p hp
  omega

/-- A condition on more slots includes the condition on fewer slots. -/
theorem UnitCondition.mono_slots {m : Q.Operations} {e : ∀ X, Q.hom X X}
    {d n n' : ℕ} (h : UnitCondition m e d n) (hn : n' ≤ n) :
    UnitCondition m e d n' := by
  intro k hk X x p hp hX hx
  apply h k hk X x p _ hX hx
  rcases hp with hp | ⟨rfl, hp⟩
  · exact Or.inl hp
  · exact Or.inr ⟨rfl, lt_of_lt_of_le hp hn⟩

/-- Finishing all slots at one arity is exactly the starting condition at the next arity. -/
theorem unitCondition_next_arity (m : Q.Operations) (e : ∀ X, Q.hom X X) (d : ℕ) :
    UnitCondition m e d d ↔ UnitCondition m e (d + 1) 0 := by
  constructor
  · intro h k hk X x p hp hX hx
    apply h k hk X x p _ hX hx
    have := p.isLt
    rcases hp with hp | ⟨hp, hp'⟩
    · omega
    · omega
  · intro h k hk X x p hp hX hx
    apply h k hk X x p _ hX hx
    exact Or.inl (by rcases hp with hp | ⟨hp, _⟩ <;> omega)

/-- Strict units satisfy every finite stage of Seidel's unit conditions. -/
theorem StrictUnits.unitCondition [CharP K 2] {C : AInfinityCategory Q} (U : C.StrictUnits)
    (d n : ℕ) : UnitCondition C.m U.unit d n := by
  intro k hk X x p _ hX hx
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  exact U.higher X x p hX hx

/-- All completed finite stages supply the actual strict-unit structure. -/
def strictUnitsOfConditions [CharP K 2] (C : AInfinityCategory Q) (e : ∀ X, Q.hom X X)
    (heven : ∀ X, e X ∈ (Q.grading X X).piece 0)
    (hclosed : ∀ X, C.m.differential X X (e X) = 0)
    (hleft : ∀ X Y (a : Q.hom X Y), C.m.comp X X Y (e X) a = a)
    (hright : ∀ X Y (a : Q.hom X Y), C.m.comp X Y Y a (e Y) = a)
    (h : ∀ d, 3 ≤ d → UnitCondition C.m e d d) : C.StrictUnits where
  unit := e
  even := heven
  differential_unit := hclosed
  unit_comp := hleft
  comp_unit := hright
  higher {k} X x p hX hx :=
    h (k + 3) (by omega) (k + 3) (by omega) X x p
      (Or.inr ⟨rfl, p.isLt⟩) hX hx

/-- The order-preserving surjection duplicating vertex `j`. -/
def duplicateIndex {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i.val ≤ j.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- The path with the vertex at the unit slot repeated. -/
def duplicatePath {n : ℕ} (X : Fin (n + 1) → O) (j : Fin (n + 1)) :
    Fin (n + 1 + 1) → O := X ∘ duplicateIndex j

/-- Duplicating a vertex preserves the source of a path. -/
@[simp]
theorem duplicatePath_zero {n : ℕ} (X : Fin (n + 1) → O) (j : Fin (n + 1)) :
    duplicatePath X j 0 = X 0 := by
  simp [duplicatePath, duplicateIndex]

/-- Duplicating a vertex preserves the target of a path. -/
@[simp]
theorem duplicatePath_last {n : ℕ} (X : Fin (n + 1) → O) (j : Fin (n + 1)) :
    duplicatePath X j (Fin.last (n + 1)) = X (Fin.last n) := by
  simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_last]
  rw [dite_eq_right (by omega)]
  rfl

/-- The new edge starts at the chosen vertex. -/
@[simp]
theorem duplicatePath_slot_left {n : ℕ} (X : Fin (n + 1) → O)
    (j : Fin (n + 1)) : duplicatePath X j j.castSucc = X j := by
  simp [duplicatePath, duplicateIndex]

/-- The new edge ends at the same chosen vertex. -/
@[simp]
theorem duplicatePath_slot_right {n : ℕ} (X : Fin (n + 1) → O)
    (j : Fin (n + 1)) : duplicatePath X j j.succ = X j := by
  simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_succ]
  rw [dite_eq_right (by omega)]
  rfl

/-- An old edge retains its source after the new unit edge is inserted. -/
theorem duplicatePath_old_left {n : ℕ} (X : Fin (n + 1) → O)
    (j : Fin (n + 1)) (i : Fin n) :
    duplicatePath X j (j.succAbove i).castSucc = X i.castSucc := by
  by_cases hi : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j i hi]
    simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_castSucc]
    rw [dite_eq_left (by exact le_of_lt hi)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j i (le_of_not_gt hi)]
    simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_castSucc,
      Fin.val_succ]
    change ¬ i.val < j.val at hi
    rw [dite_eq_right (by omega)]
    rfl

/-- An old edge retains its target after the new unit edge is inserted. -/
theorem duplicatePath_old_right {n : ℕ} (X : Fin (n + 1) → O)
    (j : Fin (n + 1)) (i : Fin n) :
    duplicatePath X j (j.succAbove i).succ = X i.succ := by
  by_cases hi : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j i hi]
    simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_castSucc,
      Fin.val_succ]
    rw [dite_eq_left (by exact hi)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j i (le_of_not_gt hi)]
    simp only [duplicatePath, Function.comp_apply, duplicateIndex, Fin.val_succ]
    change ¬ i.val < j.val at hi
    rw [dite_eq_right (by omega)]
    rfl

/-- Inserting a fixed unit into the next operation gives a multilinear cochain on the old
path. The ambient presentation avoids any choice of identifications of Hom modules. -/
def unitInsertion (m : Q.Operations) (e : ∀ X, Q.hom X X) {n : ℕ}
    (X : Fin (n + 1) → O) (j : Fin (n + 1)) :
    MultilinearMap (RingHom.id K) (fun i : Fin n ↦ Q.hom (X i.castSucc) (X i.succ))
      (Q.hom (X 0) (X (Fin.last n))) :=
  (Q.π (X 0) (X (Fin.last n))).compMultilinearMap
    (((m.extend (duplicatePath X j)).curryMid j
      (Q.ι (X j) (X j) (e (X j)))).compLinearMap fun i ↦
        Q.ι (X i.castSucc) (X i.succ))

/-- Evaluation of the insertion cochain is literal insertion of the unit in path order. -/
theorem unitInsertion_apply (m : Q.Operations) (e : ∀ X, Q.hom X X) {n : ℕ}
    (X : Fin (n + 1) → O) (j : Fin (n + 1))
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    unitInsertion m e X j x = Q.π (X 0) (X (Fin.last n))
      (m.extend (duplicatePath X j) (Fin.insertNth j (Q.ι (X j) (X j) (e (X j)))
        (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)))) := by
  simp only [unitInsertion, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.curryMid_apply_apply]

private theorem project_included_mem {X Y X' Y' : O} (hX : X = X') (hY : Y = Y')
    {p : ZMod 2} {a : Q.hom X Y} (ha : a ∈ (Q.grading X Y).piece p) :
    Q.π X' Y' (Q.ι X Y a) ∈ (Q.grading X' Y').piece p := by
  subst X' Y'
  simpa only [Q.π_ι] using ha

/-- Inserting an even unit into `mⁿ⁺¹` gives the required functor degree `1 - n`. -/
theorem unitInsertion_mem_grade (m : Q.Operations) (hm : m.RespectsGrading)
    (e : ∀ X, Q.hom X X) (he : ∀ X, e X ∈ (Q.grading X X).piece 0)
    {n : ℕ} (X : Fin (n + 1) → O) (j : Fin (n + 1)) (p : Fin n → ZMod 2)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ))
    (hx : ∀ i, x i ∈ (Q.grading (X i.castSucc) (X i.succ)).piece (p i)) :
    unitInsertion m e X j x ∈
      (Q.grading (X 0) (X (Fin.last n))).piece ((∑ i, p i) + (1 - n : ZMod 2)) := by
  let Y := duplicatePath X j
  let a : Fin (n + 1) → Q.ambient := Fin.insertNth j (Q.ι (X j) (X j) (e (X j)))
    (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i))
  let y := fun i : Fin (n + 1) ↦ Q.π (Y i.castSucc) (Y i.succ) (a i)
  let q : Fin (n + 1) → ZMod 2 := Fin.insertNth j (0 : ZMod 2) p
  have hy : ∀ i, y i ∈ (Q.grading (Y i.castSucc) (Y i.succ)).piece (q i) := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with hij | ⟨r, hir⟩
    · subst i
      change Q.π _ _ (a j) ∈ (Q.grading (Y j.castSucc) (Y j.succ)).piece (q j)
      rw [show a j = Q.ι (X j) (X j) (e (X j)) from Fin.insertNth_apply_same _ _ _,
        show q j = 0 from Fin.insertNth_apply_same _ _ _]
      exact project_included_mem (duplicatePath_slot_left X j).symm
        (duplicatePath_slot_right X j).symm (he (X j))
    · subst i
      change Q.π _ _ (a (j.succAbove r)) ∈
        (Q.grading (Y (j.succAbove r).castSucc) (Y (j.succAbove r).succ)).piece
          (q (j.succAbove r))
      rw [show a (j.succAbove r) = Q.ι (X r.castSucc) (X r.succ) (x r) from
        Fin.insertNth_apply_succAbove _ _ _ _,
        show q (j.succAbove r) = p r from Fin.insertNth_apply_succAbove _ _ _ _]
      exact project_included_mem (duplicatePath_old_left X j r).symm
        (duplicatePath_old_right X j r).symm (hx r)
  have h := hm (n + 1) Y q y hy
  have hq : (∑ i, q i) + (2 - ((n + 1 : ℕ) : ZMod 2)) =
      (∑ i, p i) + (1 - n : ZMod 2) := by
    rw [show (∑ i, q i) = 0 + ∑ i, p i from Fin.sum_insertNth j 0 p]
    push_cast
    ring
  rw [hq] at h
  rw [unitInsertion_apply, ParityLinearQuiver.Operations.extend_apply]
  exact project_included_mem (duplicatePath_zero X j) (duplicatePath_last X j) h

/-- An insertion cochain is zero whenever the inserted slot is already covered by the
finite-stage unit condition. -/
theorem unitInsertion_eq_zero (m : Q.Operations) (e : ∀ X, Q.hom X X)
    {d s k : ℕ} (h : UnitCondition m e d s) (hk : 3 ≤ k + 1)
    (X : Fin (k + 1) → O) (j : Fin (k + 1))
    (hj : k + 1 < d ∨ k + 1 = d ∧ j.val < s) : unitInsertion m e X j = 0 := by
  apply MultilinearMap.ext
  intro x
  rw [unitInsertion_apply]
  have hz := h (k + 1) hk (duplicatePath X j)
    (Fin.insertNth j (Q.ι (X j) (X j) (e (X j)))
      (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i))) j hj
    (by rw [duplicatePath_slot_left, duplicatePath_slot_right])
    (by rw [Fin.insertNth_apply_same, duplicatePath_slot_left])
  rw [hz, map_zero]
  rfl

/-- The formal components specified in (2.4), with zero components at all unspecified
arities. These are Taylor data; their functor equations require transport of the structure. -/
def stepComponents (m : Q.Operations) (e : ∀ X, Q.hom X X)
    (d n : ℕ) (_hd : 3 ≤ d) (hn : n < d) :
    FunctorComponents (Q := Q) (Q' := Q) id := fun k X ↦
  if _hk₁ : k = 1 then StrictComparison.components (fun X Y ↦ LinearMap.id) k X
  else if hk : k + 1 = d then unitInsertion m e X ⟨n, by omega⟩
  else if hk : k = d then unitInsertion m e X ⟨n, by omega⟩
  else 0

/-- The coordinate change has identity unary component. -/
theorem stepComponents_first (m : Q.Operations) (e : ∀ X, Q.hom X X)
    (d n : ℕ) (hd : 3 ≤ d) (hn : n < d) (X Y : O) :
    (stepComponents m e d n hd hn).first X Y = LinearMap.id := by
  change (stepComponents m e d n hd hn 1 ![X, Y]).curryRight _ = _
  simp only [stepComponents, dite_true]
  exact StrictComparison.first_eq (fun X Y ↦ LinearMap.id) X Y

/-- Components between the unary term and arity `d - 1` vanish. -/
theorem stepComponents_below (m : Q.Operations) (e : ∀ X, Q.hom X X)
    (d n : ℕ) (hd : 3 ≤ d) (hn : n < d) {k : ℕ}
    (hk₁ : k ≠ 1) (hk : k + 1 < d) (X : Fin (k + 1) → O) :
    stepComponents m e d n hd hn k X = 0 := by
  simp only [stepComponents, dite_eq_right hk₁, dite_eq_right (by omega : k + 1 ≠ d),
    dite_eq_right (by omega : k ≠ d)]

/-- The first nonidentity term is precisely insertion into `mᵈ`. -/
theorem stepComponents_pred (m : Q.Operations) (e : ∀ X, Q.hom X X)
    (d n : ℕ) (hd : 3 ≤ d) (hn : n < d) (X : Fin (d - 1 + 1) → O) :
    stepComponents m e d n hd hn (d - 1) X =
      unitInsertion m e X ⟨n, by omega⟩ := by
  simp only [stepComponents, dite_eq_right (by omega : d - 1 ≠ 1),
    dite_eq_left (by omega : d - 1 + 1 = d)]

/-- The second correction is precisely insertion into `mᵈ⁺¹`. -/
theorem stepComponents_current (m : Q.Operations) (e : ∀ X, Q.hom X X)
    (d n : ℕ) (hd : 3 ≤ d) (hn : n < d) (X : Fin (d + 1) → O) :
    stepComponents m e d n hd hn d X = unitInsertion m e X ⟨n, by omega⟩ := by
  simp only [stepComponents, dite_eq_right (by omega : d ≠ 1),
    dite_eq_right (by omega : d + 1 ≠ d), dite_true]

/-- Every component in (2.4) has the required parity degree, including the identity
unary term. Thus no homogeneity premise is left over for these coordinate data. -/
theorem stepComponents_mem_grade (m : Q.Operations) (hm : m.RespectsGrading)
    (e : ∀ X, Q.hom X X) (he : ∀ X, e X ∈ (Q.grading X X).piece 0)
    (d n : ℕ) (hd : 3 ≤ d) (hn : n < d) (k : ℕ) (X : Fin (k + 1) → O)
    (p : Fin k → ZMod 2) (x : ∀ i : Fin k, Q.hom (X i.castSucc) (X i.succ))
    (hx : ∀ i, x i ∈ (Q.grading (X i.castSucc) (X i.succ)).piece (p i)) :
    stepComponents m e d n hd hn k X x ∈
      (Q.grading (X 0) (X (Fin.last k))).piece ((∑ i, p i) + (1 - k : ZMod 2)) := by
  by_cases hk₁ : k = 1
  · subst k
    rw [stepComponents, dite_eq_left rfl, StrictComparison.components_one]
    change x 0 ∈ (Q.grading (X 0) (X 1)).piece ((∑ i, p i) + (1 - 1 : ZMod 2))
    simpa using hx 0
  · by_cases hk : k + 1 = d
    · rw [stepComponents, dite_eq_right hk₁, dite_eq_left hk]
      exact unitInsertion_mem_grade m hm e he X _ p x hx
    · by_cases hkd : k = d
      · rw [stepComponents, dite_eq_right hk₁, dite_eq_right hk, dite_eq_left hkd]
        exact unitInsertion_mem_grade m hm e he X _ p x hx
      · rw [stepComponents, dite_eq_right hk₁, dite_eq_right hk, dite_eq_right hkd]
        exact Submodule.zero_mem _

end JainFirst.AInfinityCategory.Seidel
