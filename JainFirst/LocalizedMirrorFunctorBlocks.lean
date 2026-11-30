module

public import JainFirst.CurvedAInfinity
import all JainFirst.CurvedAInfinity
import Mathlib.Tactic.FinCases

/-!
# Blocks of a path with a prepended object

The localized mirror functor prepends the source object `T` to a path. The blocks of the
longer path are the blocks of the original path, shifted past the new first input, together
with the initial blocks containing the new input. We compute the insertion terms of each kind.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst

universe u v w

/-- Evaluate `Fin.cons` by cases on the value of the index. -/
theorem finCons_eq_dite {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) (i : Fin (k + 1)) :
    (Fin.cons x f : Fin (k + 1) → α) i =
      if h : (i : ℕ) = 0 then x else f ⟨i - 1, by have := i.isLt; omega⟩ := by
  refine Fin.cases ?_ (fun t ↦ ?_) i
  · simp
  · simp

namespace AInfinityBlock

variable {n : ℕ}

/-- A block of a path, regarded as a block of the path with one more input in front. -/
@[expose]
def shift (b : AInfinityBlock n) : AInfinityBlock (n + 1) :=
  ⟨b.1.castSucc, ⟨b.2 + 1, by
    have := b.2.isLt
    have := b.1.isLt
    simp only [Fin.val_castSucc]
    omega⟩⟩

end AInfinityBlock

/-- The first `i + 1` objects of a path. -/
@[expose]
def prefixPath {O : Type u} {n : ℕ} (X : Fin (n + 1) → O) (i : Fin (n + 1)) :
    Fin (i + 1) → O :=
  fun t ↦ X ⟨t, by have := t.isLt; omega⟩

/-- The objects of a path from position `i` on. -/
@[expose]
def suffixPath {O : Type u} {n : ℕ} (X : Fin (n + 1) → O) (i : Fin (n + 1)) :
    Fin (n - i + 1) → O :=
  fun t ↦ X ⟨i + t, by have := t.isLt; have := i.isLt; omega⟩

/-- The first `i` inputs. -/
@[expose]
def prefixInputs {M : Type*} {n : ℕ} (x : Fin n → M) (i : Fin (n + 1)) : Fin i → M :=
  fun t ↦ x ⟨t, by have := t.isLt; have := i.isLt; omega⟩

/-- The inputs from position `i` on. -/
@[expose]
def suffixInputs {M : Type*} {n : ℕ} (x : Fin n → M) (i : Fin (n + 1)) : Fin (n - i) → M :=
  fun t ↦ x ⟨i + t, by have := t.isLt; have := i.isLt; omega⟩

/-- Close a goal comparing two evaluations of a path or tuple at explicit indices. -/
macro "fin_index_tac" : tactic =>
  `(tactic| all_goals ((repeat' split_ifs) <;> first
    | with_reducible rfl
    | (exfalso; (try split_ifs at *) <;> omega)
    | (congr 1; ext; simp only [Fin.val_mk, Fin.val_cast, Fin.val_castSucc];
        (try split_ifs at *) <;> omega)))

/-- Resolve the conditionals in an index comparison by `omega`, then compare the indices. -/
macro "fin_cases_tac" : tactic =>
  `(tactic| ((all_goals (try simp (disch := omega) only [dite_eq_left, dite_eq_right,
      ite_eq_left, ite_eq_right])); (all_goals first
        | (exfalso; omega)
        | exact congrArg _ (Fin.ext (by
            (try simp only [Fin.val_mk, Fin.val_cast, Fin.val_castSucc]); omega)))))

namespace ParityLinearQuiver

variable {R : Type w} [CommRing R] {O : Type u} (Q : ParityLinearQuiver.{u, v, w} R O)

/-- Projecting and including again does not change an included cochain, also when its
endpoints are only propositionally the given ones. -/
theorem ι_π_ι {A B A' B' : O} (hA : A' = A) (hB : B' = B) (y : Q.hom A' B') :
    Q.ι A B (Q.π A B (Q.ι A' B' y)) = Q.ι A' B' y := by
  subst hA hB
  rw [Q.π_ι]

namespace Operations

variable {Q} (m : Q.Operations)

/-- Extended operations on paths of equal length with the same objects and inputs agree. -/
theorem extend_congr {k k' : ℕ} (h : k = k') {Y : Fin (k + 1) → O} {Y' : Fin (k' + 1) → O}
    (hY : ∀ i : Fin (k + 1), Y i = Y' (Fin.cast (by omega) i))
    {z : Fin k → Q.ambient} {z' : Fin k' → Q.ambient}
    (hz : ∀ i : Fin k, z i = z' (Fin.cast h i)) : m.extend Y z = m.extend Y' z' := by
  subst h
  have hY' : Y = Y' := funext fun i ↦ (hY i).trans (by simp)
  have hz' : z = z' := funext fun i ↦ (hz i).trans (by simp)
  rw [hY', hz']

/-- Prepending the same object and input to two paths and tuples that agree pointwise gives
the same extended operation. -/
theorem extend_cons_congr {k k' : ℕ} (h : k = k') (T : O) {Y : Fin (k + 1) → O}
    {Y' : Fin (k' + 1) → O} (hY : ∀ i : Fin (k + 1), Y i = Y' (Fin.cast (by omega) i))
    (y : Q.ambient) {z : Fin k → Q.ambient} {z' : Fin k' → Q.ambient}
    (hz : ∀ i : Fin k, z i = z' (Fin.cast h i)) :
    m.extend (Fin.cons T Y) (Fin.cons y z) = m.extend (Fin.cons T Y') (Fin.cons y z') := by
  subst h
  have hY' : Y = Y' := funext fun i ↦ (hY i).trans (by simp)
  have hz' : z = z' := funext fun i ↦ (hz i).trans (by simp)
  rw [hY', hz']

/-- The extended nullary operation is the included curvature. -/
theorem extend_nullary (Y : Fin 1 → O) (z : Fin 0 → Q.ambient) :
    m.extend Y z = Q.ι (Y 0) (Y 0) (m.curvature (Y 0)) := by
  have hY : Y = ![Y 0] := by
    funext i
    fin_cases i
    rfl
  have hz : z = ![] := funext fun i ↦ i.elim0
  rw [hY, hz, extend_zero]
  rfl

/-- An extended operation lands in the Hom module of its endpoints. -/
theorem ι_π_extend {k : ℕ} (Y : Fin (k + 1) → O) (z : Fin k → Q.ambient) {A B : O}
    (hA : Y 0 = A) (hB : Y (Fin.last k) = B) :
    Q.ι A B (Q.π A B (m.extend Y z)) = m.extend Y z := by
  rw [extend_apply]
  exact Q.ι_π_ι hA hB _


/-- The blocks of a path with one more input are the initial blocks, of every length, and the
shifted blocks of the shorter path. -/
theorem sum_blocks_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : AInfinityBlock (n + 1) → M) :
    ∑ b, f b = ∑ s : Fin (n + 2), f ⟨s, 0⟩ + ∑ b : AInfinityBlock n, f b.shift := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp_rw [Fin.sum_univ_succ (n := n + 1 - _)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hz : ∑ q : Fin (n + 1 - ↑(Fin.last (n + 1))), f ⟨Fin.last (n + 1), q.succ⟩ = 0 :=
    Finset.sum_eq_zero fun q _ ↦ absurd q.isLt (by simp)
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Fintype.sum_equiv (finCongr (by simp only [Fin.val_castSucc]; omega)) _ _
    (fun q ↦ ?_)
  rfl

section Indices

variable {M : Type*} {n : ℕ}

private theorem shift_innerPath (T : O) (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (h : b.shift.length + 1 = b.length + 1)
    (i : Fin (b.shift.length + 1)) :
    b.shift.innerPath (Fin.cons T X) i = b.innerPath X (Fin.cast h i) := by
  have := b.2.isLt
  simp only [AInfinityBlock.innerPath, AInfinityBlock.shift, AInfinityBlock.start,
    finCons_eq_dite]
  fin_index_tac

private theorem shift_innerInputs (z : M) (x : Fin n → M) (b : AInfinityBlock n)
    (h : b.shift.length = b.length)
    (i : Fin b.shift.length) :
    b.shift.innerInputs (Fin.cons z x) i = b.innerInputs x (Fin.cast h i) := by
  have := b.2.isLt
  simp only [AInfinityBlock.innerInputs, AInfinityBlock.shift, AInfinityBlock.start,
    finCons_eq_dite]
  fin_index_tac

private theorem shift_outerPath (T : O) (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (h : b.shift.outerArity + 1 = b.outerArity + 1 + 1)
    (i : Fin (b.shift.outerArity + 1)) :
    b.shift.outerPath (Fin.cons T X) i =
      (Fin.cons T (b.outerPath X) : Fin (b.outerArity + 1 + 1) → O) (Fin.cast h i) := by
  have h1 := b.1.isLt
  have h2 := b.2.isLt
  have h3 := i.isLt
  simp only [AInfinityBlock.shift, AInfinityBlock.outerArity, AInfinityBlock.tail,
    AInfinityBlock.start, AInfinityBlock.length, Fin.val_castSucc] at h3
  simp only [AInfinityBlock.outerPath, AInfinityBlock.shift, AInfinityBlock.start,
    AInfinityBlock.length, finCons_eq_dite, Fin.val_cast, Fin.val_castSucc]
  by_cases c1 : (i : ℕ) ≤ b.snd + 1 <;> by_cases c2 : (i : ℕ) = 0
  all_goals fin_cases_tac

private theorem shift_replaceInputs (z : M) (x : Fin n → M) (y : M) (b : AInfinityBlock n)
    (h : b.shift.outerArity = b.outerArity + 1)
    (i : Fin b.shift.outerArity) :
    b.shift.replaceInputs (Fin.cons z x) y i =
      (Fin.cons z (b.replaceInputs x y) : Fin (b.outerArity + 1) → M) (Fin.cast h i) := by
  have h1 := b.1.isLt
  have h2 := b.2.isLt
  have h3 := i.isLt
  simp only [AInfinityBlock.shift, AInfinityBlock.outerArity, AInfinityBlock.tail,
    AInfinityBlock.start, AInfinityBlock.length, Fin.val_castSucc] at h3
  simp only [AInfinityBlock.replaceInputs, AInfinityBlock.shift, AInfinityBlock.start,
    AInfinityBlock.length, finCons_eq_dite, Fin.val_cast, Fin.val_castSucc]
  fin_index_tac

private theorem initial_innerPath (T : O) (X : Fin (n + 1) → O) (i : Fin (n + 1))
    (h : AInfinityBlock.length (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) + 1 = i + 1 + 1)
    (t : Fin (AInfinityBlock.length (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) + 1)) :
    AInfinityBlock.innerPath (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons T X) t =
      (Fin.cons T (prefixPath X i) : Fin (i + 1 + 1) → O) (Fin.cast h t) := by
  simp only [AInfinityBlock.innerPath, AInfinityBlock.start, prefixPath, finCons_eq_dite,
    Fin.val_cast, Fin.val_zero, zero_add]

private theorem initial_innerInputs (z : M) (x : Fin n → M) (i : Fin (n + 1))
    (h : AInfinityBlock.length (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) = i + 1)
    (t : Fin (AInfinityBlock.length (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)))) :
    AInfinityBlock.innerInputs (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons z x) t =
      (Fin.cons z (prefixInputs x i) : Fin (i + 1) → M) (Fin.cast h t) := by
  simp only [AInfinityBlock.innerInputs, AInfinityBlock.start, prefixInputs, finCons_eq_dite,
    Fin.val_cast, Fin.val_zero, zero_add]

private theorem initial_outerPath (T : O) (X : Fin (n + 1) → O) (i : Fin (n + 1))
    (h : AInfinityBlock.outerArity (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) + 1 = n - i + 1 + 1)
    (t : Fin (AInfinityBlock.outerArity (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) + 1)) :
    AInfinityBlock.outerPath (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons T X) t =
      (Fin.cons T (suffixPath X i) : Fin (n - i + 1 + 1) → O) (Fin.cast h t) := by
  have h1 := i.isLt
  have h3 : (t : ℕ) < _ := (Fin.cast h t).isLt
  simp only [AInfinityBlock.outerPath, AInfinityBlock.start, AInfinityBlock.length,
    suffixPath, finCons_eq_dite, Fin.val_cast, Fin.val_zero, Fin.val_succ]
  by_cases c : (t : ℕ) = 0
  all_goals fin_cases_tac

private theorem initial_replaceInputs (z : M) (x : Fin n → M) (y : M) (i : Fin (n + 1))
    (h : AInfinityBlock.outerArity (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) = n - i + 1)
    (t : Fin (AInfinityBlock.outerArity (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)))) :
    AInfinityBlock.replaceInputs (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons z x) y t =
      (Fin.cons y (suffixInputs x i) : Fin (n - i + 1) → M) (Fin.cast h t) := by
  have h1 := i.isLt
  have h3 : (t : ℕ) < _ := (Fin.cast h t).isLt
  simp only [AInfinityBlock.replaceInputs, AInfinityBlock.start, AInfinityBlock.length,
    suffixInputs, finCons_eq_dite, Fin.val_cast, Fin.val_zero, Fin.val_succ]
  fin_index_tac

private theorem curvature_outerPath (T : O) (X : Fin (n + 1) → O)
    (h : AInfinityBlock.outerArity (⟨0, 0⟩ : AInfinityBlock (n + 1)) + 1 = n + 1 + 1 + 1)
    (t : Fin (AInfinityBlock.outerArity (⟨0, 0⟩ : AInfinityBlock (n + 1)) + 1)) :
    AInfinityBlock.outerPath (⟨0, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons T X) t =
      (Fin.cons T (Fin.cons T X) : Fin (n + 1 + 1 + 1) → O) (Fin.cast h t) := by
  have h3 : (t : ℕ) < _ := (Fin.cast h t).isLt
  simp only [AInfinityBlock.outerPath, AInfinityBlock.start, AInfinityBlock.length,
    finCons_eq_dite, Fin.val_cast, Fin.val_zero]
  by_cases c1 : (t : ℕ) = 0 <;> by_cases c2 : (t : ℕ) = 1
  all_goals fin_cases_tac

private theorem curvature_replaceInputs (z : M) (x : Fin n → M) (y : M)
    (h : AInfinityBlock.outerArity (⟨0, 0⟩ : AInfinityBlock (n + 1)) = n + 1 + 1)
    (t : Fin (AInfinityBlock.outerArity (⟨0, 0⟩ : AInfinityBlock (n + 1)))) :
    AInfinityBlock.replaceInputs (⟨0, 0⟩ : AInfinityBlock (n + 1)) (Fin.cons z x) y t =
      (Fin.cons y (Fin.cons z x) : Fin (n + 1 + 1) → M) (Fin.cast h t) := by
  have h3 : (t : ℕ) < _ := (Fin.cast h t).isLt
  simp only [AInfinityBlock.replaceInputs, AInfinityBlock.start, AInfinityBlock.length,
    finCons_eq_dite, Fin.val_cast, Fin.val_zero]
  by_cases c1 : (t : ℕ) = 0 <;> by_cases c2 : (t : ℕ) = 1
  all_goals fin_cases_tac

end Indices

/-- A shifted block of the prepended path inserts into the outer operation after the
prepended input. -/
theorem insertion_cons_shift {n : ℕ} (T : O) (X : Fin (n + 1) → O) (z : Q.ambient)
    (x : Fin n → Q.ambient) (b : AInfinityBlock n) :
    m.insertion (Fin.cons T X) b.shift (Fin.cons z x) =
      m.extend (Fin.cons T (b.outerPath X))
        (Fin.cons z (b.replaceInputs x (m.extend (b.innerPath X) (b.innerInputs x)))) := by
  have h1 := b.1.isLt
  have h2 := b.2.isLt
  rw [insertion_apply]
  have hl : b.shift.length = b.length := by simp [AInfinityBlock.shift, AInfinityBlock.length]
  rw [m.extend_congr hl (shift_innerPath T X b _) (shift_innerInputs z x b hl)]
  have ho : b.shift.outerArity = b.outerArity + 1 := by
    simp only [AInfinityBlock.shift, AInfinityBlock.outerArity, AInfinityBlock.tail,
      AInfinityBlock.start, AInfinityBlock.length, Fin.val_castSucc]
    omega
  exact m.extend_congr ho (shift_outerPath T X b _) (shift_replaceInputs z x _ b ho)

/-- An initial block of positive length, containing the prepended input. -/
theorem insertion_cons_initial {n : ℕ} (T : O) (X : Fin (n + 1) → O) (z : Q.ambient)
    (x : Fin n → Q.ambient) (i : Fin (n + 1)) :
    m.insertion (Fin.cons T X) ⟨i.succ, 0⟩ (Fin.cons z x) =
      m.extend (Fin.cons T (suffixPath X i))
        (Fin.cons (m.extend (Fin.cons T (prefixPath X i)) (Fin.cons z (prefixInputs x i)))
          (suffixInputs x i)) := by
  have hi := i.isLt
  rw [insertion_apply]
  have hl : AInfinityBlock.length (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) = i + 1 := by
    simp [AInfinityBlock.length]
  rw [m.extend_congr hl (initial_innerPath T X i _) (initial_innerInputs z x i hl)]
  have ho : AInfinityBlock.outerArity (⟨i.succ, 0⟩ : AInfinityBlock (n + 1)) = n - i + 1 := by
    simp only [AInfinityBlock.outerArity, AInfinityBlock.tail, AInfinityBlock.start,
      AInfinityBlock.length, Fin.val_zero, Fin.val_succ]
    omega
  exact m.extend_congr ho (initial_outerPath T X i _) (initial_replaceInputs z x _ i ho)

/-- The curvature insertion at the prepended object. -/
theorem insertion_cons_curvature {n : ℕ} (T : O) (X : Fin (n + 1) → O) (z : Q.ambient)
    (x : Fin n → Q.ambient) :
    m.insertion (Fin.cons T X) ⟨0, 0⟩ (Fin.cons z x) =
      m.extend (Fin.cons T (Fin.cons T X))
        (Fin.cons (Q.ι T T (m.curvature T)) (Fin.cons z x)) := by
  rw [insertion_apply]
  change m.extend _ (AInfinityBlock.replaceInputs _ _ (m.extend (n := 0) _ _)) = _
  rw [extend_nullary]
  have ho : AInfinityBlock.outerArity (⟨0, 0⟩ : AInfinityBlock (n + 1)) = n + 1 + 1 := by
    simp only [AInfinityBlock.outerArity, AInfinityBlock.tail, AInfinityBlock.start,
      AInfinityBlock.length, Fin.val_zero]
    omega
  exact m.extend_congr ho (curvature_outerPath T X _) (curvature_replaceInputs z x _ ho)

/-- A curvature insertion at an object of zero curvature vanishes, also after prepending. -/
theorem extend_cons_curvature_zero {n : ℕ} (T : O) (X : Fin (n + 1) → O) (z : Q.ambient)
    (x : Fin n → Q.ambient) (p : Fin (n - ((0 : Fin (n + 1)) : ℕ) + 1))
    (hc : ∀ t, m.curvature (X t) = 0) :
    m.extend (Fin.cons T (AInfinityBlock.outerPath (⟨0, p⟩ : AInfinityBlock n) X))
      (Fin.cons z (AInfinityBlock.replaceInputs (⟨0, p⟩ : AInfinityBlock n) x
        (m.extend (n := 0) (AInfinityBlock.innerPath (⟨0, p⟩ : AInfinityBlock n) X)
          (AInfinityBlock.innerInputs (⟨0, p⟩ : AInfinityBlock n) x)))) = 0 := by
  rw [extend_nullary]
  erw [hc, map_zero]
  refine (m.extend _).map_coord_zero (Fin.succ ⟨p, ?_⟩) ?_
  · simp only [AInfinityBlock.outerArity, AInfinityBlock.start, AInfinityBlock.tail]
    omega
  · rw [finCons_eq_dite]
    simp [AInfinityBlock.replaceInputs, AInfinityBlock.start]

end Operations

end ParityLinearQuiver

end JainFirst
