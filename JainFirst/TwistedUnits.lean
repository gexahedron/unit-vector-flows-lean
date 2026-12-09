module

public import JainFirst.TwistedTransportCategory
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedHigherOperations
import all JainFirst.TwistedTransportCategory
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import Mathlib.Tactic.FinCases

/-!
# Units of one-sided twisted complexes

A strict unit of a parity-graded A∞ category is a closed even endomorphism at each object that
is a two-sided identity for the binary operation and is killed by every operation of arity at
least three. The diagonal matrix of strict units of the summands is then closed for the twisted
differential and is a two-sided identity for the twisted binary operation. This gives
cohomological units on the category of one-sided twisted complexes.

Cohomological units alone do not suffice for this construction: the twisted differential of
the diagonal matrix contains the terms `m₂(δ, e) + m₂(e, δ)`, which are only boundaries.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'}

variable (C : AInfinityCategory Q) in
/-- Strict units: a closed even endomorphism at each object, a two-sided identity for the binary
operation, killed by every operation of arity at least three. The last condition is stated on
the ambient extension, so the other inputs are arbitrary cochains. -/
structure StrictUnits where
  /-- The unit cochain at each object. -/
  unit (X : O) : Q.hom X X
  /-- Each unit is even. -/
  even (X : O) : unit X ∈ (Q.grading X X).piece 0
  /-- Each unit is closed. -/
  differential_unit (X : O) : C.m.differential X X (unit X) = 0
  /-- The source unit is a left identity. -/
  unit_comp (X Y : O) (f : Q.hom X Y) : C.m.comp X X Y (unit X) f = f
  /-- The target unit is a right identity. -/
  comp_unit (X Y : O) (f : Q.hom X Y) : C.m.comp X Y Y f (unit Y) = f
  /-- Operations of arity at least three vanish when one input is a unit. -/
  higher {k : ℕ} (X : Fin (k + 3 + 1) → O) (x : Fin (k + 3) → Q.ambient) (p : Fin (k + 3))
    (hX : X p.castSucc = X p.succ)
    (hx : x p = Q.ι (X p.castSucc) (X p.castSucc) (unit (X p.castSucc))) :
    C.m.extend X x = 0

namespace StrictUnits

variable {C : AInfinityCategory Q} (U : C.StrictUnits)

/-- Strict units are cohomological units. -/
@[expose]
def toCohomologicalUnits : C.CohomologicalUnits where
  cycle X := ⟨U.unit X, LinearMap.mem_ker.mpr (U.differential_unit X)⟩
  even := U.even
  left X Y f := by
    rw [U.unit_comp, sub_self]
    exact Submodule.zero_mem _
  right X Y f := by
    rw [U.comp_unit, sub_self]
    exact Submodule.zero_mem _

@[simp]
theorem toCohomologicalUnits_cycle (X : O) :
    (U.toCohomologicalUnits.cycle X : Q.hom X X) = U.unit X :=
  rfl

end StrictUnits

namespace OneSidedTwistedComplex

open HigherPath

variable {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

section UnitMatrix

variable (U : C.StrictUnits) (T : C.OneSidedTwistedComplex)

/-- The diagonal matrix of the units of the summands. -/
@[expose]
def unitMatrix : HomCochains T T :=
  fun i j ↦ if h : i = j then by subst h; exact U.unit (T.label i) else 0

theorem unitMatrix_self (i : Fin T.length) : unitMatrix U T i i = U.unit (T.label i) := by
  simp [unitMatrix]

theorem unitMatrix_of_ne {i j : Fin T.length} (h : i ≠ j) : unitMatrix U T i j = 0 := by
  simp [unitMatrix, h]

/-- The included entries of the unit matrix. -/
theorem ι_unitMatrix (i j : Fin T.length) :
    Q.ι (T.label i) (T.label j) (unitMatrix U T i j) =
      if i = j then Q.ι (T.label i) (T.label i) (U.unit (T.label i)) else 0 := by
  by_cases h : i = j
  · subst h
    simp only [unitMatrix_self, ↓reduceIte]
  · simp only [unitMatrix_of_ne U T h, map_zero, h, ↓reduceIte]

/-- The unit matrix is even. -/
theorem unitMatrix_mem_homPiece : unitMatrix U T ∈ homPiece T T 0 := by
  rw [mem_homPiece_iff]
  intro i j
  by_cases h : i = j
  · subst h
    rw [unitMatrix_self, zero_add, sub_self]
    exact U.even _
  · rw [unitMatrix_of_ne U T h]
    exact Submodule.zero_mem _

end UnitMatrix

section Kill

variable (U : C.StrictUnits)

private theorem add_self_ambient (z : Q.ambient) : z + z = 0 := by
  rw [← two_smul K z, CharTwo.two_eq_zero, zero_smul]

/-- An operation of arity at least three vanishes on a path crossing a threshold of a side
function, when every edge across the threshold carries zero or an included unit. -/
private theorem extend_eq_zero_of_crossing {l : ℕ} (lab : Fin l → O)
    (y : Fin l → Fin l → Q.ambient) (side : Fin l → ℕ) (s : ℕ)
    (hy : ∀ a b, side a ≤ s → s < side b →
      y a b = 0 ∨ (lab a = lab b ∧ y a b = Q.ι (lab a) (lab a) (U.unit (lab a))))
    {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → Fin l) (h0 : side (v 0) ≤ s)
    (h1 : s < side (v (Fin.last r))) :
    C.m.extend (lab ∘ v) (fun e ↦ y (v e.castSucc) (v e.succ)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  obtain ⟨e, hl, hr⟩ := TauCeti.exists_mem_Icc_castSucc_succ (fun t ↦ 2 * side (v t))
    (by omega : k + 3 ≠ 0) (x := 2 * s + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hl' : side (v e.castSucc) ≤ s := by omega
  have hr' : s < side (v e.succ) := by omega
  rcases hy _ _ hl' hr' with h | ⟨hlab, h⟩
  · exact (C.m.extend (lab ∘ v)).map_coord_zero e h
  · exact U.higher (lab ∘ v) _ e hlab h

variable {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

/-- An edge across the slot of a unit-like input carries zero or an included unit. -/
private theorem pathMatrix_unit_crossing
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) (s : Fin n)
    (hx : ∀ p q, Q.ι ((T s.castSucc).label p) ((T s.succ).label q) (x s p q) = 0 ∨
      ((T s.castSucc).label p = (T s.succ).label q ∧
        Q.ι ((T s.castSucc).label p) ((T s.succ).label q) (x s p q) =
          Q.ι ((T s.castSucc).label p) ((T s.castSucc).label p)
            (U.unit ((T s.castSucc).label p))))
    (a b : Vertex (sizes T)) (ha : (block a : ℕ) ≤ s) (hb : (s : ℕ) < block b) :
    pathMatrix T x a b = 0 ∨ (pathLabel T a = pathLabel T b ∧
      pathMatrix T x a b = Q.ι (pathLabel T a) (pathLabel T a) (U.unit (pathLabel T a))) := by
  by_cases hn : (block b : ℕ) = (block a : ℕ) + 1
  · have ha' : block a = s.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    have hb' : block b = s.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [pathMatrix_next T x a b s ha' hb']
    simp only [inputEntry, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [label_eq T a ha', label_eq T b hb']
    exact hx _ _
  · have hne : block a ≠ block b := fun h ↦ by rw [h] at ha; omega
    left
    rw [pathMatrix, dite_eq_right hne, dite_eq_right hn]

/-- The entries of a marked path operation as raw sums over intermediate vertex lists. -/
private theorem ι_multipleOperation_raw
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    Q.ι ((T 0).label i) ((T (Fin.last n)).label j) (multipleOperation T (φ := id) C.m x i j) =
      ∑ k : Fin (∑ t, sizes T t), ∑ mid : Fin k.val → Vertex (sizes T),
        C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last n) j) mid)
          (fun e ↦ pathMatrix T x (path (vertex 0 i) (vertex (Fin.last n) j) mid e.castSucc)
            (path (vertex 0 i) (vertex (Fin.last n) j) mid e.succ)) := by
  refine (multipleOperation_included T (φ := id) C.m x i j).trans ?_
  rw [pathSum_eq_raw _ _ (fun a b h ↦ pathMatrix_triangular T x a b h)]
  rfl

/-- A raw sum in which only the lists of length zero and one contribute. -/
private theorem raw_sum_eq_two {l : ℕ} {M : Type*} [AddCommMonoid M] (hl : 2 ≤ l)
    (f : ∀ k : Fin l, (Fin k.val → Fin l) → M)
    (hf : ∀ k : Fin l, 2 ≤ k.val → ∀ mid, f k mid = 0) :
    (∑ k : Fin l, ∑ mid, f k mid) =
      f ⟨0, by omega⟩ (fun e ↦ e.elim0) + ∑ c : Fin l, f ⟨1, hl⟩ (fun _ ↦ c) := by
  rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin l) ⟨1, hl⟩ (by simp [Fin.ext_iff])]
  · congr 1
    · exact Fintype.sum_unique _
    · exact ((Equiv.funUnique (Fin 1) (Fin l)).symm.sum_comp _).symm
  · intro k ⟨h0, h1⟩
    have hk : 2 ≤ k.val := by
      rcases k with ⟨_ | _ | k, hk⟩
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · simp
    exact Finset.sum_eq_zero fun mid _ ↦ hf k hk mid

private theorem path_nil {l : ℕ} (a b : Fin l) (mid : Fin 0 → Fin l) : path a b mid = ![a, b] := by
  funext t
  fin_cases t <;> rfl

private theorem path_single {l : ℕ} (a b c : Fin l) :
    path a b (fun _ : Fin 1 ↦ c) = ![a, c, b] := by
  funext t
  fin_cases t <;> rfl

/-- The arity-one value at a two-vertex list, with the labels identified. -/
private theorem extend_vertices_two {l : ℕ} (lab : Fin l → O) (y : Fin l → Fin l → Q.ambient)
    (a b : Fin l) {X Y : O} (hX : lab a = X) (hY : lab b = Y) (f : Q.hom X Y)
    (hf : y a b = Q.ι X Y f) :
    C.m.extend (lab ∘ ![a, b]) (fun e ↦ y (![a, b] e.castSucc) (![a, b] e.succ)) =
      Q.ι X Y (C.m.differential X Y f) := by
  subst hX hY
  have h₁ : lab ∘ ![a, b] = ![lab a, lab b] := by
    funext t
    fin_cases t <;> rfl
  have h₂ : (fun e : Fin 1 ↦ y (![a, b] e.castSucc) (![a, b] e.succ)) = ![Q.ι _ _ f] := by
    funext e
    fin_cases e
    exact hf
  rw [h₁, h₂, ParityLinearQuiver.Operations.extend_one]

/-- The arity-two value at a three-vertex list, with the labels identified. -/
private theorem extend_vertices_three {l : ℕ} (lab : Fin l → O)
    (y : Fin l → Fin l → Q.ambient) (a c b : Fin l) {X Y Z : O} (hX : lab a = X)
    (hY : lab c = Y) (hZ : lab b = Z) (f : Q.hom X Y) (g : Q.hom Y Z)
    (hf : y a c = Q.ι X Y f) (hg : y c b = Q.ι Y Z g) :
    C.m.extend (lab ∘ ![a, c, b]) (fun e ↦ y (![a, c, b] e.castSucc) (![a, c, b] e.succ)) =
      Q.ι X Z (C.m.comp X Y Z f g) := by
  subst hX hY hZ
  have h₁ : lab ∘ ![a, c, b] = ![lab a, lab c, lab b] := by
    funext t
    fin_cases t <;> rfl
  have h₂ : (fun e : Fin 2 ↦ y (![a, c, b] e.castSucc) (![a, c, b] e.succ)) =
      ![Q.ι _ _ f, Q.ι _ _ g] := by
    funext e
    fin_cases e
    · exact hf
    · exact hg
  rw [h₁, h₂, ParityLinearQuiver.Operations.extend_two]

end Kill

section Advance

variable {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
  {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

/-- The total advance required before a block. -/
private def prefixWeight (r : Fin n → ℕ) (t : Fin (n + 1)) : ℕ :=
  ∑ u : Fin n, if (u : ℕ) < t then r u else 0

private theorem prefixWeight_zero (r : Fin n → ℕ) : prefixWeight r 0 = 0 := by
  simp [prefixWeight]

private theorem prefixWeight_last (r : Fin n → ℕ) :
    prefixWeight r (Fin.last n) = ∑ u, r u := by
  simp [prefixWeight]

private theorem prefixWeight_succ (r : Fin n → ℕ) (e : Fin n) :
    prefixWeight r e.succ = prefixWeight r e.castSucc + r e := by
  unfold prefixWeight
  rw [show r e = ∑ u : Fin n, if u = e then r u else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases h : u = e
  · subst h
    simp
  · have hv : (u : ℕ) ≠ e := fun h' ↦ h (Fin.ext h')
    simp only [Fin.val_succ, Fin.val_castSucc, h, ite_false, add_zero]
    split_ifs <;> omega

/-- The position of a vertex, corrected by the advance required before its block. -/
private def potential (r : Fin n → ℕ) (a : Vertex (sizes T)) : ℤ :=
  ((position a : ℕ) : ℤ) - prefixWeight r (block a)

private theorem position_vertex (t : Fin (n + 1)) (i : Fin (T t).length) :
    (position (len := sizes T) (vertex (len := sizes T) t i) : ℕ) = i := by
  let e := finSigmaFinEquiv (n := sizes T)
  let z : (k : Fin (n + 1)) × Fin (sizes T k) := ⟨t, i⟩
  exact congrArg (fun v : (k : Fin (n + 1)) × Fin (sizes T k) ↦ v.2.val) (e.symm_apply_apply z)

private theorem potential_vertex (r : Fin n → ℕ) (t : Fin (n + 1)) (i : Fin (T t).length) :
    potential T r (vertex (len := sizes T) t i) = (i : ℤ) - prefixWeight r t := by
  unfold potential
  rw [position_vertex, block_vertex]

/-- Along an edge with a nonzero entry, the potential does not decrease, and the potential plus
the block index increases. -/
private theorem edge_potential (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (r : Fin n → ℕ) (hx : ∀ (e : Fin n) (p : Fin (T e.castSucc).length) (q : Fin (T e.succ).length),
      (q : ℕ) < p + r e → x e p q = 0)
    (a b : Vertex (sizes T)) (h : pathMatrix T x a b ≠ 0) :
    potential T r a ≤ potential T r b ∧
      potential T r a + (block a : ℕ) + 1 ≤ potential T r b + (block b : ℕ) := by
  by_cases hs : block a = block b
  · rw [pathMatrix_same T x a b hs] at h
    unfold twistEntry at h
    dsimp only at h
    have hlt : (position a : ℕ) < positionIn T b hs.symm := by
      by_contra hle
      push Not at hle
      apply h
      rw [(T (block a)).triangular _ _ (Fin.le_iff_val_le_val.mpr hle), map_zero]
    rw [positionIn_val] at hlt
    have hw : prefixWeight r (block a) = prefixWeight r (block b) := by rw [hs]
    have hbv : (block a : ℕ) = block b := by rw [hs]
    unfold potential
    omega
  · by_cases hn : (block b : ℕ) = (block a : ℕ) + 1
    · let e := nextIndex T a b hn
      have ha : block a = e.castSucc := Fin.ext rfl
      have hb : block b = e.succ := Fin.ext hn
      rw [pathMatrix_next T x a b e ha hb] at h
      simp only [inputEntry, LinearMap.comp_apply, LinearMap.proj_apply] at h
      have hq : (position a : ℕ) + r e ≤ position b := by
        by_contra hlt
        push Not at hlt
        apply h
        rw [hx e _ _ (by rw [positionIn_val, positionIn_val]; omega), map_zero]
      have hw : prefixWeight r (block b) = prefixWeight r (block a) + r e := by
        rw [hb, prefixWeight_succ, ha]
      unfold potential
      rw [hw]
      push_cast
      omega
    · exfalso
      apply h
      rw [pathMatrix, dite_eq_right hs, dite_eq_right hn]

/-- A path term vanishes unless the positions of its endpoints are far enough apart. -/
private theorem raw_term_eq_zero (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (r : Fin n → ℕ) (hx : ∀ (e : Fin n) (p : Fin (T e.castSucc).length) (q : Fin (T e.succ).length),
      (q : ℕ) < p + r e → x e p q = 0)
    {k : ℕ} (v : Fin (k + 1) → Vertex (sizes T)) (i : Fin (T 0).length)
    (j : Fin (T (Fin.last n)).length) (h0 : v 0 = vertex 0 i)
    (h1 : v (Fin.last k) = vertex (Fin.last n) j)
    (hij : (j : ℕ) < i + ∑ e, r e ∨ (j : ℕ) + n < i + ∑ e, r e + k) :
    g.extend (pathLabel T ∘ v) (fun e ↦ pathMatrix T x (v e.castSucc) (v e.succ)) = 0 := by
  by_contra hne
  have hedge (e : Fin k) : pathMatrix T x (v e.castSucc) (v e.succ) ≠ 0 :=
    fun he ↦ hne ((g.extend _).map_coord_zero e he)
  have key (t : Fin (k + 1)) : potential T r (v 0) ≤ potential T r (v t) ∧
      potential T r (v 0) + (block (v 0) : ℕ) + (t : ℕ) ≤
        potential T r (v t) + (block (v t) : ℕ) := by
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      have := edge_potential T x r hx _ _ (hedge t)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast
      omega
  have hk := key (Fin.last k)
  rw [h0, h1, potential_vertex, potential_vertex, prefixWeight_zero, prefixWeight_last,
    block_vertex, block_vertex, Fin.val_zero, Fin.val_last, Fin.val_last] at hk
  generalize (∑ e, r e) = S at hk hij
  push_cast at hk
  omega

/-- Entries of a marked path operation vanish below the total advance of its inputs. -/
theorem multipleOperation_eq_zero_of_advance
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) (r : Fin n → ℕ)
    (hx : ∀ (e : Fin n) (p : Fin (T e.castSucc).length) (q : Fin (T e.succ).length),
      (q : ℕ) < p + r e → x e p q = 0) (i : Fin (T 0).length)
    (j : Fin (T (Fin.last n)).length) (hij : (j : ℕ) < i + ∑ e, r e) :
    multipleOperation T g x i j = 0 := by
  apply Q'.inclusion_injective (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))
  rw [map_zero]
  refine (multipleOperation_included T g x i j).trans ?_
  rw [pathSum_eq_raw _ _ (fun a b h ↦ pathMatrix_triangular T x a b h)]
  exact sum_eq_zero fun k _ ↦ sum_eq_zero fun mid _ ↦ raw_term_eq_zero g T x r hx _ i j
    (path_start _ _ _) (path_end _ _ _) (Or.inl hij)

omit [CharP K 2] in
/-- The arity-one value at a two-vertex list, with the labels identified. -/
private theorem components_vertices_two {l : ℕ} (lab : Fin l → O)
    (y : Fin l → Fin l → Q.ambient) (a b : Fin l) {X Y : O} (hX : lab a = X) (hY : lab b = Y)
    (f : Q.hom X Y) (hf : y a b = Q.ι X Y f) :
    g.extend (lab ∘ ![a, b]) (fun e ↦ y (![a, b] e.castSucc) (![a, b] e.succ)) =
      Q'.ι (φ X) (φ Y) (g.first X Y f) := by
  subst hX hY
  have h₁ : lab ∘ ![a, b] = ![lab a, lab b] := by
    funext t
    fin_cases t <;> rfl
  have h₂ : (fun e : Fin 1 ↦ y (![a, b] e.castSucc) (![a, b] e.succ)) = ![Q.ι _ _ f] := by
    funext e
    fin_cases e
    exact hf
  rw [h₁, h₂, components_extend_first]

/-- On a two-block list whose input vanishes below the diagonal, the diagonal entries of a
marked path operation are the unary component applied to the diagonal entries. -/
theorem multipleOperation_diag (A B : C.OneSidedTwistedComplex)
    (x : ∀ e : Fin 1, HomCochains (![A, B] e.castSucc) (![A, B] e.succ))
    (hx : ∀ (p : Fin A.length) (q : Fin B.length), (q : ℕ) < p → x 0 p q = 0)
    (i : Fin A.length) (j : Fin B.length)
    (hij : (j : ℕ) = i) :
    multipleOperation (![A, B] : Fin 2 → C.OneSidedTwistedComplex) g x i j =
      g.first (A.label i) (B.label j) (x 0 i j) := by
  let T : Fin 2 → C.OneSidedTwistedComplex := ![A, B]
  apply Q'.inclusion_injective (φ (A.label i)) (φ (B.label j))
  refine (multipleOperation_included T g x i j).trans ?_
  rw [pathSum_eq_raw _ _ (fun a b h ↦ pathMatrix_triangular T x a b h)]
  have hl : 0 < ∑ t, sizes T t := by
    rw [Fin.sum_univ_two]
    change 0 < A.length + B.length
    have h := i.isLt
    omega
  rw [Fintype.sum_eq_single (⟨0, hl⟩ : Fin (∑ t, sizes T t))]
  · rw [Fintype.sum_unique]
    change g.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 1) j)
      (fun e : Fin 0 ↦ e.elim0)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun e : Fin 0 ↦ e.elim0) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun e : Fin 0 ↦ e.elim0) e.succ)) = _
    rw [path_nil]
    exact components_vertices_two g _ _ _ _ (label_vertex T 0 i)
      (label_vertex T (Fin.last 1) j) (x 0 i j) (pathMatrix_mark T x 0 i j)
  · intro k hk
    have hk' : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
    refine sum_eq_zero fun mid _ ↦ raw_term_eq_zero g T x (fun _ ↦ 0)
      (fun e p q h ↦ by fin_cases e; exact hx p q (by simpa using h)) _ i j
      (path_start _ _ _) (path_end _ _ _) (Or.inr ?_)
    simp only [sum_const_zero, add_zero]
    change (j : ℕ) + 1 < i + (k.val + 1)
    omega

end Advance

section TwistedUnit

variable (U : C.StrictUnits)

private theorem twisted_differential_eq (A B : C.OneSidedTwistedComplex) (x : HomCochains A B) :
    (twistedCategory C).m.differential A B x =
      multipleOperation (![A, B] : Fin 2 → C.OneSidedTwistedComplex) (φ := id) C.m
        (Fin.snoc (fun e ↦ e.elim0) x) := by
  change (twistedOperations C 1 ![A, B]).curryRight (fun e ↦ e.elim0) x = _
  rw [MultilinearMap.curryRight_apply, twistedOperations_pos C one_ne_zero]
  rfl

private theorem twisted_comp_eq (A B E : C.OneSidedTwistedComplex) (x : HomCochains A B)
    (y : HomCochains B E) :
    (twistedCategory C).m.comp A B E x y =
      multipleOperation (![A, B, E] : Fin 3 → C.OneSidedTwistedComplex) (φ := id) C.m
        (Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y)) := by
  change (((twistedOperations C 2 ![A, B, E]).curryLeft x).curryRight (fun e ↦ e.elim0)) y = _
  rw [MultilinearMap.curryRight_apply, MultilinearMap.curryLeft_apply,
    twistedOperations_pos C two_ne_zero]
  rfl

private theorem sum_vertex {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex) {M : Type*}
    [AddCommMonoid M] (f : Vertex (sizes T) → M) :
    ∑ c, f c = ∑ t, ∑ q : Fin (sizes T t), f (vertex t q) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  rfl

private theorem unitMatrix_crossing (A : C.OneSidedTwistedComplex) (p q : Fin A.length) :
    Q.ι (A.label p) (A.label q) (unitMatrix U A p q) = 0 ∨
      (A.label p = A.label q ∧ Q.ι (A.label p) (A.label q) (unitMatrix U A p q) =
        Q.ι (A.label p) (A.label p) (U.unit (A.label p))) := by
  by_cases h : p = q
  · subst h
    exact Or.inr ⟨rfl, by rw [unitMatrix_self]⟩
  · exact Or.inl (by rw [unitMatrix_of_ne U A h, map_zero])

/-- The unit matrix is closed for the twisted differential. -/
theorem twisted_differential_unitMatrix (A : C.OneSidedTwistedComplex) :
    (twistedCategory C).m.differential A A (unitMatrix U A) = 0 := by
  rw [twisted_differential_eq]
  funext i j
  apply Q.inclusion_injective (A.label i) (A.label j)
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  let T : Fin 2 → C.OneSidedTwistedComplex := ![A, A]
  let x : ∀ e : Fin 1, HomCochains (T e.castSucc) (T e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A)
  have hl : 2 ≤ ∑ t, sizes T t := by
    rw [Fin.sum_univ_two]
    change 2 ≤ A.length + A.length
    have h := i.isLt
    change _ < A.length at h
    omega
  refine (ι_multipleOperation_raw T x i j).trans ?_
  rw [raw_sum_eq_two hl]
  swap
  · intro k hk mid
    exact extend_eq_zero_of_crossing U (pathLabel T) (pathMatrix T x) (fun a ↦ (block a : ℕ)) 0
      (fun a b ha hb ↦ pathMatrix_unit_crossing U T x 0
        (fun p q ↦ unitMatrix_crossing U A p q) a b ha hb) (by omega) _
      (by simp only [path_start, block_vertex, Fin.val_zero, le_refl])
      (by simp only [path_end, block_vertex, Fin.val_last, zero_lt_one])
  have e₀ : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 1) j)
      (fun e : Fin 0 ↦ e.elim0)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun e : Fin 0 ↦ e.elim0) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun e : Fin 0 ↦ e.elim0) e.succ)) = 0 := by
    rw [path_nil, extend_vertices_two (X := A.label i) (Y := A.label j) (pathLabel T)
      (pathMatrix T x) _ _ (label_vertex T 0 i) (label_vertex T (Fin.last 1) j) (unitMatrix U A i j)
      (pathMatrix_mark T x 0 i j)]
    by_cases h : i = j
    · subst h
      rw [unitMatrix_self, U.differential_unit, map_zero]
    · rw [unitMatrix_of_ne U A h, map_zero, map_zero]
  have e₁ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 1) j)
      (fun _ : Fin 1 ↦ vertex 0 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun _ : Fin 1 ↦ vertex 0 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun _ : Fin 1 ↦ vertex 0 q) e.succ)) =
      if q = j then Q.ι (A.label i) (A.label j) (A.δ i j) else 0 := by
    rw [path_single, extend_vertices_three (X := A.label i) (Y := A.label q) (Z := A.label j)
      (pathLabel T) (pathMatrix T x) _ _ _ (label_vertex T 0 i) (label_vertex T 0 q)
      (label_vertex T (Fin.last 1) j) (A.δ i q) (unitMatrix U A q j) (pathMatrix_diag T x 0 i q) (pathMatrix_mark T x 0 q j)]
    by_cases h : q = j
    · subst h
      rw [unitMatrix_self, U.comp_unit, ite_eq_left rfl]
    · rw [unitMatrix_of_ne U A h, map_zero, map_zero, ite_eq_right h]
  have e₂ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 1) j)
      (fun _ : Fin 1 ↦ vertex 1 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun _ : Fin 1 ↦ vertex 1 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 1) j) (fun _ : Fin 1 ↦ vertex 1 q) e.succ)) =
      if q = i then Q.ι (A.label i) (A.label j) (A.δ i j) else 0 := by
    rw [path_single, extend_vertices_three (X := A.label i) (Y := A.label q) (Z := A.label j)
      (pathLabel T) (pathMatrix T x) _ _ _ (label_vertex T 0 i) (label_vertex T 1 q)
      (label_vertex T (Fin.last 1) j) (unitMatrix U A i q) (A.δ q j) (pathMatrix_mark T x 0 i q) (pathMatrix_diag T x 1 q j)]
    by_cases h : q = i
    · subst h
      rw [unitMatrix_self, U.unit_comp, ite_eq_left rfl]
    · rw [unitMatrix_of_ne U A (Ne.symm h), map_zero, LinearMap.zero_apply, map_zero,
        ite_eq_right h]
  rw [sum_vertex T]
  calc _ = (0 : Q.ambient) +
        ((∑ q : Fin A.length, if q = j then Q.ι (A.label i) (A.label j) (A.δ i j) else 0) +
          ∑ q : Fin A.length, if q = i then Q.ι (A.label i) (A.label j) (A.δ i j) else 0) := by
        refine congrArg₂ (· + ·) e₀ ?_
        exact (Fin.sum_univ_two _).trans (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun q _ ↦ e₁ q) (Finset.sum_congr rfl fun q _ ↦ e₂ q))
    _ = 0 := by
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_univ _),
          ite_eq_left (mem_univ _), zero_add, add_self_ambient]

private theorem extend_path_zero {l r : ℕ} (lab : Fin l → O) (y : Fin l → Fin l → Q.ambient)
    (v : Fin (r + 1) → Fin l) (e : Fin r) (h : y (v e.castSucc) (v e.succ) = 0) :
    C.m.extend (lab ∘ v) (fun e ↦ y (v e.castSucc) (v e.succ)) = 0 :=
  (C.m.extend (lab ∘ v)).map_coord_zero e h

/-- The unit matrix is a left identity for the twisted binary operation. -/
theorem twisted_unitMatrix_comp (A B : C.OneSidedTwistedComplex) (f : HomCochains A B) :
    (twistedCategory C).m.comp A A B (unitMatrix U A) f = f := by
  rw [twisted_comp_eq]
  funext i j
  apply Q.inclusion_injective (A.label i) (B.label j)
  let T : Fin 3 → C.OneSidedTwistedComplex := ![A, A, B]
  let x : ∀ e : Fin 2, HomCochains (T e.castSucc) (T e.succ) :=
    Fin.cons (unitMatrix U A) (Fin.snoc (fun e ↦ e.elim0) f)
  have hl : 2 ≤ ∑ t, sizes T t := by
    rw [Fin.sum_univ_three]
    change 2 ≤ A.length + A.length + B.length
    have h := i.isLt
    change _ < A.length at h
    omega
  refine (ι_multipleOperation_raw T x i j).trans ?_
  rw [raw_sum_eq_two hl]
  swap
  · intro k hk mid
    exact extend_eq_zero_of_crossing U (pathLabel T) (pathMatrix T x) (fun a ↦ (block a : ℕ)) 0
      (fun a b ha hb ↦ pathMatrix_unit_crossing U T x 0
        (fun p q ↦ unitMatrix_crossing U A p q) a b ha hb) (by omega) _
      (by simp only [path_start, block_vertex, Fin.val_zero, le_refl])
      (by simp only [path_end, block_vertex, Fin.val_last]; omega)
  have e₀ : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun e : Fin 0 ↦ e.elim0)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun e : Fin 0 ↦ e.elim0) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun e : Fin 0 ↦ e.elim0) e.succ)) = 0 := by
    rw [path_nil]
    refine extend_path_zero _ _ _ 0 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 i) (vertex (Fin.last 2) j)
      (by simp only [block_vertex, Fin.val_zero, Fin.val_last]; omega)
  have e₁ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 0 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 0 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 0 q) e.succ)) = 0 := by
    rw [path_single]
    refine extend_path_zero _ _ _ 1 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 q) (vertex (Fin.last 2) j)
      (by simp only [block_vertex, Fin.val_zero, Fin.val_last]; omega)
  have e₂ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 1 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 1 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 1 q) e.succ)) =
      if q = i then Q.ι (A.label i) (B.label j) (f i j) else 0 := by
    rw [path_single, extend_vertices_three (X := A.label i) (Y := A.label q) (Z := B.label j)
      (pathLabel T) (pathMatrix T x) _ _ _ (label_vertex T 0 i) (label_vertex T 1 q)
      (label_vertex T (Fin.last 2) j) (unitMatrix U A i q) (f q j) (pathMatrix_mark T x 0 i q)
      (pathMatrix_mark T x 1 q j)]
    by_cases h : q = i
    · subst h
      rw [unitMatrix_self, U.unit_comp, ite_eq_left rfl]
    · rw [unitMatrix_of_ne U A (Ne.symm h), map_zero, LinearMap.zero_apply, map_zero,
        ite_eq_right h]
  have e₃ (q : Fin B.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 2 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 2 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 2 q) e.succ)) = 0 := by
    rw [path_single]
    refine extend_path_zero _ _ _ 0 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 i) (vertex 2 q)
      (by simp only [block_vertex, Fin.val_zero]; decide)
  rw [sum_vertex T]
  calc _ = (0 : Q.ambient) + ((∑ q : Fin A.length, (0 : Q.ambient)) +
        (∑ q : Fin A.length, if q = i then Q.ι (A.label i) (B.label j) (f i j) else 0) +
          ∑ q : Fin B.length, (0 : Q.ambient)) := by
        refine congrArg₂ (· + ·) e₀ ?_
        exact (Fin.sum_univ_three _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun q _ ↦ e₁ q) (Finset.sum_congr rfl fun q _ ↦ e₂ q))
          (Finset.sum_congr rfl fun q _ ↦ e₃ q))
    _ = _ := by
        rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _), sum_const_zero, sum_const_zero, zero_add,
          zero_add, add_zero]

/-- The unit matrix is a right identity for the twisted binary operation. -/
theorem twisted_comp_unitMatrix (A B : C.OneSidedTwistedComplex) (f : HomCochains B A) :
    (twistedCategory C).m.comp B A A f (unitMatrix U A) = f := by
  rw [twisted_comp_eq]
  funext i j
  apply Q.inclusion_injective (B.label i) (A.label j)
  let T : Fin 3 → C.OneSidedTwistedComplex := ![B, A, A]
  let x : ∀ e : Fin 2, HomCochains (T e.castSucc) (T e.succ) :=
    Fin.cons f (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A))
  have hl : 2 ≤ ∑ t, sizes T t := by
    rw [Fin.sum_univ_three]
    change 2 ≤ B.length + A.length + A.length
    have h := j.isLt
    change _ < A.length at h
    omega
  refine (ι_multipleOperation_raw T x i j).trans ?_
  rw [raw_sum_eq_two hl]
  swap
  · intro k hk mid
    exact extend_eq_zero_of_crossing U (pathLabel T) (pathMatrix T x) (fun a ↦ (block a : ℕ)) 1
      (fun a b ha hb ↦ pathMatrix_unit_crossing U T x 1
        (fun p q ↦ unitMatrix_crossing U A p q) a b ha hb) (by omega) _
      (by simp only [path_start, block_vertex, Fin.val_zero]; omega)
      (by simp only [path_end, block_vertex, Fin.val_last]; omega)
  have e₀ : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun e : Fin 0 ↦ e.elim0)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun e : Fin 0 ↦ e.elim0) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun e : Fin 0 ↦ e.elim0) e.succ)) = 0 := by
    rw [path_nil]
    refine extend_path_zero _ _ _ 0 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 i) (vertex (Fin.last 2) j)
      (by simp only [block_vertex, Fin.val_zero, Fin.val_last]; omega)
  have e₁ (q : Fin B.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 0 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 0 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 0 q) e.succ)) = 0 := by
    rw [path_single]
    refine extend_path_zero _ _ _ 1 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 q) (vertex (Fin.last 2) j)
      (by simp only [block_vertex, Fin.val_zero, Fin.val_last]; omega)
  have e₂ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 1 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 1 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 1 q) e.succ)) =
      if q = j then Q.ι (B.label i) (A.label j) (f i j) else 0 := by
    rw [path_single, extend_vertices_three (X := B.label i) (Y := A.label q) (Z := A.label j)
      (pathLabel T) (pathMatrix T x) _ _ _ (label_vertex T 0 i) (label_vertex T 1 q)
      (label_vertex T (Fin.last 2) j) (f i q) (unitMatrix U A q j) (pathMatrix_mark T x 0 i q)
      (pathMatrix_mark T x 1 q j)]
    by_cases h : q = j
    · subst h
      rw [unitMatrix_self, U.comp_unit, ite_eq_left rfl]
    · rw [unitMatrix_of_ne U A h, map_zero, map_zero, ite_eq_right h]
  have e₃ (q : Fin A.length) : C.m.extend (pathLabel T ∘ path (vertex 0 i) (vertex (Fin.last 2) j)
      (fun _ : Fin 1 ↦ vertex 2 q)) (fun e ↦ pathMatrix T x
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 2 q) e.castSucc)
        (path (vertex 0 i) (vertex (Fin.last 2) j) (fun _ : Fin 1 ↦ vertex 2 q) e.succ)) = 0 := by
    rw [path_single]
    refine extend_path_zero _ _ _ 0 ?_
    exact pathMatrix_zero_of_skip T x (vertex 0 i) (vertex 2 q)
      (by simp only [block_vertex, Fin.val_zero]; decide)
  rw [sum_vertex T]
  calc _ = (0 : Q.ambient) + ((∑ q : Fin B.length, (0 : Q.ambient)) +
        (∑ q : Fin A.length, if q = j then Q.ι (B.label i) (A.label j) (f i j) else 0) +
          ∑ q : Fin A.length, (0 : Q.ambient)) := by
        refine congrArg₂ (· + ·) e₀ ?_
        exact (Fin.sum_univ_three _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun q _ ↦ e₁ q) (Finset.sum_congr rfl fun q _ ↦ e₂ q))
          (Finset.sum_congr rfl fun q _ ↦ e₃ q))
    _ = _ := by
        rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _), sum_const_zero, sum_const_zero, zero_add,
          zero_add, add_zero]

variable (C) in
/-- The units of the category of one-sided twisted complexes given by the unit matrices. -/
@[expose]
def twistedUnits : (twistedCategory C).CohomologicalUnits where
  cycle A := ⟨unitMatrix U A, LinearMap.mem_ker.mpr (twisted_differential_unitMatrix U A)⟩
  even A := unitMatrix_mem_homPiece U A
  left A B f := by
    rw [twisted_unitMatrix_comp, sub_self]
    exact Submodule.zero_mem _
  right A B f := by
    rw [twisted_comp_unitMatrix, sub_self]
    exact Submodule.zero_mem _

@[simp]
theorem twistedUnits_cycle (A : C.OneSidedTwistedComplex) :
    ((twistedUnits C U).cycle A).val = unitMatrix U A :=
  rfl

end TwistedUnit

section FunctorUnits

variable (U : C.StrictUnits) (V : D.StrictUnits) (F : C.ParityFunctor D)

/-- The matrix underlying a cycle of the twisted category. -/
private abbrev cycleMatrix {A B : D.OneSidedTwistedComplex} (W : (twistedCategory D).Cycles A B) :
    HomCochains A B :=
  W.val

/-- The diagonal matrix with the given diagonal entries. -/
private def diagMatrix (B : D.OneSidedTwistedComplex) (w : ∀ p, Q'.hom (B.label p) (B.label p)) :
    HomCochains B B :=
  fun p q ↦ if h : p = q then by subst h; exact w p else 0

private theorem diagMatrix_self (B : D.OneSidedTwistedComplex)
    (w : ∀ p, Q'.hom (B.label p) (B.label p)) (p : Fin B.length) : diagMatrix B w p p = w p := by
  simp [diagMatrix]

private theorem diagMatrix_of_ne (B : D.OneSidedTwistedComplex)
    (w : ∀ p, Q'.hom (B.label p) (B.label p)) {p q : Fin B.length} (h : p ≠ q) :
    diagMatrix B w p q = 0 := by
  simp [diagMatrix, h]

/-- The image of a unit matrix under the extended functor, as a marked path operation. -/
private theorem twistedFunctor_first_unitMatrix (A : C.OneSidedTwistedComplex) :
    (twistedFunctor C D F).component.first A A (unitMatrix U A) =
      multipleOperation (![A, A] : Fin 2 → C.OneSidedTwistedComplex) F.component
        (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A)) := by
  rw [twistedFunctor_first]
  exact (multipleOperation_one F.component A A (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A))).symm

/-- If `F` preserves the unit classes, so does its extension to one-sided twisted complexes.
The image of the unit matrix differs from the unit matrix of the image by a boundary and an
idempotent class represented by a strictly upper triangular cycle, which is nilpotent. -/
theorem twistedFunctor_isCohomologicallyUnital
    (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits V.toCohomologicalUnits) :
    (twistedFunctor C D F).IsCohomologicallyUnital (twistedUnits C U) (twistedUnits D V) := by
  intro A
  let TC := twistedCategory C
  let TD := twistedCategory D
  let G := twistedFunctor C D F
  let A' : D.OneSidedTwistedComplex := map F A
  let e : TC.Cycles A A := (twistedUnits C U).cycle A
  let E : TD.Cycles A' A' := (twistedUnits D V).cycle A'
  let M : TD.Cycles A' A' := G.mapCycle e
  rw [ParityFunctor.cohomologyMap_class]
  change TD.cohomologyClass A' A' M = TD.cohomologyClass A' A' E
  -- The unit class of `A` is idempotent, hence so is its image.
  have hee : TC.cohomologyComp A A A (TC.cohomologyClass A A e) (TC.cohomologyClass A A e) =
      TC.cohomologyClass A A e := by
    rw [cohomologyComp_class]
    congr 1
    apply Subtype.ext
    rw [coe_cyclesComp]
    exact twisted_unitMatrix_comp U A A (unitMatrix U A)
  have hMM : TD.cohomologyComp A' A' A' (TD.cohomologyClass A' A' M)
      (TD.cohomologyClass A' A' M) = TD.cohomologyClass A' A' M := by
    have h := G.cohomologyMap_comp (TC.cohomologyClass A A e) (TC.cohomologyClass A A e)
    rw [hee, ParityFunctor.cohomologyMap_class] at h
    exact h.symm
  -- The unit class of `A'` is a two-sided identity.
  have hEl (a : TD.HomCohomology A' A') :
      TD.cohomologyComp A' A' A' (TD.cohomologyClass A' A' E) a = a := by
    obtain ⟨a, rfl⟩ := TD.cohomologyClass_surjective A' A' a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact (twistedUnits D V).left A' A' a
  have hEr (a : TD.HomCohomology A' A') :
      TD.cohomologyComp A' A' A' a (TD.cohomologyClass A' A' E) = a := by
    obtain ⟨a, rfl⟩ := TD.cohomologyClass_surjective A' A' a
    rw [cohomologyComp_class, cohomologyClass_eq_iff, coe_cyclesComp]
    exact (twistedUnits D V).right A' A' a
  -- The difference of the two classes is idempotent.
  let z := TD.cohomologyClass A' A' E - TD.cohomologyClass A' A' M
  have hzz : TD.cohomologyComp A' A' A' z z = z := by
    simp only [z, map_sub, LinearMap.sub_apply, hEl, hEr, hMM]
    abel
  -- Diagonal homotopies between the images of the units and the units of the images.
  have hunit (X : O) : F.component.first X X (U.unit X) - V.unit (F.obj X) ∈
      LinearMap.range (D.m.differential (F.obj X) (F.obj X)) := by
    have h := hF X
    rw [ParityFunctor.cohomologyMap_class, cohomologyClass_eq_iff] at h
    exact h
  choose h hh using hunit
  let H : HomCochains A' A' := diagMatrix A' fun p ↦ h (A.label p)
  let dH : TD.Cycles A' A' := ⟨TD.m.differential A' A' H, LinearMap.mem_ker.mpr (by
    rw [← LinearMap.comp_apply, TD.differential_sq, LinearMap.zero_apply])⟩
  have hdH : TD.cohomologyClass A' A' dH = 0 := by
    rw [← map_zero (TD.cohomologyClass A' A'), cohomologyClass_eq_iff]
    exact ⟨H, by simp [dH]⟩
  let Z : TD.Cycles A' A' := E - M + dH
  have hZ : TD.cohomologyClass A' A' Z = z := by
    simp only [Z, z, map_add, map_sub, hdH, add_zero]
  -- The representative `Z` is strictly upper triangular.
  have hMval : cycleMatrix M = multipleOperation (![A, A] : Fin 2 → _) F.component
      (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A)) :=
    twistedFunctor_first_unitMatrix U F A
  have hdHval : cycleMatrix dH = multipleOperation (![A', A'] : Fin 2 → _) (φ := id)
      D.m (Fin.snoc (fun e ↦ e.elim0) H) :=
    twisted_differential_eq A' A' H
  have hUlow (p q : Fin A.length) (hpq : (q : ℕ) < p) : unitMatrix U A p q = 0 :=
    unitMatrix_of_ne U A fun h ↦ by rw [h] at hpq; omega
  have hHlow (p q : Fin A'.length) (hpq : (q : ℕ) < p) : H p q = 0 :=
    diagMatrix_of_ne A' _ fun h ↦ by rw [h] at hpq; omega
  have hZlow (p q : Fin A'.length) (hpq : (q : ℕ) < p + 1) : cycleMatrix Z p q = 0 := by
    change cycleMatrix E p q - cycleMatrix M p q +
      cycleMatrix dH p q = 0
    rw [hMval, hdHval]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | heq
    · have h₁ := multipleOperation_eq_zero_of_advance F.component (![A, A] : Fin 2 → _)
        (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A)) (fun _ ↦ 0)
        (fun e p q h ↦ by fin_cases e; exact hUlow p q (by simpa using h)) p q
        (by simpa using hlt)
      have h₂ := multipleOperation_eq_zero_of_advance (φ := id) D.m (![A', A'] : Fin 2 → _)
        (Fin.snoc (fun e ↦ e.elim0) H) (fun _ ↦ 0)
        (fun e p q h ↦ by fin_cases e; exact hHlow p q (by simpa using h)) p q
        (by simpa using hlt)
      have h₃ : cycleMatrix E p q = 0 :=
        unitMatrix_of_ne V A' fun h ↦ by rw [h] at hlt; omega
      rw [h₁, h₂, h₃, sub_zero, add_zero]
    · have hpq' : q = p := Fin.ext heq
      subst hpq'
      have h₁ := multipleOperation_diag F.component A A
        (Fin.snoc (fun e ↦ e.elim0) (unitMatrix U A)) (fun p q h ↦ hUlow p q h) q q rfl
      have h₂ := multipleOperation_diag (φ := id) D.m A' A'
        (Fin.snoc (fun e ↦ e.elim0) H) (fun p q h ↦ hHlow p q h) q q rfl
      rw [h₁, h₂, show cycleMatrix E q q = V.unit (F.obj (A.label q)) from unitMatrix_self V A' q]
      change V.unit (F.obj (A.label q)) - F.component.first _ _ (unitMatrix U A q q) +
        D.m.differential (F.obj (A.label q)) (F.obj (A.label q)) (H q q) = 0
      rw [unitMatrix_self, show H q q = h (A.label q) from diagMatrix_self A' _ q, hh]
      abel
  -- Every power of the class has representatives of arbitrarily large advance.
  have hpow (m : ℕ) : ∃ W : TD.Cycles A' A', TD.cohomologyClass A' A' W = z ∧
      ∀ p q : Fin A'.length, (q : ℕ) < p + (m + 1) → cycleMatrix W p q = 0 := by
    induction m with
    | zero => exact ⟨Z, hZ, hZlow⟩
    | succ m ih =>
      obtain ⟨W, hW, hWlow⟩ := ih
      refine ⟨TD.cyclesComp A' A' A' W Z, ?_, fun p q hpq ↦ ?_⟩
      · rw [← cohomologyComp_class, hW, hZ, hzz]
      · rw [show cycleMatrix (TD.cyclesComp A' A' A' W Z) =
            TD.m.comp A' A' A' (cycleMatrix W) (cycleMatrix Z) from TD.coe_cyclesComp W Z,
          twisted_comp_eq]
        refine multipleOperation_eq_zero_of_advance (φ := id) D.m (![A', A', A'] : Fin 3 → _) _
          ![m + 1, 1] (fun e p q h ↦ ?_) p q ?_
        · fin_cases e
          · exact hWlow p q (by simpa using h)
          · exact hZlow p q (by simpa using h)
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
  obtain ⟨W, hW, hWlow⟩ := hpow A'.length
  have hW0 : W = 0 := by
    apply Subtype.ext
    funext p q
    exact hWlow p q (by have := q.isLt; omega)
  have hz : z = 0 := by rw [← hW, hW0, map_zero]
  exact (sub_eq_zero.mp hz).symm

end FunctorUnits

section SplitGeneration

open CategoryTheory CategoryTheory.Idempotents

variable (U : C.StrictUnits) (V : D.StrictUnits) (F : C.ParityFunctor D)

/-- The split-closure comparison with the units of the twisted categories given by the unit
matrices. If `F` induces a bijection on `H^* Hom(A, A)` and preserves the unit classes, then
its extension induces bijections in both parities between the Hom cohomologies of all formal
summands of twisted complexes built from `A`. -/
theorem twistedSplitHomComparison_bijective_of_strictUnits (A : O)
    (hA : Function.Bijective (F.cohomologyMap A A))
    (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits V.toCohomologicalUnits)
    {P P₀ Q₀ Q₁ : Karoubi ((twistedCategory C).CohomologyCategory (twistedUnits C U))}
    (hP₀ : P₀.X.obj.BuiltFrom A) (hQ₁ : Q₁.X.obj.BuiltFrom A)
    (rP : Retract P P₀) (rQ : Retract Q₀ Q₁) (p : ZMod 2) :
    Function.Bijective ((twistedFunctor C D F).splitCohomologyMapAt
      (twistedFunctor_isCohomologicallyUnital U V F hF) P Q₀ p) :=
  twistedSplitHomComparison_bijective F A hA (twistedFunctor_isCohomologicallyUnital U V F hF)
    hP₀ hQ₁ rP rQ p

end SplitGeneration

end OneSidedTwistedComplex

end JainFirst.AInfinityCategory
