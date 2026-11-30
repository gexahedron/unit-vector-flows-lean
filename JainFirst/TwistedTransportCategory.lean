module

public import JainFirst.TwistedTransport
public import JainFirst.TwistedSplitGeneration
import all JainFirst.TwistedTransport
import all JainFirst.TwistedHigherIntervals
import all JainFirst.TwistedHigherJoinedEquations
import all JainFirst.TwistedHigherReindex
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedHigherOperations
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexShifts
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import Mathlib.Tactic.FinCases

/-!
# The A∞ category of one-sided twisted complexes and the extended functor

The marked path operations satisfy the Stasheff identities, and the marked path components of
the pushforward satisfy the A∞ functor equations. The grouped outer evaluations of the joined
matrix identities are identified with `AInfinityBlock.replaceTuple` and
`FunctorComponents.targetSum`. The resulting extension realizes the twisted differentials and
the unary comparison, so the split-closure comparison holds whenever the units are preserved.
-/

public noncomputable section

open Finset CategoryTheory CategoryTheory.Idempotents
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open HigherPath

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'}

section Entries

private theorem entryOf_sum {φ : O → O'} (U V : C.OneSidedTwistedComplex) {ι : Type*}
    (s : Finset ι)
    (z : ι → ∀ i : Fin U.length, ∀ j : Fin V.length,
      Q'.hom (φ (U.label i)) (φ (V.label j)))
    (i j : ℕ) :
    entryOf φ U V (∑ k ∈ s, z k) i j = ∑ k ∈ s, entryOf φ U V (z k) i j := by
  unfold entryOf
  split_ifs <;> simp only [Finset.sum_apply, map_sum, sum_const_zero]

private theorem entryOf_zero {φ : O → O'} (U V : C.OneSidedTwistedComplex) (i j : ℕ) :
    entryOf φ U V
      (0 : ∀ i : Fin U.length, ∀ j : Fin V.length,
        Q'.hom (φ (U.label i)) (φ (V.label j))) i j =
      0 := by
  unfold entryOf
  split_ifs <;> simp only [Pi.zero_apply, map_zero]

private theorem eq_of_entryOf {φ : O → O'} {U V : C.OneSidedTwistedComplex}
    {z z' : ∀ i : Fin U.length, ∀ j : Fin V.length, Q'.hom (φ (U.label i)) (φ (V.label j))}
    (h : ∀ (i : Fin U.length) (j : Fin V.length),
      entryOf φ U V z i j = entryOf φ U V z' i j) : z = z' := by
  funext i j
  apply Q'.inclusion_injective
  rw [← entryOf_fin, ← entryOf_fin]
  exact h i j

private theorem ι_castHom {A B A' B' : C.OneSidedTwistedComplex} (hA : A = A') (hB : B = B')
    (z : HomCochains A B) :
    (homQuiver C).ι A B z =
      (homQuiver C).ι A' B' (castHom (H := fun U V ↦ HomCochains U V) hA hB z) :=
  (map_castHom (H := fun U V ↦ HomCochains U V) (fun U V z ↦ (homQuiver C).ι U V z)
    hA hB z).symm

end Entries

section Operations

variable (C) in
private theorem twistedOperations_pos {m : ℕ} (hm : m ≠ 0)
    (S : Fin (m + 1) → C.OneSidedTwistedComplex) :
    twistedOperations C m S = multipleOperation S (φ := id) C.m := by
  change (if m = 0 then 0 else multipleOperation S (φ := id) C.m) = _
  exact ite_eq_right hm

variable {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

private theorem twisted_innerExtend (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) (hd : 0 < d.length) :
    (twistedOperations C).extend (d.innerPath T)
        (d.innerInputs fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (homQuiver C).ι (d.innerPath T 0) (d.innerPath T (Fin.last d.length))
        (innerValue T x d) := by
  have h := d.map_innerTuple T (fun U V (z : HomCochains U V) ↦ (homQuiver C).ι U V z) x
  beta_reduce at h
  rw [← h, ParityLinearQuiver.Operations.extend_included,
    twistedOperations_pos C hd.ne']
  rfl

/-- The insertion term of the twisted Stasheff identity at a positive-length block is the
outer marked path operation on the tuple produced by `AInfinityBlock.replaceTuple`. -/
private theorem twisted_insertion (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) (hd : 0 < d.length) :
    (twistedOperations C).insertion T d
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (homQuiver C).ι (d.outerPath T 0) (d.outerPath T (Fin.last d.outerArity))
        (multipleOperation (d.outerPath T) (φ := id) C.m
          (d.replaceTuple T x (innerValue T x d))) := by
  rw [ParityLinearQuiver.Operations.insertion_apply, twisted_innerExtend T x d hd]
  have h := d.map_replaceTuple T (fun U V (z : HomCochains U V) ↦ (homQuiver C).ι U V z) x
    (innerValue T x d)
  beta_reduce at h
  rw [← h, ParityLinearQuiver.Operations.extend_included,
    twistedOperations_pos C (by unfold AInfinityBlock.outerArity; omega)]
  rfl

private theorem outer_first (d : AInfinityBlock n) : d.outerPath T 0 = T 0 :=
  congrArg Prod.fst (d.outer_endpoints T)

private theorem outer_last (d : AInfinityBlock n) :
    d.outerPath T (Fin.last d.outerArity) = T (Fin.last n) :=
  congrArg Prod.snd (d.outer_endpoints T)

/-- The positive part of the twisted Stasheff expression is the inclusion of the matrix whose
entries are the joined insertion sums. -/
private theorem twisted_positiveStasheff
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) :
    (twistedOperations C).positiveStasheff T
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (homQuiver C).ι (T 0) (T (Fin.last n))
        (∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
          castHom (H := fun U V ↦ HomCochains U V) (outer_first T ⟨s.succ, p⟩)
            (outer_last T ⟨s.succ, p⟩)
            (multipleOperation (AInfinityBlock.outerPath ⟨s.succ, p⟩ T) (φ := id) C.m
              (AInfinityBlock.replaceTuple ⟨s.succ, p⟩ T x
                (innerValue T x ⟨s.succ, p⟩)))) := by
  unfold ParityLinearQuiver.Operations.positiveStasheff
  simp only [map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun p _ ↦ ?_
  exact (twisted_insertion T x ⟨s.succ, p⟩ s.succ_pos).trans (ι_castHom _ _ _)

/-- An entry of the matrix assembled from the twisted insertions is the joined insertion sum. -/
private theorem entryOf_positiveStasheff {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    (∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
      entryOf φ (T 0) (T (Fin.last n))
        (castHom (H := fun U V : C.OneSidedTwistedComplex ↦
            ∀ i : Fin U.length, ∀ j : Fin V.length, Q'.hom (φ (U.label i)) (φ (V.label j)))
          (outer_first T ⟨s.succ, p⟩) (outer_last T ⟨s.succ, p⟩)
          (multipleOperation (AInfinityBlock.outerPath ⟨s.succ, p⟩ T) g
            (AInfinityBlock.replaceTuple ⟨s.succ, p⟩ T x
              (innerValue T x ⟨s.succ, p⟩)))) i j) =
      joinedInsertionSum T g x (vertex (len := fun t ↦ (T t).length) 0 i)
        (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) := by
  rw [joinedInsertionSum_eq_entries T g x i j]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun p _ ↦ ?_
  exact map_castHom (H := fun U V : C.OneSidedTwistedComplex ↦
      ∀ i : Fin U.length, ∀ j : Fin V.length, Q'.hom (φ (U.label i)) (φ (V.label j)))
    (fun U V z ↦ entryOf φ U V z i j) _ _ _

variable (C) in
/-- The Stasheff identities hold for the marked path operations in every arity. -/
theorem twistedOperations_stasheff (n : ℕ) (T : Fin (n + 1) → C.OneSidedTwistedComplex) :
    (twistedOperations C).stasheff T = 0 := by
  ext x
  revert x
  intro (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
  rw [(twistedOperations C).stasheff_eq_positive T x twistedOperations_curvature,
    zero_apply, twisted_positiveStasheff T x]
  convert map_zero ((homQuiver C).ι (T 0) (T (Fin.last n)))
  apply eq_of_entryOf (φ := id)
  intro i j
  rw [entryOf_sum, entryOf_zero]
  rw [sum_congr rfl fun s _ ↦ entryOf_sum (φ := id) _ _ _ _ _ _]
  exact (entryOf_positiveStasheff T (φ := id) C.m x i j).trans
    (joinedInsertionSum_stasheff T x _ _)

end Operations

variable (C) in
/-- The parity-graded A∞ category of one-sided twisted complexes over `C`, with the marked
path operations. -/
@[expose]
def twistedCategory : AInfinityCategory (homQuiver C) where
  m := twistedOperations C
  respectsGrading := twistedOperations_respectsGrading
  stasheff := twistedOperations_stasheff C
  curvature_zero := twistedOperations_curvature

/-- The operations of the twisted category are the marked path operations. -/
theorem twistedCategory_m : (twistedCategory C).m = twistedOperations C :=
  rfl

/-- The unary operation of the twisted category is the twisted Hom differential. -/
theorem twistedCategory_differential (T S : C.OneSidedTwistedComplex) :
    (twistedCategory C).m.differential T S = homDifferential T S :=
  twistedOperations_differential T S

section Expansions

variable {f : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') f)

omit [CharP K 2] in
private theorem components_extend_first (X Y : O) (x : Q.hom X Y) :
    g.extend ![X, Y] ![Q.ι X Y x] = Q'.ι (f X) (f Y) (g.first X Y x) := by
  let a : ∀ e : Fin 1, Q.hom (![X, Y] e.castSucc) (![X, Y] e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) x
  have h : ![Q.ι X Y x] =
      fun e : Fin 1 ↦ Q.ι (![X, Y] e.castSucc) (![X, Y] e.succ) (a e) := by
    funext e
    fin_cases e
    rfl
  rw [h, FunctorComponents.extend_included]
  rfl

omit [CharP K 2] in
private theorem components_extend_second (X Y Z : O) (x : Q.hom X Y) (y : Q.hom Y Z) :
    g.extend ![X, Y, Z] ![Q.ι X Y x, Q.ι Y Z y] = Q'.ι (f X) (f Z) (g.second x y) := by
  let a : ∀ e : Fin 2, Q.hom (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) :=
    Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y)
  have h : ![Q.ι X Y x, Q.ι Y Z y] =
      fun e : Fin 2 ↦ Q.ι (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) (a e) := by
    funext e
    fin_cases e <;> rfl
  rw [h, FunctorComponents.extend_included]
  rfl

private theorem components_sourceTerm_eq (C₀ : AInfinityCategory Q) {n : ℕ}
    {X : Fin (n + 1) → O} {b : AInfinityBlock n}
    {x : Fin n → Q.ambient} {I : Fin (b.length + 1) → O} {J : Fin (b.outerArity + 1) → O}
    {y : Fin b.length → Q.ambient} {z : Q.ambient → Fin b.outerArity → Q.ambient}
    (hi : b.innerPath X = I) (hj : b.outerPath X = J)
    (hy : b.innerInputs x = y) (hz : ∀ a, b.replaceInputs x a = z a) :
    g.extend (b.outerPath X)
        (b.replaceInputs x (C₀.m.extend (b.innerPath X) (b.innerInputs x))) =
      g.extend J (z (C₀.m.extend I y)) := by
  rw [hi, hj, hy, hz]

private theorem components_sourceSum_two (C₀ : AInfinityCategory Q) (X Y Z : O)
    (a b : Q.ambient) :
    g.sourceSum C₀ ![X, Y, Z] ![a, b] =
      g.extend ![X, Y, Z] ![C₀.m.extend ![X, Y] ![a], b] +
      g.extend ![X, Y, Z] ![a, C₀.m.extend ![Y, Z] ![b]] +
      g.extend ![X, Z] ![C₀.m.extend ![X, Y, Z] ![a, b]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_two]
  let term (d : AInfinityBlock 2) :=
    g.extend (d.outerPath ![X, Y, Z])
      (d.replaceInputs ![a, b]
        (C₀.m.extend (d.innerPath ![X, Y, Z]) (d.innerInputs ![a, b])))
  change ((∑ p : Fin 2, term ⟨1, p⟩) + ∑ p : Fin 1, term ⟨2, p⟩) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine components_sourceTerm_eq g C₀ (n := 2) (b := ⟨1, 0⟩) (I := ![X, Y])
      (J := ![X, Y, Z]) (y := ![a]) (z := fun c ↦ ![c, b]) ?_ ?_ ?_ ?_
    all_goals
      try intro c
      funext e
      fin_cases e <;> rfl
  · refine components_sourceTerm_eq g C₀ (n := 2) (b := ⟨1, 1⟩) (I := ![Y, Z])
      (J := ![X, Y, Z]) (y := ![b]) (z := fun c ↦ ![a, c]) ?_ ?_ ?_ ?_
    all_goals
      try intro c
      funext e
      fin_cases e <;> rfl
  · refine components_sourceTerm_eq g C₀ (n := 2) (b := ⟨2, 0⟩) (I := ![X, Y, Z])
      (J := ![X, Z]) (y := ![a, b]) (z := fun c ↦ ![c]) ?_ ?_ ?_ ?_
    all_goals
      try intro c
      funext e
      fin_cases e <;> rfl

private theorem components_targetSum_two (D₀ : AInfinityCategory Q') (X Y Z : O)
    (a b : Q.ambient) :
    g.targetSum D₀ ![X, Y, Z] ![a, b] =
      D₀.m.extend ![f X, f Z] ![g.extend ![X, Y, Z] ![a, b]] +
      D₀.m.extend ![f X, f Y, f Z] ![g.extend ![X, Y] ![a], g.extend ![Y, Z] ![b]] := by
  let c : FunctorComponents.Cuts 2 1 :=
    ⟨![0, 2], by rw [Fin.strictMono_iff_lt_succ]; intro e; fin_cases e; decide, rfl, rfl⟩
  let d : FunctorComponents.Cuts 2 2 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_two]
  let term {k : ℕ} (z : FunctorComponents.Cuts 2 k) :=
    D₀.m.extend (f ∘ ![X, Y, Z] ∘ z.val) (fun e ↦
      g.extend ((FunctorComponents.block z e).innerPath ![X, Y, Z])
        ((FunctorComponents.block z e).innerInputs ![a, b]))
  change ((∑ z : FunctorComponents.Cuts 2 1, term z) +
    ∑ z : FunctorComponents.Cuts 2 2, term z) = _
  rw [Fintype.sum_eq_single c (fun x hx ↦ (hx (cuts_one_unique x c)).elim)]
  rw [Fintype.sum_eq_single d (fun x hx ↦ (hx (Subtype.ext (cuts_two_unique x))).elim)]
  unfold term
  refine congrArg₂ (· + ·) ?_ ?_
  · have h : f ∘ ![X, Y, Z] ∘ c.val = ![f X, f Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    congr 1
    · congr 1
      funext a
      fin_cases a <;> rfl
    · funext a
      fin_cases a <;> rfl
  · have h : f ∘ ![X, Y, Z] ∘ d.val = ![f X, f Y, f Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    all_goals
      congr 1
      · congr 1
        funext a
        fin_cases a <;> rfl
      · funext a
        fin_cases a
        rfl

end Expansions

section Functor

variable (F : C.ParityFunctor D)

private theorem twistedFunctorComponents_pos {m : ℕ} (hm : m ≠ 0)
    (S : Fin (m + 1) → C.OneSidedTwistedComplex) :
    twistedFunctorComponents F m S = multipleOperation S F.component := by
  change (if m = 0 then 0 else multipleOperation S F.component) = _
  exact ite_eq_right hm

private theorem ιmap_castHom {A B A' B' : C.OneSidedTwistedComplex} (hA : A = A') (hB : B = B')
    (z : HomCochains (map F A) (map F B)) :
    (homQuiver D).ι (map F A) (map F B) z =
      (homQuiver D).ι (map F A') (map F B')
        (castHom (H := fun U V : C.OneSidedTwistedComplex ↦ HomCochains (map F U) (map F V))
          hA hB z) :=
  (map_castHom (H := fun U V : C.OneSidedTwistedComplex ↦ HomCochains (map F U) (map F V))
    (fun U V z ↦ (homQuiver D).ι (map F U) (map F V) z) hA hB z).symm

variable {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

/-- A source term of the twisted functor equation at a positive-length block is the outer
functor component on the tuple produced by `AInfinityBlock.replaceTuple`. -/
private theorem twistedFunctor_insertion (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) (hd : 0 < d.length) :
    (twistedFunctorComponents F).extend (d.outerPath T)
        (d.replaceInputs (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e))
          ((twistedOperations C).extend (d.innerPath T)
            (d.innerInputs fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)))) =
      (homQuiver D).ι (map F (d.outerPath T 0)) (map F (d.outerPath T (Fin.last d.outerArity)))
        (multipleOperation (d.outerPath T) F.component
          (d.replaceTuple T x (innerValue T x d))) := by
  rw [twisted_innerExtend T x d hd]
  have h := d.map_replaceTuple T (fun U V (z : HomCochains U V) ↦ (homQuiver C).ι U V z) x
    (innerValue T x d)
  beta_reduce at h
  rw [← h, FunctorComponents.extend_included,
    twistedFunctorComponents_pos F (by unfold AInfinityBlock.outerArity; omega)]
  rfl

private theorem twistedFunctor_sourceSum
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) :
    (twistedFunctorComponents F).sourceSum (twistedCategory C) T
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (homQuiver D).ι (map F (T 0)) (map F (T (Fin.last n)))
        (∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
          castHom (H := fun U V : C.OneSidedTwistedComplex ↦ HomCochains (map F U) (map F V))
            (outer_first T ⟨s.succ, p⟩) (outer_last T ⟨s.succ, p⟩)
            (multipleOperation (AInfinityBlock.outerPath ⟨s.succ, p⟩ T) F.component
              (AInfinityBlock.replaceTuple ⟨s.succ, p⟩ T x
                (innerValue T x ⟨s.succ, p⟩)))) := by
  unfold FunctorComponents.sourceSum
  simp only [map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun p _ ↦ ?_
  exact (twistedFunctor_insertion F T x ⟨s.succ, p⟩ s.succ_pos).trans (ιmap_castHom F _ _ _)

/-- A target term of the twisted functor equation is the outer target operation on the tuple of
images of the inner intervals of the cut. -/
private theorem twistedFunctor_targetTerm
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) {k : ℕ}
    (c : FunctorComponents.Cuts n (k + 1)) :
    (twistedOperations D).extend (map F ∘ T ∘ c.val) (fun e ↦
        (twistedFunctorComponents F).extend ((FunctorComponents.block c e).innerPath T)
          ((FunctorComponents.block c e).innerInputs
            fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e))) =
      (homQuiver D).ι ((map F ∘ T ∘ c.val) 0) ((map F ∘ T ∘ c.val) (Fin.last (k + 1)))
        (multipleOperation (map F ∘ T ∘ c.val) (φ := id) D.m (cutTuple T F x c)) := by
  have hinner (e : Fin (k + 1)) :
      (twistedFunctorComponents F).extend ((FunctorComponents.block c e).innerPath T)
          ((FunctorComponents.block c e).innerInputs
            fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
        (homQuiver D).ι ((map F ∘ T ∘ c.val) e.castSucc) ((map F ∘ T ∘ c.val) e.succ)
          (cutTuple T F x c e) := by
    have h := (FunctorComponents.block c e).map_innerTuple T
      (fun U V (z : HomCochains U V) ↦ (homQuiver C).ι U V z) x
    beta_reduce at h
    rw [← h, FunctorComponents.extend_included,
      twistedFunctorComponents_pos F (cutBlock_pos c e).ne']
    exact ιmap_castHom F (cutInner_first T c e) (cutInner_last T c e) _
  simp only [hinner]
  rw [ParityLinearQuiver.Operations.extend_included, twistedOperations_pos D (Nat.succ_ne_zero k)]
  rfl

private theorem twistedFunctor_targetSum
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) :
    (twistedFunctorComponents F).targetSum (twistedCategory D) T
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (homQuiver D).ι (map F (T 0)) (map F (T (Fin.last n)))
        (∑ k : Fin n, ∑ c : FunctorComponents.Cuts n (k.val + 1),
          castHom (H := fun U V : D.OneSidedTwistedComplex ↦ HomCochains U V)
            (congrArg (map F ∘ T) c.prop.2.1) (congrArg (map F ∘ T) c.prop.2.2)
            (multipleOperation (map F ∘ T ∘ c.val) (φ := id) D.m (cutTuple T F x c))) := by
  unfold FunctorComponents.targetSum
  simp only [map_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun c _ ↦ ?_
  exact (twistedFunctor_targetTerm F T x c).trans (ι_castHom _ _ _)

/-- The A∞ functor equation for the marked path components, in every positive arity. -/
theorem twistedFunctor_equation (hn : 0 < n)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) :
    (twistedFunctorComponents F).sourceSum (twistedCategory C) T
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) =
      (twistedFunctorComponents F).targetSum (twistedCategory D) T
        (fun e ↦ (homQuiver C).ι (T e.castSucc) (T e.succ) (x e)) := by
  rw [twistedFunctor_sourceSum, twistedFunctor_targetSum]
  congr 1
  apply eq_of_entryOf (φ := id)
  intro i j
  rw [entryOf_sum, sum_congr rfl fun s _ ↦ entryOf_sum (φ := id) _ _ _ _ _ _, entryOf_sum,
    sum_congr rfl fun k _ ↦ entryOf_sum (φ := id) _ _ _ _ _ _]
  refine Eq.trans ?_ ((entryOf_positiveStasheff T F.component x i j).trans
    ((joinedInsertionSum_eq_target T F x _ _).trans
      ((joinedTargetSum_eq_entries T F x hn i j).trans ?_)))
  · rfl
  · refine sum_congr rfl fun k _ ↦ sum_congr rfl fun c _ ↦ ?_
    exact (map_castHom (H := fun U V : D.OneSidedTwistedComplex ↦ HomCochains U V)
      (fun U V z ↦ entryOf id U V z i j) _ _ _).symm

/-- The unary marked path component is a chain map for the twisted Hom differentials. -/
theorem twistedFunctor_chain (X Y : C.OneSidedTwistedComplex) (x : HomCochains X Y) :
    (twistedFunctorComponents F).first X Y ((twistedCategory C).m.differential X Y x) =
      (twistedCategory D).m.differential (map F X) (map F Y)
        ((twistedFunctorComponents F).first X Y x) := by
  rw [twistedCategory_differential, twistedCategory_differential, twistedFunctorComponents_first]
  exact LinearMap.congr_fun (mapHomLinear_homDifferential F X Y) x

/-- The binary marked path component is a chain homotopy for preservation of composition. -/
theorem twistedFunctor_binary (X Y Z : C.OneSidedTwistedComplex)
    (x : HomCochains X Y) (y : HomCochains Y Z) :
    (twistedFunctorComponents F).first X Z ((twistedCategory C).m.comp X Y Z x y) +
        (twistedFunctorComponents F).second ((twistedCategory C).m.differential X Y x) y +
        (twistedFunctorComponents F).second x ((twistedCategory C).m.differential Y Z y) =
      (twistedCategory D).m.differential (map F X) (map F Z)
          ((twistedFunctorComponents F).second x y) +
        (twistedCategory D).m.comp (map F X) (map F Y) (map F Z)
          ((twistedFunctorComponents F).first X Y x)
          ((twistedFunctorComponents F).first Y Z y) := by
  let a : ∀ e : Fin 2, HomCochains (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) :=
    Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y)
  have h := twistedFunctor_equation F ![X, Y, Z] (by norm_num) a
  have ha : (fun e : Fin 2 ↦ (homQuiver C).ι (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) (a e)) =
      ![(homQuiver C).ι X Y x, (homQuiver C).ι Y Z y] := by
    funext e
    fin_cases e <;> rfl
  rw [ha, components_sourceSum_two, components_targetSum_two] at h
  simp only [ParityLinearQuiver.Operations.extend_one, ParityLinearQuiver.Operations.extend_two,
    components_extend_first, components_extend_second, ← map_add] at h
  have h' := (homQuiver D).inclusion_injective _ _ h
  rw [← h']
  abel

variable (C D) in
/-- The extension of a parity functor to one-sided twisted complexes. Its object map is the
pushforward and its components are the marked path components. -/
@[expose]
def twistedFunctor (F : C.ParityFunctor D) :
    (twistedCategory C).ParityFunctor (twistedCategory D) where
  obj := map F
  component := twistedFunctorComponents F
  degree hn X p x hx := twistedFunctorComponents_mem_grade F hn X p x hx
  chain := twistedFunctor_chain F
  binary := twistedFunctor_binary F
  higher hn X x := twistedFunctor_equation F X (by omega) x

/-- The extended functor acts on objects by the pushforward. -/
theorem twistedFunctor_obj (T : C.OneSidedTwistedComplex) :
    (twistedFunctor C D F).obj T = map F T :=
  rfl

/-- The unary component of the extended functor is the unary comparison map. -/
theorem twistedFunctor_first (T S : C.OneSidedTwistedComplex) :
    (twistedFunctor C D F).component.first T S = mapHomLinear F T S :=
  twistedFunctorComponents_first F T S

end Functor

section SplitGeneration

variable (F : C.ParityFunctor D)

/-- If `F` induces a bijection on `H^* Hom(A, A)`, then the extension of `F` to one-sided
twisted complexes induces bijections in both parities between the Hom cohomologies of all
formal summands of twisted complexes built from `A`, for any choice of cohomological units
preserved by the extension. -/
theorem twistedSplitHomComparison_bijective (A : O)
    (hA : Function.Bijective (F.cohomologyMap A A))
    {U : (twistedCategory C).CohomologicalUnits} {V : (twistedCategory D).CohomologicalUnits}
    (hG : (twistedFunctor C D F).IsCohomologicallyUnital U V)
    {P P₀ Q₀ Q₁ : Karoubi ((twistedCategory C).CohomologyCategory U)}
    (hP₀ : P₀.X.obj.BuiltFrom A) (hQ₁ : Q₁.X.obj.BuiltFrom A)
    (rP : Retract P P₀) (rQ : Retract Q₀ Q₁) (p : ZMod 2) :
    Function.Bijective ((twistedFunctor C D F).splitCohomologyMapAt hG P Q₀ p) :=
  splitHomComparison_bijective_of_generator F A hA (twistedFunctor C D F) hG
    twistedCategory_differential twistedCategory_differential (twistedFunctor_obj F)
    (fun T S ↦ heq_of_eq (twistedFunctor_first F T S)) hP₀ hQ₁ rP rQ p

end SplitGeneration

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
