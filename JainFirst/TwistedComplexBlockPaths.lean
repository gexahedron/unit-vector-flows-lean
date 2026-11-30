module

public import JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexPathSums
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor

/-!
# Block matrices for one-sided twisted complexes

A path between two summands in a single diagonal block stays there. A path from the first
block to the second block crosses exactly once. The mixed entry of a path sum is therefore
linear in the mixed block.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open IncreasingPath

universe w u v u' v'

variable {m n l : ℕ}

private def leftBlock (m n : ℕ) : Fin m ↪o Fin (m + n) where
  toFun := Fin.castAdd n
  inj' := Fin.castAdd_injective m n
  map_rel_iff' := Iff.rfl

private def rightBlock (m n : ℕ) : Fin n ↪o Fin (m + n) where
  toFun := Fin.natAdd m
  inj' := Fin.natAdd_injective n m
  map_rel_iff' := Nat.add_le_add_iff_left

private theorem leftBlock_lt (a : Fin m) (b : Fin n) : leftBlock m n a < rightBlock m n b := by
  change a.val < m + b.val
  omega

private theorem leftBlock_val (a : Fin m) : (leftBlock m n a).val = a.val := rfl

private theorem rightBlock_val (b : Fin n) : (rightBlock m n b).val = m + b.val := rfl

private theorem leftBlock_image (a : Fin (m + n)) (ha : a.val < m) :
    ∃ i, leftBlock m n i = a :=
  ⟨⟨a.val, ha⟩, Fin.ext rfl⟩

private theorem rightBlock_image (a : Fin (m + n)) (ha : m ≤ a.val) :
    ∃ i, rightBlock m n i = a := by
  refine ⟨⟨a.val - m, by omega⟩, Fin.ext ?_⟩
  change m + (a.val - m) = a.val
  omega

private def mapPath (e : Fin m ↪o Fin l) {a b : Fin m} (P : IncreasingPath a b) :
    IncreasingPath (e a) (e b) :=
  ⟨P.val.map e.toEmbedding, by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
    have h := mem_Icc.mp (P.prop.1 ht)
    exact mem_Icc.mpr ⟨e.monotone h.1, e.monotone h.2⟩,
    mem_map.mpr ⟨a, P.prop.2.1, rfl⟩,
    mem_map.mpr ⟨b, P.prop.2.2.1, rfl⟩, e.strictMono P.prop.2.2.2⟩

private theorem mapPath_range (e : Fin m ↪o Fin l) {a b : Fin m} (P : IncreasingPath a b) :
    Set.range (e ∘ P.vertex) = (mapPath e P).val := by
  rw [Set.range_comp, P.range_vertex]
  ext x
  exact ⟨fun ⟨y, hy, he⟩ ↦ mem_map.mpr ⟨y, hy, he⟩,
    fun hx ↦ mem_map.mp hx⟩

private def mapPathEquiv (e : Fin m ↪o Fin l) (a b : Fin m)
    (hc : ∀ x ∈ Icc (e a) (e b), ∃ y, e y = x) :
    IncreasingPath a b ≃ IncreasingPath (e a) (e b) := by
  refine Equiv.ofBijective (mapPath e) ⟨?_, ?_⟩
  · intro P S h
    apply Subtype.ext
    exact Finset.map_injective e.toEmbedding (congrArg Subtype.val h)
  · intro S
    let P := univ.filter fun x ↦ e x ∈ S.val
    have hsub : P ⊆ Icc a b := by
      intro x hx
      have h := mem_Icc.mp (S.prop.1 (mem_filter.mp hx).2)
      exact mem_Icc.mpr ⟨e.le_iff_le.mp h.1, e.le_iff_le.mp h.2⟩
    let T : IncreasingPath a b :=
      ⟨P, hsub, mem_filter.mpr ⟨mem_univ _, S.prop.2.1⟩,
        mem_filter.mpr ⟨mem_univ _, S.prop.2.2.1⟩, e.lt_iff_lt.mp S.prop.2.2.2⟩
    refine ⟨T, Subtype.ext ?_⟩
    ext x
    change x ∈ P.map e.toEmbedding ↔ x ∈ S.val
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y, rfl⟩ := hc x (S.prop.1 hx)
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

section Matrices

variable {M : Type*}

private def blocks (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (lr : Fin m → Fin n → M) (rl : Fin n → Fin m → M) (a b : Fin (m + n)) : M :=
  match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
  | .inl i, .inl j => ll i j
  | .inr i, .inr j => rr i j
  | .inl i, .inr j => lr i j
  | .inr i, .inl j => rl i j

@[simp] private theorem blocks_ll (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (lr : Fin m → Fin n → M) (rl : Fin n → Fin m → M) (a b : Fin m) :
    blocks ll rr lr rl (leftBlock m n a) (leftBlock m n b) = ll a b := by
  simp [blocks, leftBlock]

@[simp] private theorem blocks_rr (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (lr : Fin m → Fin n → M) (rl : Fin n → Fin m → M) (a b : Fin n) :
    blocks ll rr lr rl (rightBlock m n a) (rightBlock m n b) = rr a b := by
  simp [blocks, rightBlock]

@[simp] private theorem blocks_lr (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (lr : Fin m → Fin n → M) (rl : Fin n → Fin m → M) (a : Fin m) (b : Fin n) :
    blocks ll rr lr rl (leftBlock m n a) (rightBlock m n b) = lr a b := by
  simp [blocks, leftBlock, rightBlock]

@[simp] private theorem blocks_rl (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (lr : Fin m → Fin n → M) (rl : Fin n → Fin m → M) (a : Fin n) (b : Fin m) :
    blocks ll rr lr rl (rightBlock m n a) (leftBlock m n b) = rl a b := by
  simp [blocks, leftBlock, rightBlock]

private theorem no_right_to_left (i : Fin m) (j : Fin n) :
    IsEmpty (IncreasingPath (rightBlock m n j) (leftBlock m n i)) :=
  ⟨fun P ↦ (leftBlock_lt i j).not_gt P.prop.2.2.2⟩

private theorem cross_exists (i : Fin m) (j : Fin n)
    (P : IncreasingPath (leftBlock m n i) (rightBlock m n j)) :
    ∃ e : Fin P.arity, (P.left e).val < m ∧ m ≤ (P.right e).val := by
  have hex : ∃ k : ℕ, ∃ hk : k < P.arity + 1, m ≤ (P.vertex ⟨k, hk⟩).val :=
    ⟨P.arity, Nat.lt_succ_self _, by
      change m ≤ (P.vertex (Fin.last _)).val
      rw [P.vertex_last, rightBlock_val]
      omega⟩
  obtain ⟨hk, hb⟩ := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! h
    have he : (⟨Nat.find hex, hk⟩ : Fin (P.arity + 1)) = 0 := Fin.ext
      (Nat.eq_zero_of_le_zero h)
    rw [he, vertex_zero, leftBlock_val] at hb
    exact i.isLt.not_ge hb
  let e : Fin P.arity := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨e, lt_of_not_ge fun h ↦ Nat.find_min hex (by dsimp [e]; omega)
    ⟨e.castSucc.isLt, h⟩, ?_⟩
  have he : e.succ = ⟨Nat.find hex, hk⟩ := by
    apply Fin.ext
    change Nat.find hex - 1 + 1 = Nat.find hex
    omega
  simpa only [right, he] using hb

private theorem cross_unique (i : Fin m) (j : Fin n)
    (P : IncreasingPath (leftBlock m n i) (rightBlock m n j)) {e f : Fin P.arity}
    (he : (P.left e).val < m ∧ m ≤ (P.right e).val)
    (hf : (P.left f).val < m ∧ m ≤ (P.right f).val) : e = f := by
  rcases lt_trichotomy e f with h | rfl | h
  · have he' : P.right e ≤ P.left f := P.vertex.monotone (show e.succ ≤ f.castSucc from h)
    exact (hf.1.not_ge (he.2.trans he')).elim
  · rfl
  · have hf' : P.right f ≤ P.left e := P.vertex.monotone (show f.succ ≤ e.castSucc from h)
    exact (he.1.not_ge (hf.2.trans hf')).elim

private theorem cross_eq_of_not_cross (a b : Fin (m + n)) (h : a ≤ b)
    (h' : ¬ (a.val < m ∧ m ≤ b.val)) :
    (a.val < m ∧ b.val < m) ∨ (m ≤ a.val ∧ m ≤ b.val) := by
  change a.val ≤ b.val at h
  omega

end Matrices

section Evaluation

variable {K : Type w} [CommRing K] {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private theorem pathSum_on_embedding (g : PathMap K l M N) (x : Fin l → Fin l → M)
    (e : Fin m ↪o Fin l) (a b : Fin m)
    (hc : ∀ t ∈ Icc (e a) (e b), ∃ s, e s = t) :
    pathSum g x (e a) (e b) =
      pathSum (fun {_} v ↦ g (e ∘ v)) (fun i j ↦ x (e i) (e j)) a b := by
  unfold pathSum
  symm
  refine Fintype.sum_equiv (mapPathEquiv e a b hc) _ _ fun P ↦ ?_
  exact evaluate_eq g (mapPath e P) _ (e.strictMono.comp P.vertex.strictMono)
    (mapPath_range e P) x

private theorem pathSum_leftBlock (g : PathMap K (m + n) M N) (x : Fin (m + n) → _)
    (a b : Fin m) :
    pathSum g x (leftBlock m n a) (leftBlock m n b) =
      pathSum (fun {_} v ↦ g (leftBlock m n ∘ v))
        (fun i j ↦ x (leftBlock m n i) (leftBlock m n j)) a b := by
  apply pathSum_on_embedding
  intro t ht
  have hb : t.val ≤ b.val := (mem_Icc.mp ht).2
  exact leftBlock_image t (hb.trans_lt b.isLt)

private theorem pathSum_rightBlock (g : PathMap K (m + n) M N) (x : Fin (m + n) → _)
    (a b : Fin n) :
    pathSum g x (rightBlock m n a) (rightBlock m n b) =
      pathSum (fun {_} v ↦ g (rightBlock m n ∘ v))
        (fun i j ↦ x (rightBlock m n i) (rightBlock m n j)) a b := by
  apply pathSum_on_embedding
  intro t ht
  apply rightBlock_image t
  have h : m + a.val ≤ t.val := (mem_Icc.mp ht).1
  omega

private theorem pathSum_right_left (g : PathMap K (m + n) M N) (x : Fin (m + n) → _)
    (i : Fin m) (j : Fin n) :
    pathSum g x (rightBlock m n j) (leftBlock m n i) = 0 := by
  let _ := no_right_to_left i j
  simp [pathSum]

private theorem sameBlock (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (u v : Fin m → Fin n → M) (a b : Fin (m + n)) (h : a ≤ b)
    (h' : ¬ (a.val < m ∧ m ≤ b.val)) :
    blocks ll rr u 0 a b = blocks ll rr v 0 a b := by
  rcases cross_eq_of_not_cross a b h h' with h | h
  · obtain ⟨i, rfl⟩ := leftBlock_image a h.1
    obtain ⟨j, rfl⟩ := leftBlock_image b h.2
    simp
  · obtain ⟨i, rfl⟩ := rightBlock_image a h.1
    obtain ⟨j, rfl⟩ := rightBlock_image b h.2
    simp

private theorem mixed_zero (hij : Fin m → Fin n → M) (a b : Fin (m + n)) (h : a ≤ b)
    (h' : ¬ (a.val < m ∧ m ≤ b.val)) :
    blocks 0 0 hij 0 a b = 0 := by
  rcases cross_eq_of_not_cross a b h h' with h | h
  · obtain ⟨i, rfl⟩ := leftBlock_image a h.1
    obtain ⟨j, rfl⟩ := leftBlock_image b h.2
    simp
  · obtain ⟨i, rfl⟩ := rightBlock_image a h.1
    obtain ⟨j, rfl⟩ := rightBlock_image b h.2
    simp

private theorem blocks_mixed (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M)
    (u : Fin m → Fin n → M) (a b : Fin (m + n)) (h : a.val < m ∧ m ≤ b.val) :
    blocks ll rr u 0 a b = blocks 0 0 u 0 a b := by
  obtain ⟨i, rfl⟩ := leftBlock_image a h.1
  obtain ⟨j, rfl⟩ := rightBlock_image b h.2
  simp

private theorem cross_eval (g : PathMap K (m + n) M N)
    (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M) (u v : Fin m → Fin n → M)
    (i : Fin m) (j : Fin n) (P : IncreasingPath (leftBlock m n i) (rightBlock m n j)) :
    (∑ e : Fin P.arity, atEdge (g P.vertex) e
      (fun a ↦ blocks ll rr u 0 (P.left a) (P.right a))
      (blocks 0 0 v 0 (P.left e) (P.right e))) =
      evaluate g P.vertex (blocks ll rr v 0) := by
  obtain ⟨e, he⟩ := cross_exists i j P
  rw [Fintype.sum_eq_single e]
  · unfold atEdge evaluate
    rw [MultilinearMap.toLinearMap_apply]
    apply congrArg (g P.vertex)
    funext a
    by_cases h : a = e
    · subst a
      rw [Function.update_self]
      exact (blocks_mixed ll rr v _ _ he).symm
    · rw [Function.update_of_ne h]
      exact sameBlock ll rr u v _ _ (P.left_lt_right a).le
        (fun contra ↦ h (cross_unique i j P contra he))
  · intro a ha
    rw [mixed_zero v _ _ (P.left_lt_right a).le
      (fun contra ↦ ha (cross_unique i j P contra he)), map_zero]

private def blockLabels {O : Type u} (L : Fin m → O) (R : Fin n → O) :
    Fin (m + n) → O :=
  Sum.elim L R ∘ finSumFinEquiv.symm

@[simp] private theorem blockLabels_left {O : Type u} (L : Fin m → O) (R : Fin n → O)
    (i : Fin m) : blockLabels L R (leftBlock m n i) = L i := by
  simp [blockLabels, leftBlock]

@[simp] private theorem blockLabels_right {O : Type u} (L : Fin m → O) (R : Fin n → O)
    (j : Fin n) : blockLabels L R (rightBlock m n j) = R j := by
  simp [blockLabels, rightBlock]

end Evaluation

section MixedOperation

variable {K : Type w} [CommRing K] {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private def mixedEntry (a b : Fin (m + n)) : (Fin m → Fin n → M) →ₗ[K] M :=
  match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
  | .inl i, .inr j => LinearMap.proj j ∘ₗ LinearMap.proj i
  | _, _ => 0

private theorem mixedEntry_apply (a b : Fin (m + n)) (x : Fin m → Fin n → M) :
    mixedEntry (K := K) a b x = blocks 0 0 x 0 a b := by
  unfold mixedEntry blocks
  cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> rfl

private def mixedLinear (g : PathMap K (m + n) M N) (ll : Fin m → Fin m → M)
    (rr : Fin n → Fin n → M) : (Fin m → Fin n → M) →ₗ[K] (Fin m → Fin n → N) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    ∑ P : IncreasingPath (leftBlock m n i) (rightBlock m n j), ∑ e : Fin P.arity,
      atEdge (g P.vertex) e (fun a ↦ blocks ll rr 0 0 (P.left a) (P.right a)) ∘ₗ
        mixedEntry (P.left e) (P.right e)

private theorem mixedLinear_apply (g : PathMap K (m + n) M N) (ll : Fin m → Fin m → M)
    (rr : Fin n → Fin n → M) (x : Fin m → Fin n → M) (i : Fin m) (j : Fin n) :
    mixedLinear g ll rr x i j =
      pathSum g (blocks ll rr x 0) (leftBlock m n i) (rightBlock m n j) := by
  simp only [mixedLinear, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    mixedEntry_apply, pathSum]
  exact sum_congr rfl fun P _ ↦ cross_eval g ll rr 0 x i j P

end MixedOperation

section Category

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

private def leftRightInclusion (T S : C.OneSidedTwistedComplex) :
    HomCochains T S →ₗ[K] (Fin T.length → Fin S.length → Q.ambient) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    Q.ι (T.label i) (S.label j) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj i

private def joinedLabel (T S : C.OneSidedTwistedComplex) := blockLabels T.label S.label

private abbrev joinedMatrix (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :=
  blocks (includeMatrix T.δ) (includeMatrix S.δ) (leftRightInclusion T S f) 0

omit [CharP K 2] in
private theorem reinclude_at_objects {X Y X' Y' : O} (ha : X = X') (hb : Y = Y')
    (x : Q.hom X Y) : Q.ι X' Y' (Q.π X' Y' (Q.ι X Y x)) = Q.ι X Y x := by
  subst X'
  subst Y'
  rw [Q.π_ι]

private def joinedCochains (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (a b : Fin (T.length + S.length)) : Q.hom (joinedLabel T S a) (joinedLabel T S b) :=
  Q.π _ _ (joinedMatrix T S f a b)

private theorem blocks_ext {M : Type*} {x y : Fin (m + n) → Fin (m + n) → M}
    (hll : ∀ i j, x (leftBlock m n i) (leftBlock m n j) =
      y (leftBlock m n i) (leftBlock m n j))
    (hrr : ∀ i j, x (rightBlock m n i) (rightBlock m n j) =
      y (rightBlock m n i) (rightBlock m n j))
    (hlr : ∀ i j, x (leftBlock m n i) (rightBlock m n j) =
      y (leftBlock m n i) (rightBlock m n j))
    (hrl : ∀ i j, x (rightBlock m n i) (leftBlock m n j) =
      y (rightBlock m n i) (leftBlock m n j)) :
    x = y := by
  funext a b
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b
  · exact hll a b
  · exact hlr a b
  · exact hrl a b
  · exact hrr a b

private theorem joinedCochains_inclusion (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    includeMatrix (joinedCochains T S f) = joinedMatrix T S f := by
  apply blocks_ext
  · intro i j
    simp only [includeMatrix, joinedCochains, joinedMatrix, blocks_ll]
    exact reinclude_at_objects (blockLabels_left _ _ _).symm
      (blockLabels_left _ _ _).symm (T.δ i j)
  · intro i j
    simp only [includeMatrix, joinedCochains, joinedMatrix, blocks_rr]
    exact reinclude_at_objects (blockLabels_right _ _ _).symm
      (blockLabels_right _ _ _).symm (S.δ i j)
  · intro i j
    simp only [includeMatrix, joinedCochains, joinedMatrix, blocks_lr,
      leftRightInclusion, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact reinclude_at_objects (blockLabels_left _ _ _).symm
      (blockLabels_right _ _ _).symm (f i j)
  · intro i j
    simp [includeMatrix, joinedCochains]

private theorem joinedCochains_triangular (T S : C.OneSidedTwistedComplex)
    (f : HomCochains T S) (a b : Fin (T.length + S.length)) (hab : b ≤ a) :
    joinedCochains T S f a b = 0 := by
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b
  · change leftBlock _ _ b ≤ leftBlock _ _ a at hab
    change joinedCochains _ _ _ (leftBlock _ _ a) (leftBlock _ _ b) = _
    simp [joinedCochains, includeMatrix, T.triangular _ _ ((leftBlock _ _).le_iff_le.mp hab)]
  · exact ((leftBlock_lt a b).not_ge hab).elim
  · change joinedCochains _ _ _ (rightBlock _ _ a) (leftBlock _ _ b) = _
    simp [joinedCochains]
  · change rightBlock _ _ b ≤ rightBlock _ _ a at hab
    change joinedCochains _ _ _ (rightBlock _ _ a) (rightBlock _ _ b) = _
    simp [joinedCochains, includeMatrix, S.triangular _ _ ((rightBlock _ _).le_iff_le.mp hab)]

variable {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)

private abbrev joinedComponent (T S : C.OneSidedTwistedComplex) :
    PathMap K (T.length + S.length) Q.ambient Q'.ambient :=
  fun {_} v ↦ g.extend (joinedLabel T S ∘ v)

/-- Extend a family of multilinear path maps to a linear operation on the mixed block,
with the twisting matrices of the source and target inserted on its two sides. -/
def mixedOperation (T S : C.OneSidedTwistedComplex) :
    HomCochains T S →ₗ[K] (∀ i : Fin T.length, ∀ j : Fin S.length,
      Q'.hom (φ (T.label i)) (φ (S.label j))) :=
  (LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    Q'.π (φ (T.label i)) (φ (S.label j)) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj i) ∘ₗ
    mixedLinear (joinedComponent g T S) (includeMatrix T.δ) (includeMatrix S.δ) ∘ₗ
    leftRightInclusion T S

private theorem mixedOperation_included (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (i : Fin T.length) (j : Fin S.length) :
    Q'.ι (φ (T.label i)) (φ (S.label j)) (mixedOperation g T S f i j) =
      pathSum (joinedComponent g T S) (joinedMatrix T S f)
        (leftBlock _ _ i) (rightBlock _ _ j) := by
  simp only [mixedOperation, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
    mixedLinear_apply, pathSum, map_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  let X := joinedLabel T S ∘ P.vertex
  let z (e : Fin P.arity) := joinedMatrix T S f (P.left e) (P.right e)
  change Q'.ι (φ (T.label i)) (φ (S.label j)) (Q'.π _ _ (g.extend X z)) = g.extend X z
  simp only [FunctorComponents.extend, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply]
  have h₀ : φ (X 0) = φ (T.label i) := congrArg φ (by
    change joinedLabel T S (P.vertex 0) = T.label i
    rw [P.vertex_zero]
    exact blockLabels_left _ _ _)
  have h₁ : φ (X (Fin.last _)) = φ (S.label j) := congrArg φ (by
    change joinedLabel T S (P.vertex (Fin.last _)) = S.label j
    rw [P.vertex_last]
    exact blockLabels_right _ _ _)
  exact reinclude_at_objects h₀ h₁ _

private theorem joinedComponent_left (T S : C.OneSidedTwistedComplex)
    {a : ℕ} (p : Fin (a + 1) → Fin T.length) :
    joinedComponent g T S (leftBlock _ _ ∘ p) = g.extend (T.label ∘ p) := by
  change g.extend (joinedLabel T S ∘ leftBlock _ _ ∘ p) = _
  apply congrArg (fun v : Fin (a + 1) → O ↦ g.extend v)
  funext k
  exact blockLabels_left _ _ _

private theorem joinedComponent_right (T S : C.OneSidedTwistedComplex)
    {a : ℕ} (p : Fin (a + 1) → Fin S.length) :
    joinedComponent g T S (rightBlock _ _ ∘ p) = g.extend (S.label ∘ p) := by
  change g.extend (joinedLabel T S ∘ rightBlock _ _ ∘ p) = _
  apply congrArg (fun v : Fin (a + 1) → O ↦ g.extend v)
  funext k
  exact blockLabels_right _ _ _

private theorem joined_pathSum (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    pathSum (joinedComponent g T S) (joinedMatrix T S f) =
      blocks (pathSum (fun {_} p ↦ g.extend (T.label ∘ p)) (includeMatrix T.δ))
        (pathSum (fun {_} p ↦ g.extend (S.label ∘ p)) (includeMatrix S.δ))
        (fun i j ↦ Q'.ι _ _ (mixedOperation g T S f i j)) 0 := by
  apply blocks_ext
  · intro i j
    rw [pathSum_leftBlock, blocks_ll]
    simp only [joinedComponent_left, joinedMatrix, blocks_ll]
  · intro i j
    rw [pathSum_rightBlock, blocks_rr]
    simp only [joinedComponent_right, joinedMatrix, blocks_rr]
  · intro i j
    rw [blocks_lr, mixedOperation_included]
  · intro i j
    rw [blocks_rl, pathSum_right_left]
    rfl

end Category

section MixedLaws

variable {K : Type w} [CommRing K] {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private theorem cross_pathSum (g : PathMap K (m + n) M N)
    (ll : Fin m → Fin m → M) (rr : Fin n → Fin n → M) (u v : Fin m → Fin n → M)
    (i : Fin m) (j : Fin n) :
    (∑ P : IncreasingPath (leftBlock m n i) (rightBlock m n j), ∑ e : Fin P.arity,
      atEdge (g P.vertex) e (fun a ↦ blocks ll rr u 0 (P.left a) (P.right a))
      (blocks 0 0 v 0 (P.left e) (P.right e))) =
      pathSum g (blocks ll rr v 0) (leftBlock m n i) (rightBlock m n j) :=
  sum_congr rfl fun P _ ↦ cross_eval g ll rr u v i j P

end MixedLaws

section HomComplex

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

/-- The twisted Hom differential expressed as the mixed block of the Maurer–Cartan sum
of the two twists and the input cochain. -/
def matrixHomDifferential (T S : C.OneSidedTwistedComplex) :
    HomCochains T S →ₗ[K] HomCochains T S :=
  mixedOperation (φ := id) C.m T S

private theorem joined_maurerCartan (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    pathSum (operationOnPath C.m (joinedLabel T S)) (joinedMatrix T S f) =
      blocks 0 0 (leftRightInclusion T S (matrixHomDifferential T S f)) 0 := by
  change pathSum (joinedComponent (φ := id) C.m T S) (joinedMatrix T S f) = _
  rw [joined_pathSum]
  have hT : pathSum (operationOnPath C.m T.label) (includeMatrix T.δ) = 0 := by
    funext i j
    rw [pathSum_maurerCartan C T.label T.δ T.triangular i j, T.equation, map_zero]
    rfl
  have hS : pathSum (operationOnPath C.m S.label) (includeMatrix S.δ) = 0 := by
    funext i j
    rw [pathSum_maurerCartan C S.label S.δ S.triangular i j, S.equation, map_zero]
    rfl
  change blocks (pathSum (operationOnPath C.m T.label) (includeMatrix T.δ))
      (pathSum (operationOnPath C.m S.label) (includeMatrix S.δ)) _ 0 = _
  rw [hT, hS]
  rfl

private theorem joined_maurerCartan_included (T S : C.OneSidedTwistedComplex)
    (f : HomCochains T S) :
    includeMatrix (maurerCartan C (joinedLabel T S) (joinedCochains T S f)) =
      pathSum (operationOnPath C.m (joinedLabel T S)) (joinedMatrix T S f) := by
  rw [← joinedCochains_inclusion T S f]
  funext a b
  exact (pathSum_maurerCartan C _ _ (joinedCochains_triangular T S f) a b).symm

/-- The mixed-block differential squares to zero on every Hom cochain module. -/
theorem matrixHomDifferential_sq (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    matrixHomDifferential T S (matrixHomDifferential T S f) = 0 := by
  funext i j
  apply Q.inclusion_injective (T.label i) (S.label j)
  have h := maurerCartan_firstVariation_eq_zero C (joinedLabel T S) (joinedCochains T S f)
    (joinedCochains_triangular T S f) (leftBlock _ _ i) (rightBlock _ _ j)
  change (∑ P : IncreasingPath (leftBlock _ _ i) (rightBlock _ _ j), ∑ e : Fin P.arity,
    atEdge (operationOnPath C.m (joinedLabel T S) P.vertex) e
      (fun a ↦ includeMatrix (joinedCochains T S f) (P.left a) (P.right a))
      (includeMatrix (maurerCartan C (joinedLabel T S) (joinedCochains T S f))
        (P.left e) (P.right e))) = 0 at h
  rw [joinedCochains_inclusion, joined_maurerCartan_included, joined_maurerCartan] at h
  rw [cross_pathSum (operationOnPath C.m (joinedLabel T S))] at h
  have he := (mixedOperation_included (φ := id) (g := C.m) T S
    (matrixHomDifferential T S f) i j).trans h
  simpa only [id_eq, matrixHomDifferential, Pi.zero_apply, map_zero] using he

variable (F : C.ParityFunctor D)

/-- The unary path formula for the extension of an A∞ functor to twisted Hom cochains. -/
def mapHomLinear (T S : C.OneSidedTwistedComplex) :
    HomCochains T S →ₗ[K] HomCochains (map F T) (map F S) :=
  mixedOperation F.component T S

private theorem joined_map_label (T S : C.OneSidedTwistedComplex) :
    joinedLabel (map F T) (map F S) = F.obj ∘ joinedLabel T S := by
  funext a
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a
  · change joinedLabel (map F T) (map F S) (leftBlock _ _ a) =
      F.obj (joinedLabel T S (leftBlock _ _ a))
    simp only [joinedLabel, blockLabels_left]
    rfl
  · change joinedLabel (map F T) (map F S) (rightBlock _ _ a) =
      F.obj (joinedLabel T S (rightBlock _ _ a))
    simp only [joinedLabel, blockLabels_right]
    rfl

private theorem joined_mapTwisting (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    pathSum (functorOnPath F (joinedLabel T S)) (joinedMatrix T S f) =
      joinedMatrix (map F T) (map F S) (mapHomLinear F T S f) := by
  change pathSum (joinedComponent F.component T S) (joinedMatrix T S f) = _
  rw [joined_pathSum]
  have hT := funext fun a ↦ funext fun b ↦ pathSum_mapTwisting F T a b
  have hS := funext fun a ↦ funext fun b ↦ pathSum_mapTwisting F S a b
  rw [hT, hS]
  rfl

/-- The unary path formula intertwines the two mixed-block differentials. -/
theorem mapHomLinear_chain (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) :
    mapHomLinear F T S (matrixHomDifferential T S f) =
      matrixHomDifferential (map F T) (map F S) (mapHomLinear F T S f) := by
  funext i j
  apply Q'.inclusion_injective (F.obj (T.label i)) (F.obj (S.label j))
  have h := functor_pathSum_eq F (joinedLabel T S) (joinedCochains T S f)
    (leftBlock _ _ i) (rightBlock _ _ j)
  rw [joinedCochains_inclusion, joined_mapTwisting, joined_maurerCartan,
    ← joined_map_label F T S] at h
  rw [cross_pathSum (functorOnPath F (joinedLabel T S))] at h
  exact (mixedOperation_included F.component T S (matrixHomDifferential T S f) i j).trans
    (h.symm.trans
      (mixedOperation_included (φ := id) (g := D.m) (map F T) (map F S)
        (mapHomLinear F T S f) i j).symm)

end HomComplex

section Grading

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

private abbrev joinedShift (T S : C.OneSidedTwistedComplex) := blockLabels T.shift S.shift

omit [CharP K 2] in
private theorem project_mem {X Y X' Y' : O'} (hX : X = X') (hY : Y = Y')
    {p : ZMod 2} {x : Q'.hom X Y} (hx : x ∈ (Q'.grading X Y).piece p) :
    Q'.π X' Y' (Q'.ι X Y x) ∈ (Q'.grading X' Y').piece p := by
  subst X'
  subst Y'
  rwa [Q'.π_ι]

private theorem joinedCochains_degree (T S : C.OneSidedTwistedComplex)
    (f : HomCochains T S) (p : ZMod 2) (hf : f ∈ homPiece T S p)
    (a b : Fin (T.length + S.length)) :
    joinedCochains T S f a b ∈ (Q.grading (joinedLabel T S a) (joinedLabel T S b)).piece
      ((if a.val < T.length ∧ T.length ≤ b.val then p else 1) +
        joinedShift T S b - joinedShift T S a) := by
  have h (i : Fin T.length) (j : Fin S.length) :
      f i j ∈ (Q.grading (T.label i) (S.label j)).piece (p + S.shift j - T.shift i) := by
    have he := hf
    simp only [homPiece, Submodule.mem_pi, Set.mem_univ, forall_const] at he
    exact he i j
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b
  · change joinedCochains T S f (leftBlock _ _ a) (leftBlock _ _ b) ∈
      (Q.grading _ _).piece ((if a.val < T.length ∧ T.length ≤ b.val then p else 1) +
        joinedShift T S (leftBlock _ _ b) - joinedShift T S (leftBlock _ _ a))
    simp only [joinedCochains, blocks_ll, includeMatrix, joinedShift, blockLabels_left,
      Nat.not_le_of_lt b.isLt, and_false, ite_false]
    exact project_mem (blockLabels_left _ _ _).symm (blockLabels_left _ _ _).symm (T.degree a b)
  · change joinedCochains T S f (leftBlock _ _ a) (rightBlock _ _ b) ∈
      (Q.grading _ _).piece ((if a.val < T.length ∧ T.length ≤ T.length + b.val then p else 1) +
        joinedShift T S (rightBlock _ _ b) - joinedShift T S (leftBlock _ _ a))
    simp only [joinedCochains, blocks_lr, leftRightInclusion, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, joinedShift, blockLabels_left, blockLabels_right,
      a.isLt, Nat.le_add_right, and_self, ite_true]
    exact project_mem (blockLabels_left _ _ _).symm (blockLabels_right _ _ _).symm (h a b)
  · change joinedCochains T S f (rightBlock _ _ a) (leftBlock _ _ b) ∈ _
    simp only [joinedCochains, blocks_rl, Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  · change joinedCochains T S f (rightBlock _ _ a) (rightBlock _ _ b) ∈
      (Q.grading _ _).piece ((if T.length + a.val < T.length ∧
        T.length ≤ T.length + b.val then p else 1) +
        joinedShift T S (rightBlock _ _ b) - joinedShift T S (rightBlock _ _ a))
    have ha : ¬ T.length + a.val < T.length := by omega
    simp only [joinedCochains, blocks_rr, includeMatrix, joinedShift, blockLabels_right,
      ha, false_and, ite_false]
    exact project_mem (blockLabels_right _ _ _).symm (blockLabels_right _ _ _).symm (S.degree a b)

private theorem sum_crossParities (i : Fin m) (j : Fin n)
    (P : IncreasingPath (leftBlock m n i) (rightBlock m n j)) (p : ZMod 2) :
    (∑ e : Fin P.arity, if (P.left e).val < m ∧ m ≤ (P.right e).val then p else 1) =
      ((P.arity - 1 : ℕ) : ZMod 2) + p := by
  obtain ⟨e, he⟩ := cross_exists i j P
  let q (a : Fin P.arity) : ZMod 2 := if (P.left a).val < m ∧ m ≤ (P.right a).val then p else 1
  have heval : q e = p := ite_eq_left he
  have hrest : (∑ a ∈ univ.erase e, q a) = ((P.arity - 1 : ℕ) : ZMod 2) := by
    calc
      _ = ∑ _ ∈ univ.erase e, (1 : ZMod 2) := by
        refine sum_congr rfl fun a ha ↦ ite_eq_right ?_
        exact fun h ↦ (ne_of_mem_erase ha) (cross_unique i j P h he)
      _ = _ := by
        rw [sum_const, nsmul_one, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  change (∑ a, q a) = _
  rw [← sum_erase_add univ q (mem_univ e), hrest, heval]

private theorem sum_degrees {r : ℕ} (s : Fin (r + 1) → ZMod 2) (p : Fin r → ZMod 2) :
    (∑ a, (p a + s a.succ - s a.castSucc)) = (∑ a, p a) + s (Fin.last r) - s 0 := by
  have hs : (∑ a : Fin r, s a.succ) - ∑ a : Fin r, s a.castSucc = s (Fin.last r) - s 0 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (s 0), add_comm (s (Fin.last r)),
      ← Fin.sum_univ_succ, ← Fin.sum_univ_castSucc]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [add_sub_assoc, hs, ← add_sub_assoc]


private theorem mixedOperation_degree {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ) (d : ZMod 2)
    (hg : ∀ {r : ℕ}, 0 < r → ∀ (X : Fin (r + 1) → O) (q : Fin r → ZMod 2)
      (f : ∀ a : Fin r, Q.hom (X a.castSucc) (X a.succ)),
      (∀ a, f a ∈ (Q.grading (X a.castSucc) (X a.succ)).piece (q a)) →
        g r X f ∈ (Q'.grading (φ (X 0)) (φ (X (Fin.last r)))).piece ((∑ a, q a) + (d - r)))
    (T S : C.OneSidedTwistedComplex) (p : ZMod 2) (f : HomCochains T S)
    (hf : f ∈ homPiece T S p) (i : Fin T.length) (j : Fin S.length) :
    mixedOperation g T S f i j ∈ (Q'.grading (φ (T.label i)) (φ (S.label j))).piece
      (p + (d - 1) + S.shift j - T.shift i) := by
  simp only [mixedOperation, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
    mixedLinear_apply, pathSum, map_sum]
  refine Submodule.sum_mem _ fun P _ ↦ ?_
  let X := joinedLabel T S ∘ P.vertex
  let sh := joinedShift T S ∘ P.vertex
  let x (e : Fin P.arity) : Q.hom (X e.castSucc) (X e.succ) :=
    joinedCochains T S f (P.left e) (P.right e)
  let q (e : Fin P.arity) : ZMod 2 :=
    if (P.left e).val < T.length ∧ T.length ≤ (P.right e).val then p else 1
  have hx (e : Fin P.arity) :
      x e ∈ (Q.grading (X e.castSucc) (X e.succ)).piece (q e + sh e.succ - sh e.castSucc) :=
    joinedCochains_degree T S f p hf (P.left e) (P.right e)
  have hp := hg P.arity_pos X _ x hx
  have hzero : sh 0 = T.shift i := by
    change joinedShift T S (P.vertex 0) = T.shift i
    rw [P.vertex_zero]
    exact blockLabels_left _ _ _
  have hlast : sh (Fin.last P.arity) = S.shift j := by
    change joinedShift T S (P.vertex (Fin.last P.arity)) = S.shift j
    rw [P.vertex_last]
    exact blockLabels_right _ _ _
  have hq : (∑ a, q a) = ((P.arity - 1 : ℕ) : ZMod 2) + p := sum_crossParities i j P p
  rw [sum_degrees, hq, hzero, hlast,
    Nat.cast_sub (Nat.succ_le_of_lt P.arity_pos), Nat.cast_one] at hp
  have he : (P.arity : ZMod 2) - 1 + p + S.shift j - T.shift i + (d - P.arity) =
      p + (d - 1) + S.shift j - T.shift i := by abel
  rw [he] at hp
  have hinput (a b) : joinedMatrix T S f a b =
      Q.ι _ _ (joinedCochains T S f a b) :=
    (congrFun (congrFun (joinedCochains_inclusion T S f) a) b).symm
  have h₀ : φ (X 0) = φ (T.label i) := congrArg φ (by
    change joinedLabel T S (P.vertex 0) = T.label i
    rw [P.vertex_zero]
    exact blockLabels_left _ _ _)
  have h₁ : φ (X (Fin.last _)) = φ (S.label j) := congrArg φ (by
    change joinedLabel T S (P.vertex (Fin.last _)) = S.label j
    rw [P.vertex_last]
    exact blockLabels_right _ _ _)
  change Q'.π _ _ (g.extend X (fun a ↦ joinedMatrix T S f (P.left a) (P.right a))) ∈ _
  have hcochains : (fun a ↦ joinedMatrix T S f (P.left a) (P.right a)) =
      fun a : Fin P.arity ↦ Q.ι (X a.castSucc) (X a.succ) (x a) :=
    funext fun a ↦ hinput _ _
  rw [hcochains, g.extend_included X x]
  exact project_mem h₀ h₁ hp

/-- The mixed-block differential has degree one in the shifted Hom grading. -/
theorem matrixHomDifferential_grade (T S : C.OneSidedTwistedComplex) (p : ZMod 2)
    (f : HomCochains T S) (hf : f ∈ homPiece T S p) :
    matrixHomDifferential T S f ∈ homPiece T S (p + 1) := by
  simp only [homPiece, Submodule.mem_pi, Set.mem_univ, forall_const]
  intro i j
  exact mixedOperation_degree (φ := id) C.m 2 (fun _ ↦ C.respectsGrading _) T S p f hf i j

/-- The unary twisted functor formula is homogeneous of degree zero. -/
theorem mapHomLinear_grade (F : C.ParityFunctor D) (T S : C.OneSidedTwistedComplex)
    (p : ZMod 2) (f : HomCochains T S) (hf : f ∈ homPiece T S p) :
    mapHomLinear F T S f ∈ homPiece (map F T) (map F S) p := by
  simp only [homPiece, Submodule.mem_pi, Set.mem_univ, forall_const]
  intro i j
  change mixedOperation F.component T S f i j ∈
    (Q'.grading (F.obj (T.label i)) (F.obj (S.label j))).piece (p + S.shift j - T.shift i)
  simpa only [sub_self, add_zero] using
    mixedOperation_degree F.component 1 (fun hn ↦ F.degree hn) T S p f hf i j

end Grading

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
