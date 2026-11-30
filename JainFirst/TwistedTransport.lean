module

public import JainFirst.TwistedHigherIntervals
public import JainFirst.TwistedHigherOperations
import all JainFirst.TwistedHigherIntervals
import all JainFirst.TwistedHigherJoinedEquations
import all JainFirst.TwistedHigherReindex
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedHigherOperations
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor

/-!
# Transport of joined path sums to the outer evaluations

Paths in a concatenated list of summands that visit exactly a chosen increasing list of
blocks correspond to consecutive paths in the shorter list. Collapsing an interval of blocks
of the joined matrix therefore evaluates the outer twisted component on the tuple obtained by
`AInfinityBlock.replaceTuple`, and grouping by cuts evaluates the outer target operation on
the joined image matrix.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open IncreasingPath

namespace HigherPath

universe w₀

variable {K : Type w₀} [CommRing K] {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {n m : ℕ} {len : Fin (n + 1) → ℕ}

/-- Two concatenated vertices agree when their blocks and positions agree. -/
theorem vertex_congr {t t' : Fin (n + 1)} (h : t = t') {i : Fin (len t)} {i' : Fin (len t')}
    (hi : (i : ℕ) = i') : vertex (len := len) t i = vertex t' i' := by
  subst h
  rw [Fin.ext hi]

/-- A path sum over a selected increasing list of blocks is the sum over the paths of the
whole list that visit exactly those blocks, provided the two matrices agree on the steps
that stay in a block or advance to the next selected block, and the selected matrix
vanishes on skipping steps. -/
private theorem pathSum_blockEmbedding (c : Fin (m + 1) ↪o Fin (n + 1))
    (f : ∀ {k : ℕ}, (Fin (k + 1) → Vertex len) →
      MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ M) N)
    (W : Vertex len → Vertex len → M) (Z : Vertex (len ∘ c) → Vertex (len ∘ c) → M)
    (hZ : ∀ u v, u < v →
      (block (len := len ∘ c) v : ℕ) ≤ (block (len := len ∘ c) u : ℕ) + 1 →
        W (blockEmbedding c u) (blockEmbedding c v) = Z u v)
    (hskip : ∀ u v,
      (block (len := len ∘ c) u : ℕ) + 1 < block (len := len ∘ c) v → Z u v = 0)
    {a b : Vertex (len ∘ c)} (ha : block a = 0) (hb : block b = Fin.last m)
    {A B : Vertex len} (hA : blockEmbedding c a = A) (hB : blockEmbedding c b = B)
    {S : Finset (Fin (n + 1))} (hS : univ.image c = S) :
    pathSum (fun {_} v ↦ f (blockEmbedding c ∘ v)) Z a b =
      ∑ P : {P : IncreasingPath A B // support P = S}, evaluate f P.val.vertex W := by
  subst hA hB hS
  unfold pathSum
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun P : IncreasingPath a b ↦ Consecutive (len := len ∘ c) P)]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun P _ ↦ ?_)).trans ?_
  · obtain ⟨P, hP⟩ := P
    unfold Consecutive at hP
    push Not at hP
    obtain ⟨e, he⟩ := hP
    exact (f _).map_coord_zero e (hskip _ _ he)
  · refine Fintype.sum_equiv (consecutivePathEquiv c a b ha hb) _ _ fun P ↦ ?_
    change evaluate (fun {_} v ↦ f (blockEmbedding c ∘ v)) P.val.vertex Z =
      evaluate f (mapPath (blockEmbedding c) P.val).vertex W
    rw [← evaluate_eq f (mapPath (blockEmbedding c) P.val) (blockEmbedding c ∘ P.val.vertex)
      ((blockEmbedding c).strictMono.comp P.val.vertex.strictMono)
      (mapPath_range _ P.val) W]
    unfold evaluate
    congr 1
    funext e
    exact (hZ _ _ (P.val.left_lt_right e) (P.prop e)).symm

/-- Pairs of block indices `p < q` are the positive-length blocks, indexed by length and
start. -/
private theorem sum_lt_pairs {M : Type*} [AddCommMonoid M] (H : Fin (n + 1) → Fin (n + 1) → M) :
    (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), if p < q then H p q else 0) =
      ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        H (blockFirst (⟨s.succ, p⟩ : AInfinityBlock n))
          (blockLast (⟨s.succ, p⟩ : AInfinityBlock n)) := by
  rw [← Fintype.sum_prod_type' (f := fun p q ↦ if p < q then H p q else 0),
    ← Fintype.sum_subtype_add_sum_subtype (fun t : Fin (n + 1) × Fin (n + 1) ↦ t.1 < t.2)]
  rw [Finset.sum_eq_zero (s := (univ : Finset {t : Fin (n + 1) × Fin (n + 1) // ¬ t.1 < t.2}))
    (fun t _ ↦ ite_eq_right t.prop), add_zero]
  rw [← Fintype.sum_sigma']
  symm
  let e (b : Σ s : Fin n, Fin (n - (s.succ : ℕ) + 1)) :
      {t : Fin (n + 1) × Fin (n + 1) // t.1 < t.2} :=
    ⟨(blockFirst (⟨b.1.succ, b.2⟩ : AInfinityBlock n),
      blockLast (⟨b.1.succ, b.2⟩ : AInfinityBlock n)),
      firstVertex_lt_lastVertex _ b.1.succ_pos⟩
  refine Fintype.sum_bijective e ⟨?_, ?_⟩ _ _ fun b ↦ ?_
  · rintro ⟨s, p⟩ ⟨s', p'⟩ h
    have h₁ : (p : ℕ) = p' :=
      congrArg (fun t : {t : Fin (n + 1) × Fin (n + 1) // t.1 < t.2} ↦ (t.val.1 : ℕ)) h
    have h₂ : (p : ℕ) + ((s : ℕ) + 1) = p' + ((s' : ℕ) + 1) :=
      congrArg (fun t : {t : Fin (n + 1) × Fin (n + 1) // t.1 < t.2} ↦ (t.val.2 : ℕ)) h
    have hs : s = s' := Fin.ext (by omega)
    subst hs
    have hp : p = p' := Fin.ext h₁
    subst hp
    rfl
  · rintro ⟨⟨p, q⟩, hpq⟩
    have hpq' : (p : ℕ) < q := hpq
    have hq := q.isLt
    refine ⟨⟨⟨(q : ℕ) - p - 1, by omega⟩, ⟨p, by simp; omega⟩⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Fin.ext rfl
    · apply Fin.ext
      change (p : ℕ) + ((q : ℕ) - p - 1 + 1) = q
      omega
  · exact (ite_eq_left (e b).prop).symm

end HigherPath

open HigherPath

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

section Transport

/-- Transport a typed element between two equal pairs of endpoints. -/
private def castHom {α : Type*} {H : α → α → Type*} {A B A' B' : α} (hA : A = A')
    (hB : B = B') (z : H A B) : H A' B' :=
  cast (by rw [hA, hB]) z

private theorem map_castHom {α : Type*} {H : α → α → Type*} {R : Type*}
    (f : ∀ A B, H A B → R) {A B A' B' : α} (hA : A = A') (hB : B = B') (z : H A B) :
    f A' B' (castHom hA hB z) = f A B z := by
  subst hA hB
  rfl

end Transport

/-- Read an entry of a matrix of images of Hom modules in the ambient module, using natural
number indices and zero outside the matrix. -/
private def entryOf (φ : O → O') (U V : C.OneSidedTwistedComplex)
    (w : ∀ i : Fin U.length, ∀ j : Fin V.length, Q'.hom (φ (U.label i)) (φ (V.label j)))
    (i j : ℕ) : Q'.ambient :=
  if hi : i < U.length then
    if hj : j < V.length then
      Q'.ι (φ (U.label ⟨i, hi⟩)) (φ (V.label ⟨j, hj⟩)) (w ⟨i, hi⟩ ⟨j, hj⟩)
    else 0
  else 0

private theorem entryOf_fin (φ : O → O') (U V : C.OneSidedTwistedComplex)
    (w : ∀ i : Fin U.length, ∀ j : Fin V.length, Q'.hom (φ (U.label i)) (φ (V.label j)))
    (i : Fin U.length) (j : Fin V.length) :
    entryOf φ U V w i j = Q'.ι (φ (U.label i)) (φ (V.label j)) (w i j) := by
  rw [entryOf, dite_eq_left i.isLt, dite_eq_left j.isLt]

/-- The joined matrix with the entries between two blocks replaced by the original operation
summed along the paths between them. -/
private def collapsedMatrix (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (p q : Fin (n + 1)) (a b : Vertex (fun t ↦ (T t).length)) : Q.ambient :=
  if block a = p ∧ block b = q then joinedOperationEntry T (φ := id) C.m x a b
  else pathMatrix T x a b

private theorem joinedInsertionTerm_collapsed {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    {a b : Vertex (fun t ↦ (T t).length)} (ha : block a = 0) (hb : block b = Fin.last n)
    (p q : Fin (n + 1)) (hpq : p < q) (P : IncreasingPath a b)
    (hP : support (len := fun t ↦ (T t).length) P = univ \ Ioo p q) :
    joinedInsertionTerm T g x P (collapsedEdge P ha hb p q hpq hP) =
      evaluate (fun {_} v ↦ g.extend (pathLabel T ∘ v)) P.vertex (collapsedMatrix T x p q) := by
  have hu := existsUnique_collapsed_edge P ha hb p q hpq hP
  have he : block (P.left (collapsedEdge P ha hb p q hpq hP)) = p ∧
      block (P.right (collapsedEdge P ha hb p q hpq hP)) = q := hu.exists.choose_spec
  unfold joinedInsertionTerm atEdge evaluate
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext k
  by_cases hk : k = collapsedEdge P ha hb p q hpq hP
  · rw [hk, Function.update_self]
    exact (ite_eq_left he).symm
  · rw [Function.update_of_ne hk]
    exact (ite_eq_right fun h ↦ hk (hu.unique h he)).symm

/-- The complementary list of blocks after collapsing a positive-length interval. -/
private def outerOrder (d : AInfinityBlock n) (hd : 0 < d.length) :
    Fin (d.outerArity + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (d.outerPath id) (outer_strictMono d hd strictMono_id)

omit [CharP K 2] in
private theorem outerOrder_val (d : AInfinityBlock n) (hd : 0 < d.length)
    (i : Fin (d.outerArity + 1)) :
    (outerOrder d hd i : ℕ) =
      if (i : ℕ) ≤ d.start then (i : ℕ) else (i : ℕ) + d.length - 1 :=
  rfl

private theorem outerOrder_zero (d : AInfinityBlock n) (hd : 0 < d.length) :
    outerOrder d hd 0 = 0 :=
  Fin.ext (by rw [outerOrder_val]; simp)

private theorem outerOrder_last (d : AInfinityBlock n) (hd : 0 < d.length) :
    outerOrder d hd (Fin.last _) = Fin.last n := by
  apply Fin.ext
  rw [outerOrder_val]
  have h := d.arity
  simp only [Fin.val_last, AInfinityBlock.outerArity] at h ⊢
  split_ifs <;> omega

private theorem image_outerOrder (d : AInfinityBlock n) (hd : 0 < d.length) :
    univ.image (outerOrder d hd) = univ \ Ioo (blockFirst d) (blockLast d) := by
  have har := d.arity
  ext t
  simp only [mem_image, mem_univ, true_and, mem_sdiff, mem_Ioo, not_and, not_lt]
  constructor
  · rintro ⟨i, rfl⟩ h₁
    rw [Fin.lt_def] at h₁
    rw [Fin.le_def]
    change d.start < (outerOrder d hd i : ℕ) at h₁
    change d.start + d.length ≤ (outerOrder d hd i : ℕ)
    rw [outerOrder_val] at h₁ ⊢
    split_ifs at h₁ ⊢ <;> omega
  · intro h
    have ht := t.isLt
    by_cases hle : (t : ℕ) ≤ d.start
    · refine ⟨⟨t, by unfold AInfinityBlock.outerArity; omega⟩, Fin.ext ?_⟩
      rw [outerOrder_val]
      simp [hle]
    · have h₁ : blockFirst d < t := by rw [Fin.lt_def]; change d.start < (t : ℕ); omega
      have h₂ := h h₁
      rw [Fin.le_def] at h₂
      change d.start + d.length ≤ (t : ℕ) at h₂
      refine ⟨⟨(t : ℕ) - d.length + 1, by unfold AInfinityBlock.outerArity; omega⟩,
        Fin.ext ?_⟩
      rw [outerOrder_val]
      simp only
      rw [ite_eq_right (by omega)]
      omega

/-- The value of the original operations on the inner interval of a block. -/
private abbrev innerValue (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) :
    HomCochains (d.innerPath T 0) (d.innerPath T (Fin.last d.length)) :=
  multipleOperation (d.innerPath T) (φ := id) C.m (d.innerTuple T x)

/-- On steps staying in a block or advancing to the next block, the collapsed joined matrix
restricted to the outer blocks is the matrix of the replaced tuple. -/
private theorem collapsed_outer (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) (hd : 0 < d.length)
    (u v : Vertex (fun t ↦ (d.outerPath T t).length)) (huv : u < v)
    (hstep : (block v : ℕ) ≤ (block u : ℕ) + 1) :
    collapsedMatrix T x (blockFirst d) (blockLast d)
        (blockEmbedding (len := fun t ↦ (T t).length) (outerOrder d hd) u)
        (blockEmbedding (len := fun t ↦ (T t).length) (outerOrder d hd) v) =
      pathMatrix (d.outerPath T) (d.replaceTuple T x (innerValue T x d)) u v := by
  have har := d.arity
  obtain ⟨⟨s, i⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun t ↦ (d.outerPath T t).length)).surjective u
  obtain ⟨⟨t, j⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun t ↦ (d.outerPath T t).length)).surjective v
  change vertex (len := fun t ↦ (d.outerPath T t).length) s i <
    vertex (len := fun t ↦ (d.outerPath T t).length) t j at huv
  change (block (vertex (len := fun t ↦ (d.outerPath T t).length) t j) : ℕ) ≤
    (block (vertex (len := fun t ↦ (d.outerPath T t).length) s i) : ℕ) + 1 at hstep
  have hst : s ≤ t := by simpa only [block_vertex] using block_monotone huv.le
  rw [block_vertex, block_vertex] at hstep
  change collapsedMatrix T x _ _
      (blockEmbedding (len := fun t ↦ (T t).length) (outerOrder d hd) (vertex s i))
      (blockEmbedding (len := fun t ↦ (T t).length) (outerOrder d hd) (vertex t j)) =
    pathMatrix (d.outerPath T) _ (vertex s i) (vertex t j)
  rw [blockEmbedding_vertex, blockEmbedding_vertex]
  have hlt : blockFirst d < blockLast d := firstVertex_lt_lastVertex d hd
  have hb₁ := block_vertex (len := fun t ↦ (T t).length) (outerOrder d hd s) i
  have hb₂ := block_vertex (len := fun t ↦ (T t).length) (outerOrder d hd t) j
  rw [Fin.le_def] at hst
  rcases (show t = s ∨ (t : ℕ) = s + 1 by
      rcases Nat.lt_or_ge (s : ℕ) t with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (Fin.ext (by omega))) with rfl | hts
  · rw [collapsedMatrix, ite_eq_right (by
      rw [hb₁, hb₂]
      exact fun h ↦ hlt.ne (h.1.symm.trans h.2)), pathMatrix_diag, pathMatrix_diag]
    rfl
  · let k : Fin d.outerArity := ⟨s, by have := t.isLt; omega⟩
    have hs : s = k.castSucc := Fin.ext rfl
    have ht : t = k.succ := Fin.ext hts
    rw [pathMatrix_neighbor_entryAt (d.outerPath T) _ s t i j k hs ht]
    have hm := congrFun (d.map_replaceTuple T (fun U V f ↦ entryAt U V f i.val j.val) x
      (innerValue T x d)) k
    beta_reduce at hm
    rw [hm, AInfinityBlock.replaceInputs]
    have hsv : (s : ℕ) = k := rfl
    have hcs := outerOrder_val d hd s
    have hct := outerOrder_val d hd t
    by_cases hk₁ : (k : ℕ) < d.start
    · rw [dite_eq_left hk₁]
      rw [ite_eq_left (by omega : (s : ℕ) ≤ d.start)] at hcs
      rw [ite_eq_left (by omega : (t : ℕ) ≤ d.start)] at hct
      let l : Fin n := ⟨k, by omega⟩
      rw [collapsedMatrix, ite_eq_right (by
        rw [hb₁, hb₂]
        intro h
        have h' := congrArg Fin.val h.1
        change (outerOrder d hd s : ℕ) = d.start at h'
        omega)]
      exact pathMatrix_neighbor_entryAt T x _ _ i j l (Fin.ext (by
        change (outerOrder d hd s : ℕ) = k
        omega)) (Fin.ext (by
        change (outerOrder d hd t : ℕ) = k + 1
        omega))
    · by_cases hk₂ : (k : ℕ) = d.start
      · rw [dite_eq_right hk₁, dite_eq_left hk₂]
        rw [ite_eq_left (by omega : (s : ℕ) ≤ d.start)] at hcs
        rw [ite_eq_right (by omega : ¬ (t : ℕ) ≤ d.start)] at hct
        have h₀ : d.innerPath id 0 = outerOrder d hd s := Fin.ext (by
          change d.start + 0 = (outerOrder d hd s : ℕ)
          omega)
        have h₁ : d.innerPath id (Fin.last d.length) = outerOrder d hd t := Fin.ext (by
          change d.start + d.length = (outerOrder d hd t : ℕ)
          omega)
        rw [collapsedMatrix, ite_eq_left (by
          rw [hb₁, hb₂]
          exact ⟨h₀.symm.trans (Fin.ext rfl), h₁.symm.trans (Fin.ext rfl)⟩)]
        let i' : Fin (d.innerPath T 0).length :=
          ⟨i, by
            rw [show d.innerPath T 0 = T (outerOrder d hd s) from congrArg T h₀]
            exact i.isLt⟩
        let j' : Fin (d.innerPath T (Fin.last d.length)).length :=
          ⟨j, by
            rw [show d.innerPath T (Fin.last d.length) = T (outerOrder d hd t) from
              congrArg T h₁]
            exact j.isLt⟩
        rw [vertex_congr (len := fun t ↦ (T t).length) h₀.symm (i' := i') rfl,
          vertex_congr (len := fun t ↦ (T t).length) h₁.symm (i' := j') rfl]
        exact (joinedOperationEntry_interval T (φ := id) C.m d x i' j').trans
          (entryAt_fin _ _ (innerValue T x d) i' j').symm
      · rw [dite_eq_right hk₁, dite_eq_right hk₂]
        rw [ite_eq_right (by omega : ¬ (s : ℕ) ≤ d.start)] at hcs
        rw [ite_eq_right (by omega : ¬ (t : ℕ) ≤ d.start)] at hct
        have hk := k.isLt
        unfold AInfinityBlock.outerArity at hk
        let l : Fin n := ⟨k + d.length - 1, by omega⟩
        rw [collapsedMatrix, ite_eq_right (by
          rw [hb₁, hb₂]
          intro h
          have h' := congrArg Fin.val h.1
          change (outerOrder d hd s : ℕ) = d.start at h'
          omega)]
        exact pathMatrix_neighbor_entryAt T x _ _ i j l (Fin.ext (by
          change (outerOrder d hd s : ℕ) = k + d.length - 1
          omega)) (Fin.ext (by
          change (outerOrder d hd t : ℕ) = k + d.length - 1 + 1
          omega))

/-- An entry of the outer component evaluated on the tuple in which a block is replaced by
the value of the original operations on its inner interval. -/
private def outerEntry {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) (d : AInfinityBlock n)
    (i j : ℕ) : Q'.ambient :=
  entryOf φ (d.outerPath T 0) (d.outerPath T (Fin.last d.outerArity))
    (multipleOperation (d.outerPath T) g (d.replaceTuple T x (innerValue T x d))) i j

/-- An entry of the outer twisted component on the replaced tuple is the sum of the
collapsed joined matrix over the paths that skip exactly the interior of the block. -/
private theorem sourceEntry {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (d : AInfinityBlock n) (hd : 0 < d.length)
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    outerEntry T g x d i j =
      ∑ P : {P : IncreasingPath (vertex (len := fun t ↦ (T t).length) 0 i)
            (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) //
          support P = univ \ Ioo (blockFirst d) (blockLast d)},
        evaluate (fun {_} v ↦ g.extend (pathLabel T ∘ v)) P.val.vertex
          (collapsedMatrix T x (blockFirst d) (blockLast d)) := by
  have h₀ := outerOrder_zero d hd
  have hl := outerOrder_last d hd
  let i' : Fin (d.outerPath T 0).length :=
    ⟨i, by rw [show d.outerPath T 0 = T 0 from congrArg T h₀]; exact i.isLt⟩
  let j' : Fin (d.outerPath T (Fin.last d.outerArity)).length :=
    ⟨j, by
      rw [show d.outerPath T (Fin.last d.outerArity) = T (Fin.last n) from congrArg T hl]
      exact j.isLt⟩
  change entryOf φ (d.outerPath T 0) (d.outerPath T (Fin.last d.outerArity))
    (multipleOperation (d.outerPath T) g (d.replaceTuple T x (innerValue T x d)))
    (i' : ℕ) (j' : ℕ) = _
  rw [entryOf_fin, multipleOperation_included]
  have hlabel : pathLabel (d.outerPath T) =
      pathLabel T ∘ blockEmbedding (len := fun t ↦ (T t).length) (outerOrder d hd) :=
    (pathLabel_blockEmbedding T (outerOrder d hd)).symm
  rw [hlabel]
  exact pathSum_blockEmbedding (outerOrder d hd) (fun {_} v ↦ g.extend (pathLabel T ∘ v))
    (collapsedMatrix T x (blockFirst d) (blockLast d))
    (pathMatrix (d.outerPath T) (d.replaceTuple T x (innerValue T x d)))
    (fun u v huv h ↦ collapsed_outer T x d hd u v huv h)
    (fun u v h ↦ pathMatrix_zero_of_skip (d.outerPath T) _ u v h)
    (block_vertex _ _) (block_vertex _ _)
    ((blockEmbedding_vertex _ _ _).trans (vertex_congr h₀ rfl))
    ((blockEmbedding_vertex _ _ _).trans (vertex_congr hl rfl))
    (image_outerOrder d hd)

/-- The joined insertion sum between the ends of the list is the sum, over all positive-length
blocks, of the corresponding entries of the outer component on the replaced tuple. -/
private theorem joinedInsertionSum_eq_entries {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    joinedInsertionSum T g x (vertex (len := fun t ↦ (T t).length) 0 i)
        (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) =
      ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        outerEntry T g x ⟨s.succ, p⟩ i j := by
  rw [joinedInsertionSum_by_blocks T g x (block_vertex _ _) (block_vertex _ _)]
  calc
    _ = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        if p < q then
          ∑ P : {P : IncreasingPath (vertex (len := fun t ↦ (T t).length) 0 i)
              (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) //
              support P = univ \ Ioo p q},
            evaluate (fun {_} v ↦ g.extend (pathLabel T ∘ v)) P.val.vertex
              (collapsedMatrix T x p q)
        else 0 := by
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
      by_cases hpq : p < q
      · rw [dite_eq_left hpq, ite_eq_left hpq]
        exact sum_congr rfl fun P _ ↦
          joinedInsertionTerm_collapsed T g x _ _ p q hpq P.val P.prop
      · rw [dite_eq_right hpq, ite_eq_right hpq]
    _ = _ := by
      rw [sum_lt_pairs]
      exact sum_congr rfl fun s _ ↦ sum_congr rfl fun p _ ↦
        (sourceEntry T g x ⟨s.succ, p⟩ s.succ_pos i j).symm

section Target

variable {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

/-- The increasing list of blocks selected by a cut. -/
private def cutOrder {k : ℕ} (c : FunctorComponents.Cuts n k) : Fin (k + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono c.val c.prop.1

private theorem cutInner_first {k : ℕ} (c : FunctorComponents.Cuts n k) (e : Fin k) :
    (FunctorComponents.block c e).innerPath T 0 = T (c.val e.castSucc) :=
  congrArg T ((innerOrder_first _).trans (cutBlock_first c e))

private theorem cutInner_last {k : ℕ} (c : FunctorComponents.Cuts n k) (e : Fin k) :
    (FunctorComponents.block c e).innerPath T (Fin.last _) = T (c.val e.succ) :=
  congrArg T ((innerOrder_last _).trans (cutBlock_last c e))

/-- The images of the inner intervals of a cut under the twisted functor components, viewed
as cochains between the consecutive selected blocks. -/
private def cutTuple (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) {k : ℕ}
    (c : FunctorComponents.Cuts n k) (e : Fin k) :
    HomCochains (map F (T (c.val e.castSucc))) (map F (T (c.val e.succ))) :=
  castHom (H := fun U V : C.OneSidedTwistedComplex ↦ HomCochains (map F U) (map F V))
    (cutInner_first T c e) (cutInner_last T c e)
    (multipleOperation ((FunctorComponents.block c e).innerPath T) F.component
      ((FunctorComponents.block c e).innerTuple T x))

/-- On steps staying in a block or advancing to the next selected block, the joined image
matrix restricted to the selected blocks is the matrix of the cut tuple. -/
private theorem cut_outer (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) {k : ℕ}
    (c : FunctorComponents.Cuts n (k + 1))
    (u v : Vertex (fun t ↦ ((map F ∘ T ∘ c.val) t).length)) (huv : u < v)
    (hstep : (block v : ℕ) ≤ (block u : ℕ) + 1) :
    joinedOperationEntry T F.component x
        (blockEmbedding (len := fun t ↦ (T t).length) (cutOrder c) u)
        (blockEmbedding (len := fun t ↦ (T t).length) (cutOrder c) v) =
      pathMatrix (map F ∘ T ∘ c.val) (cutTuple T F x c) u v := by
  obtain ⟨⟨s, i⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun t ↦ ((map F ∘ T ∘ c.val) t).length)).surjective u
  obtain ⟨⟨t, j⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun t ↦ ((map F ∘ T ∘ c.val) t).length)).surjective v
  change vertex (len := fun t ↦ ((map F ∘ T ∘ c.val) t).length) s i <
    vertex (len := fun t ↦ ((map F ∘ T ∘ c.val) t).length) t j at huv
  change (block (vertex (len := fun t ↦ ((map F ∘ T ∘ c.val) t).length) t j) : ℕ) ≤
    (block (vertex (len := fun t ↦ ((map F ∘ T ∘ c.val) t).length) s i) : ℕ) + 1 at hstep
  have hst : s ≤ t := by simpa only [block_vertex] using block_monotone huv.le
  rw [block_vertex, block_vertex] at hstep
  change joinedOperationEntry T F.component x
      (blockEmbedding (len := fun t ↦ (T t).length) (cutOrder c) (vertex s i))
      (blockEmbedding (len := fun t ↦ (T t).length) (cutOrder c) (vertex t j)) =
    pathMatrix (map F ∘ T ∘ c.val) _ (vertex s i) (vertex t j)
  rw [blockEmbedding_vertex, blockEmbedding_vertex]
  rw [Fin.le_def] at hst
  rcases (show t = s ∨ (t : ℕ) = s + 1 by
      rcases Nat.lt_or_ge (s : ℕ) t with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (Fin.ext (by omega))) with rfl | hts
  · rw [joinedOperationEntry_diagonal, pathMatrix_diag]
    exact pathSum_mapTwisting F _ i j
  · let k' : Fin (k + 1) := ⟨s, by have := t.isLt; omega⟩
    have hs : s = k'.castSucc := Fin.ext rfl
    have ht : t = k'.succ := Fin.ext hts
    rw [pathMatrix_neighbor_entryAt (map F ∘ T ∘ c.val) _ s t i j k' hs ht]
    let d := FunctorComponents.block c k'
    have h₀ : d.innerPath id 0 = cutOrder c s :=
      (innerOrder_first d).trans ((cutBlock_first c k').trans (congrArg c.val hs.symm))
    have h₁ : d.innerPath id (Fin.last d.length) = cutOrder c t :=
      (innerOrder_last d).trans ((cutBlock_last c k').trans (congrArg c.val ht.symm))
    let i' : Fin (d.innerPath T 0).length :=
      ⟨i, by rw [show d.innerPath T 0 = T (cutOrder c s) from congrArg T h₀]; exact i.isLt⟩
    let j' : Fin (d.innerPath T (Fin.last d.length)).length :=
      ⟨j, by
        rw [show d.innerPath T (Fin.last d.length) = T (cutOrder c t) from congrArg T h₁]
        exact j.isLt⟩
    have hv₀ : vertex (len := fun t ↦ (T t).length) (cutOrder c s) i =
        vertex (d.innerPath id 0) i' := vertex_congr h₀.symm rfl
    have hv₁ : vertex (len := fun t ↦ (T t).length) (cutOrder c t) j =
        vertex (d.innerPath id (Fin.last d.length)) j' := vertex_congr h₁.symm rfl
    refine (congrArg₂ (joinedOperationEntry T F.component x) hv₀ hv₁).trans ?_
    refine (joinedOperationEntry_interval T F.component d x i' j').trans ?_
    refine (entryAt_fin (map F (d.innerPath T 0)) (map F (d.innerPath T (Fin.last d.length)))
      (multipleOperation (d.innerPath T) F.component (d.innerTuple T x)) i' j').symm.trans ?_
    exact (map_castHom (H := fun U V : C.OneSidedTwistedComplex ↦ HomCochains (map F U) (map F V))
      (fun U V w ↦ entryAt (map F U) (map F V) w i.val j.val)
      (cutInner_first T c k') (cutInner_last T c k') _).symm

/-- An entry of the target operation on a cut tuple is the sum of the joined target terms over
the paths visiting exactly the selected blocks. -/
private theorem targetEntry (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) {k : ℕ}
    (c : FunctorComponents.Cuts n (k + 1))
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    entryOf id ((map F ∘ T ∘ c.val) 0) ((map F ∘ T ∘ c.val) (Fin.last (k + 1)))
        (multipleOperation (map F ∘ T ∘ c.val) (φ := id) D.m (cutTuple T F x c)) i j =
      ∑ P : {P : IncreasingPath (vertex (len := fun t ↦ (T t).length) 0 i)
            (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) //
          support P = univ.image c.val}, joinedTargetTerm T F x P.val := by
  have h₀ : cutOrder c 0 = 0 := c.prop.2.1
  have hl : cutOrder c (Fin.last _) = Fin.last n := c.prop.2.2
  let i' : Fin ((map F ∘ T ∘ c.val) 0).length :=
    ⟨i, by rw [show (map F ∘ T ∘ c.val) 0 = map F (T 0) from congrArg (map F ∘ T) h₀]
           exact i.isLt⟩
  let j' : Fin ((map F ∘ T ∘ c.val) (Fin.last (k + 1))).length :=
    ⟨j, by
      rw [show (map F ∘ T ∘ c.val) (Fin.last (k + 1)) = map F (T (Fin.last n)) from
        congrArg (map F ∘ T) hl]
      exact j.isLt⟩
  change entryOf id ((map F ∘ T ∘ c.val) 0) ((map F ∘ T ∘ c.val) (Fin.last (k + 1)))
    (multipleOperation (map F ∘ T ∘ c.val) (φ := id) D.m (cutTuple T F x c))
    (i' : ℕ) (j' : ℕ) = _
  rw [entryOf_fin, multipleOperation_included]
  have hlabel : pathLabel (map F ∘ T ∘ c.val) =
      F.obj ∘ pathLabel T ∘ blockEmbedding (len := fun t ↦ (T t).length) (cutOrder c) := by
    rw [pathLabel_blockEmbedding T (cutOrder c)]
    rfl
  rw [hlabel]
  exact pathSum_blockEmbedding (cutOrder c)
    (fun {_} v ↦ D.m.extend ((F.obj ∘ pathLabel T) ∘ v))
    (joinedOperationEntry T F.component x)
    (pathMatrix (map F ∘ T ∘ c.val) (cutTuple T F x c))
    (fun u v huv h ↦ cut_outer T F x c u v huv h)
    (fun u v h ↦ pathMatrix_zero_of_skip (map F ∘ T ∘ c.val) _ u v h)
    (block_vertex _ _) (block_vertex _ _)
    ((blockEmbedding_vertex _ _ _).trans (vertex_congr h₀ rfl))
    ((blockEmbedding_vertex _ _ _).trans (vertex_congr hl rfl))
    rfl

/-- The joined target sum between the ends of the list is the sum over cuts of the entries of
the target operation on the cut tuples. -/
private theorem joinedTargetSum_eq_entries
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) (hn : 0 < n)
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    joinedTargetSum T F x (vertex (len := fun t ↦ (T t).length) 0 i)
        (vertex (len := fun t ↦ (T t).length) (Fin.last n) j) =
      ∑ k : Fin n, ∑ c : FunctorComponents.Cuts n (k.val + 1),
        entryOf id ((map F ∘ T ∘ c.val) 0) ((map F ∘ T ∘ c.val) (Fin.last (k.val + 1)))
          (multipleOperation (map F ∘ T ∘ c.val) (φ := id) D.m (cutTuple T F x c)) i j := by
  rw [joinedTargetSum_by_cuts T F x (block_vertex _ _) (block_vertex _ _) hn]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun c _ ↦ (targetEntry T F x c i j).symm

end Target

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
