module

public import JainFirst.TwistedHigherJoinedEquations
import all JainFirst.TwistedHigherJoinedEquations
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.CurvedAInfinity

/-!
# Restricting the higher path formula to intervals

Paths with endpoints in an interval of blocks only use those blocks. Restricting to the
interval before evaluating the path sum selects precisely the corresponding subtuple.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open HigherPath

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

private def entryAt (U V : C.OneSidedTwistedComplex) (f : HomCochains U V)
    (i j : ℕ) : Q.ambient :=
  if hi : i < U.length then
    if hj : j < V.length then
      Q.ι (U.label ⟨i, hi⟩) (V.label ⟨j, hj⟩) (f ⟨i, hi⟩ ⟨j, hj⟩)
    else 0
  else 0

private theorem entryAt_fin (U V : C.OneSidedTwistedComplex) (f : HomCochains U V)
    (i : Fin U.length) (j : Fin V.length) :
    entryAt U V f i j = Q.ι (U.label i) (V.label j) (f i j) := by
  rw [entryAt, dite_eq_left i.isLt, dite_eq_left j.isLt]

private def innerOrder (d : AInfinityBlock n) :
    Fin (d.length + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (d.innerPath id) (inner_strictMono d strictMono_id)

private theorem innerOrder_castSucc (d : AInfinityBlock n) (k : Fin d.length) :
    innerOrder d k.castSucc = (d.inputIndex (.inr (.inl k))).castSucc :=
  congrArg Prod.fst (d.inner_edge id k)

private theorem innerOrder_succ (d : AInfinityBlock n) (k : Fin d.length) :
    innerOrder d k.succ = (d.inputIndex (.inr (.inl k))).succ :=
  congrArg Prod.snd (d.inner_edge id k)

private theorem innerOrder_first (d : AInfinityBlock n) : innerOrder d 0 = blockFirst d :=
  Fin.ext (Nat.add_zero _)

private theorem innerOrder_last (d : AInfinityBlock n) :
    innerOrder d (Fin.last d.length) = blockLast d :=
  Fin.ext rfl

private theorem innerOrder_range (d : AInfinityBlock n) :
    Set.range (innerOrder d) = Set.Icc (blockFirst d) (blockLast d) := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨innerOrder_first d ▸ (innerOrder d).monotone (Fin.zero_le s),
      innerOrder_last d ▸ (innerOrder d).monotone (Fin.le_last s)⟩
  · rintro ⟨hl, hr⟩
    have hl' : d.start ≤ (t : ℕ) := hl
    have hr' : (t : ℕ) ≤ d.start + d.length := hr
    refine ⟨⟨t.val - d.start, by omega⟩, Fin.ext ?_⟩
    change d.start + (t.val - d.start) = t.val
    omega

private theorem pathLabel_blockEmbedding {m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1)) :
    pathLabel T ∘ blockEmbedding (len := sizes T) c = pathLabel (T ∘ c) := by
  funext v
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (T ∘ c))).surjective v
  change pathLabel T (blockEmbedding c (vertex s i)) = pathLabel (T ∘ c) (vertex s i)
  rw [blockEmbedding_vertex, label_vertex, label_vertex]
  rfl

private theorem pathMatrix_neighbor_entryAt (x : ∀ e, Inputs T e)
    (s t : Fin (n + 1)) (i : Fin (T s).length) (j : Fin (T t).length)
    (k : Fin n) (hs : s = k.castSucc) (ht : t = k.succ) :
    pathMatrix T x (vertex s i) (vertex t j) =
      entryAt (T k.castSucc) (T k.succ) (x k) i.val j.val := by
  subst s
  subst t
  rw [pathMatrix_mark, entryAt_fin]

private theorem interval_matrix_apply (d : AInfinityBlock n) (x : ∀ e, Inputs T e)
    (u v : Vertex (sizes (d.innerPath T))) :
    pathMatrix T x (blockEmbedding (len := sizes T) (innerOrder d) u)
        (blockEmbedding (len := sizes T) (innerOrder d) v) =
      pathMatrix (d.innerPath T) (d.innerTuple T x) u v := by
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (d.innerPath T))).surjective u
  obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (d.innerPath T))).surjective v
  change pathMatrix T x (blockEmbedding (innerOrder d) (vertex s i))
      (blockEmbedding (innerOrder d) (vertex t j)) = _
  rw [blockEmbedding_vertex, blockEmbedding_vertex]
  change pathMatrix T x (vertex (innerOrder d s) i) (vertex (innerOrder d t) j) =
    pathMatrix (d.innerPath T) (d.innerTuple T x) (vertex s i) (vertex t j)
  rcases lt_trichotomy t s with h | he | h
  · rw [pathMatrix_reverse, pathMatrix_reverse]
    · rwa [block_vertex, block_vertex]
    · rw [block_vertex, block_vertex]
      exact (innerOrder d).strictMono h
  · subst t
    rw [pathMatrix_diag, pathMatrix_diag]
    rfl
  · by_cases hstep : (t : ℕ) = (s : ℕ) + 1
    · have hmark (k : Fin d.length) (hs : s = k.castSucc) (ht : t = k.succ) :
          pathMatrix T x (vertex (innerOrder d s) i) (vertex (innerOrder d t) j) =
            pathMatrix (d.innerPath T) (d.innerTuple T x) (vertex s i) (vertex t j) := by
        subst s
        subst t
        let l := d.inputIndex (.inr (.inl k))
        have hl := pathMatrix_neighbor_entryAt T x (innerOrder d k.castSucc)
          (innerOrder d k.succ) i j l (innerOrder_castSucc d k) (innerOrder_succ d k)
        have hm := congrFun (d.map_innerTuple T
          (fun U V f ↦ entryAt U V f i.val j.val) x) k
        change entryAt _ _ (d.innerTuple T x k) i.val j.val =
          d.innerInputs (fun a ↦ entryAt _ _ (x a) i.val j.val) k at hm
        rw [AInfinityBlock.innerInputs_eq] at hm
        exact hl.trans (hm.symm.trans
          ((entryAt_fin _ _ (d.innerTuple T x k) i j).trans
            (pathMatrix_mark (d.innerPath T) (d.innerTuple T x) k i j).symm))
      let k : Fin d.length := ⟨s.val, h.trans_le (Fin.le_last t)⟩
      exact hmark k (Fin.ext rfl) (Fin.ext hstep)
    · have hgt : (s : ℕ) + 1 < t := by
        change (s : ℕ) < t at h
        omega
      have hd : (innerOrder d s : ℕ) + 1 < innerOrder d t := by
        change d.start + s.val + 1 < d.start + t.val
        omega
      rw [pathMatrix_zero_of_skip T x _ _, pathMatrix_zero_of_skip (d.innerPath T) _ _ _]
      · simpa only [block_vertex] using hgt
      · simpa only [block_vertex] using hd

private theorem innerEmbedding_convex (d : AInfinityBlock n)
    (u v : Vertex (sizes (d.innerPath T))) (z : Vertex (sizes T))
    (hz : z ∈ Icc (blockEmbedding (len := sizes T) (innerOrder d) u)
      (blockEmbedding (len := sizes T) (innerOrder d) v)) :
    ∃ w, blockEmbedding (len := sizes T) (innerOrder d) w = z := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hz
  have ha := block_monotone h₁
  have hb := block_monotone h₂
  rw [block_blockEmbedding] at ha hb
  apply (mem_range_blockEmbedding (innerOrder d) z).mpr
  rw [innerOrder_range]
  have hl := (innerOrder d).monotone (Fin.zero_le (block (len := sizes (d.innerPath T)) u))
  have hr := (innerOrder d).monotone (Fin.le_last (block (len := sizes (d.innerPath T)) v))
  rw [innerOrder_first d] at hl
  rw [innerOrder_last d] at hr
  exact ⟨hl.trans ha, hb.trans hr⟩

/-- A joined matrix entry between the ends of an interval evaluates the twisted
component on exactly that interval's subtuple. -/
theorem joinedOperationEntry_interval {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ) (d : AInfinityBlock n)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (i : Fin (d.innerPath T 0).length) (j : Fin (d.innerPath T (Fin.last d.length)).length) :
    joinedOperationEntry T g x (vertex (d.innerPath id 0) i)
        (vertex (d.innerPath id (Fin.last d.length)) j) =
      Q'.ι (φ ((d.innerPath T 0).label i)) (φ ((d.innerPath T (Fin.last d.length)).label j))
        (multipleOperation (d.innerPath T) g (d.innerTuple T x) i j) := by
  let Y := d.innerPath T
  let e : Vertex (sizes Y) ↪o Vertex (sizes T) :=
    blockEmbedding (len := sizes T) (innerOrder d)
  let a : Vertex (sizes Y) := vertex 0 i
  let b : Vertex (sizes Y) := vertex (Fin.last d.length) j
  let f : PathMap K (∑ t, sizes T t) Q.ambient Q'.ambient :=
    fun {_} v ↦ g.extend (pathLabel T ∘ v)
  let f' : PathMap K (∑ t, sizes Y t) Q.ambient Q'.ambient :=
    fun {_} v ↦ g.extend (pathLabel Y ∘ v)
  let z := pathMatrix T x
  let z' := pathMatrix Y (d.innerTuple T x)
  have h₁ : pathSum f z (e a) (e b) =
      pathSum (fun {_} v ↦ f (e ∘ v)) (fun u v ↦ z (e u) (e v)) a b :=
    pathSum_on_embedding f z e a b (innerEmbedding_convex T d a b)
  have h₂ : pathSum (fun {_} v ↦ f (e ∘ v)) (fun u v ↦ z (e u) (e v)) a b =
      pathSum f' z' a b := by
    unfold pathSum
    refine sum_congr rfl fun P _ ↦ ?_
    change g.extend (pathLabel T ∘ e ∘ P.vertex) _ = g.extend (pathLabel Y ∘ P.vertex) _
    have hl : pathLabel T ∘ e = pathLabel Y := pathLabel_blockEmbedding T (innerOrder d)
    rw [← Function.comp_assoc, hl]
    congr 1
    funext k
    exact interval_matrix_apply T d x (P.left k) (P.right k)
  have ha : e a = vertex (d.innerPath id 0) i :=
    blockEmbedding_vertex (len := sizes T) (innerOrder d) 0 i
  have hb : e b = vertex (d.innerPath id (Fin.last d.length)) j :=
    blockEmbedding_vertex (len := sizes T) (innerOrder d) (Fin.last d.length) j
  calc
    _ = pathSum f z (e a) (e b) := congrArg₂ (pathSum f z) ha.symm hb.symm
    _ = pathSum f' z' a b := h₁.trans h₂
    _ = _ := (multipleOperation_included Y g (d.innerTuple T x) i j).symm

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
