module

public import JainFirst.TwistedHigherReindex
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums

/-!
# Equations on the joined matrices of marked inputs

The first variation of the joined matrix is zero for the original operations. For a
functor it agrees with evaluating the target operations on the joined image matrix.
Maurer–Cartan removes inner intervals with no marked input.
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
  {D : AInfinityCategory Q'} {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

/-- Evaluate the original component on the joined matrix between any two summands.
The twisting entries are diagonal blocks and the varying inputs are adjacent blocks. -/
def joinedOperationEntry {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (a b : Vertex (fun t ↦ (T t).length)) : Q'.ambient :=
  pathSum (fun {_} v ↦ g.extend (pathLabel T ∘ v)) (pathMatrix T x) a b

private def singleBlock (t : Fin (n + 1)) : Fin (T t).length ↪o Vertex (sizes T) :=
  OrderEmbedding.ofStrictMono (vertex (len := sizes T) t) <| by
    intro i j h
    exact (vertex_lt_vertex_iff (len := sizes T) t t i j).mpr (Or.inr ⟨rfl, h⟩)

private theorem singleBlock_convex (t : Fin (n + 1)) (i j : Fin (T t).length)
    (a : Vertex (sizes T)) (ha : a ∈ Icc (singleBlock T t i) (singleBlock T t j)) :
    ∃ k, singleBlock T t k = a := by
  have hlo := block_monotone (len := sizes T) (mem_Icc.mp ha).1
  have hhi := block_monotone (len := sizes T) (mem_Icc.mp ha).2
  change block (vertex (len := sizes T) t i) ≤ block a at hlo
  change block a ≤ block (vertex (len := sizes T) t j) at hhi
  rw [block_vertex] at hlo hhi
  have h := hhi.antisymm hlo
  obtain ⟨⟨s, k⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes T)).surjective a
  change block (vertex (len := sizes T) s k) = t at h
  rw [block_vertex] at h
  subst s
  exact ⟨k, rfl⟩

private theorem joinedOperationEntry_diagonal {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ) (x : ∀ e, Inputs T e)
    (t : Fin (n + 1)) (i j : Fin (T t).length) :
    joinedOperationEntry T g x (vertex t i) (vertex t j) =
      pathSum (fun {_} v ↦ g.extend ((T t).label ∘ v)) (includeMatrix (T t).δ) i j := by
  change pathSum (fun {_} v ↦ g.extend (pathLabel T ∘ v)) (pathMatrix T x)
    (singleBlock T t i) (singleBlock T t j) = _
  rw [pathSum_on_embedding _ _ (singleBlock T t) i j (singleBlock_convex T t i j)]
  have hlabels : pathLabel T ∘ singleBlock T t = (T t).label :=
    funext (label_vertex T t)
  have hmatrix :
      (fun a b ↦ pathMatrix T x (singleBlock T t a) (singleBlock T t b)) =
        includeMatrix (T t).δ :=
    funext fun a ↦ funext fun b ↦ pathMatrix_diag T x t a b
  simp only [← Function.comp_assoc, hlabels, hmatrix]

private theorem joinedOperationEntry_zero_of_same_block (x : ∀ e, Inputs T e)
    (a b : Vertex (sizes T)) (h : block a = block b) :
    joinedOperationEntry T (φ := id) C.m x a b = 0 := by
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes T)).surjective a
  obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes T)).surjective b
  change block (vertex (len := sizes T) s i) = block (vertex (len := sizes T) t j) at h
  rw [block_vertex, block_vertex] at h
  subst t
  change joinedOperationEntry T (φ := id) C.m x (vertex s i) (vertex s j) = 0
  rw [joinedOperationEntry_diagonal]
  exact (pathSum_maurerCartan C (T s).label (T s).δ (T s).triangular i j).trans
    (by rw [(T s).equation, map_zero])

/-- Evaluate an outer path with a single edge replaced by the original operation
summed along the paths between that edge's endpoints. -/
def joinedInsertionTerm {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    {a b : Vertex (fun t ↦ (T t).length)} (P : IncreasingPath a b) (e : Fin P.arity) : Q'.ambient :=
  atEdge (g.extend (pathLabel T ∘ P.vertex)) e
    (fun k ↦ pathMatrix T x (P.left k) (P.right k))
    (joinedOperationEntry T (φ := id) C.m x (P.left e) (P.right e))

/-- The joined matrix version of the source insertion sum. -/
def joinedInsertionSum {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (a b : Vertex (fun t ↦ (T t).length)) : Q'.ambient :=
  ∑ P : IncreasingPath a b, ∑ e : Fin P.arity, joinedInsertionTerm T g x P e

/-- The joined matrix Stasheff sum vanishes for any tuple of marked cochains. -/
theorem joinedInsertionSum_stasheff (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (a b : Vertex (fun t ↦ (T t).length)) :
    joinedInsertionSum T (φ := id) C.m x a b = 0 := by
  let δ (u v : Vertex (sizes T)) := Q.π (pathLabel T u) (pathLabel T v) (pathMatrix T x u v)
  have hδ : includeMatrix δ = pathMatrix T x :=
    funext fun u ↦ funext fun v ↦ pathMatrix_included T x u v
  have ht : ∀ u v, v ≤ u → δ u v = 0 := by
    intro u v h
    change Q.π _ _ (pathMatrix T x u v) = 0
    rw [pathMatrix_triangular T x u v h, map_zero]
  have h := maurerCartan_firstVariation_eq_zero C (pathLabel T) δ ht a b
  change (∑ P : IncreasingPath a b, ∑ e : Fin P.arity,
    atEdge (operationOnPath C.m (pathLabel T) P.vertex) e
      (fun k ↦ includeMatrix δ (P.left k) (P.right k))
      (includeMatrix (maurerCartan C (pathLabel T) δ) (P.left e) (P.right e))) = 0 at h
  have hm (u v : Vertex (sizes T)) :
      includeMatrix δ u v = pathMatrix T x u v := congrFun (congrFun hδ u) v
  have hc (u v : Vertex (sizes T)) :
      includeMatrix (maurerCartan C (pathLabel T) δ) u v =
        joinedOperationEntry T (φ := id) C.m x u v :=
    (pathSum_maurerCartan C (pathLabel T) δ ht u v).symm.trans <|
      congrArg (fun z ↦ pathSum (operationOnPath C.m (pathLabel T)) z u v) hδ
  simp_rw [hm, hc] at h
  exact h

/-- The value of the target operation on one path through the joined interval images. -/
def joinedTargetTerm (F : C.ParityFunctor D)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    {a b : Vertex (fun t ↦ (T t).length)} (P : IncreasingPath a b) : Q'.ambient :=
  evaluate (operationOnPath D.m (F.obj ∘ pathLabel T)) P.vertex
    (joinedOperationEntry T F.component x)

/-- The target expression obtained by evaluating the target operation on the joined
matrix of all interval images. -/
def joinedTargetSum (F : C.ParityFunctor D)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (a b : Vertex (fun t ↦ (T t).length)) : Q'.ambient :=
  ∑ P : IncreasingPath a b, joinedTargetTerm T F x P

/-- The joined target expression groups by the partition of marked inputs into
consecutive nonempty blocks. -/
theorem joinedTargetSum_by_cuts (F : C.ParityFunctor D)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    {a b : Vertex (fun t ↦ (T t).length)}
    (ha : block a = 0) (hb : block b = Fin.last n) (hn : 0 < n) :
    joinedTargetSum T F x a b =
      ∑ k : Fin n, ∑ c : FunctorComponents.Cuts n (k.val + 1),
        ∑ P : {P : IncreasingPath a b //
            support (len := fun t ↦ (T t).length) P = univ.image c.val},
          joinedTargetTerm T F x P.val :=
  sum_paths_by_cuts ha hb hn (joinedTargetTerm T F x)

/-- The joined matrix functor equation holds for any tuple of marked cochains. -/
theorem joinedInsertionSum_eq_target (F : C.ParityFunctor D)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    (a b : Vertex (fun t ↦ (T t).length)) :
    joinedInsertionSum T F.component x a b = joinedTargetSum T F x a b := by
  let δ (u v : Vertex (sizes T)) := Q.π (pathLabel T u) (pathLabel T v) (pathMatrix T x u v)
  have hδ : includeMatrix δ = pathMatrix T x :=
    funext fun u ↦ funext fun v ↦ pathMatrix_included T x u v
  have h := functor_pathSum_eq F (pathLabel T) δ a b
  rw [hδ] at h
  exact h.symm

/-- The joined insertion sum groups by the positive interval of marked inputs
consumed by the inner operation. -/
theorem joinedInsertionSum_by_blocks {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ))
    {a b : Vertex (fun t ↦ (T t).length)} (ha : block a = 0) (hb : block b = Fin.last n) :
    joinedInsertionSum T g x a b =
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        if hpq : p < q then
          ∑ P : {P : IncreasingPath a b //
              support (len := fun t ↦ (T t).length) P = univ \ Ioo p q},
            joinedInsertionTerm T g x P.val (collapsedEdge P.val ha hb p q hpq P.prop)
        else 0 := by
  refine sum_marked_paths_by_blocks ha hb (joinedInsertionTerm T g x) ?_ ?_
  · intro P e he
    unfold joinedInsertionTerm
    rw [joinedOperationEntry_zero_of_same_block T x _ _ he, map_zero]
  · intro P e k hke hk
    unfold joinedInsertionTerm atEdge
    rw [MultilinearMap.toLinearMap_apply]
    apply (g.extend _).map_coord_zero k
    rw [Function.update_of_ne hke, pathMatrix_zero_of_skip T x _ _ hk]

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
