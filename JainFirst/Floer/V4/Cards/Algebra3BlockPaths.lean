module

public import JainFirst.TwistedTransportCategory
import all JainFirst.TwistedUnits
import all JainFirst.TwistedTransport
import all JainFirst.TwistedTransportCategory
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedHigherReindex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity

/-!
# Path sums with arbitrary upper blocks

A path in a matrix of twisted complexes visits an increasing list of blocks. Holding
that list fixed identifies its contribution with the corresponding marked twisted
operation. Unlike the adjacent-block formula, the matrix here can have arbitrary
upper blocks; this is the regrouping needed for two-block unit corrections.
-/

public noncomputable section

open Finset TauCeti
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open HigherPath

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom

universe u v w

private theorem pathSum_sparse_embedding {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {l m : ℕ} (g : PathMap R l M N) (W : Fin l → Fin l → M)
    (e : Fin m ↪o Fin l) (i j : Fin m)
    (hz : ∀ a b, a ∉ Set.range e → b ∈ Set.range e → W a b = 0) :
    pathSum g W (e i) (e j) =
      pathSum (fun {_} v ↦ g (e ∘ v)) (fun a b ↦ W (e a) (e b)) i j := by
  let p (P : IncreasingPath (e i) (e j)) := ∀ a ∈ P.val, a ∈ Set.range e
  have hzero (P : IncreasingPath (e i) (e j)) (hp : ¬ p P) :
      evaluate g P.vertex W = 0 := by
    by_contra hn
    have hall (a : Fin (P.arity + 1)) : P.vertex a ∈ Set.range e := by
      induction a using Fin.reverseInduction with
      | last => rw [P.vertex_last]; exact Set.mem_range_self j
      | cast a ih =>
        by_contra ha
        apply hn
        exact (g P.vertex).map_coord_zero a (hz _ _ ha ih)
    apply hp
    intro a ha
    obtain ⟨b, hb⟩ := P.range_vertex.symm ▸
      (show a ∈ (P.val : Set (Fin l)) from ha)
    exact hb ▸ hall b
  rw [pathSum, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (s := (univ : Finset {P // ¬ p P}))
    (fun P _ ↦ hzero P.val P.prop), add_zero]
  symm
  refine Fintype.sum_equiv (pathInRangeEquiv e i j) _ _ fun P ↦ ?_
  exact evaluate_eq g (mapPath e P) _ (e.strictMono.comp P.vertex.strictMono)
    (mapPath_range e P) W

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}
  {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

private theorem components_operations_extend {r : ℕ} (X : Fin (r + 1) → O) :
    FunctorComponents.extend (Q := Q) (Q' := Q) (f := id) C.m X = C.m.extend X := rfl

private def blockTuple (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    {m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1))
    (e : Fin m) : HomCochains ((T ∘ c) e.castSucc) ((T ∘ c) e.succ) :=
  fun i j ↦ Q.π _ _ (W (vertex (c e.castSucc) i) (vertex (c e.succ) j))

private theorem blockEmbedding_label {m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1)) :
    pathLabel T ∘ blockEmbedding (len := sizes T) c = pathLabel (T ∘ c) := by
  funext a
  obtain ⟨⟨t, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (T ∘ c))).surjective a
  change pathLabel T (blockEmbedding c (vertex t i)) = pathLabel (T ∘ c) (vertex t i)
  rw [blockEmbedding_vertex, label_vertex, label_vertex]
  rfl

private def cutEmbedding {m : ℕ} (c : FunctorComponents.Cuts n m) :
    Fin (m + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono c.val c.prop.1

private theorem blockEmbedding_matrix
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex t i) (vertex t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    {m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1))
    (a b : Vertex (sizes (T ∘ c))) (hab : a < b)
    (hstep : (block b : ℕ) ≤ (block a : ℕ) + 1) :
    W (blockEmbedding c a) (blockEmbedding c b) =
      pathMatrix (T ∘ c) (blockTuple T W c) a b := by
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (T ∘ c))).surjective a
  obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes (T ∘ c))).surjective b
  change vertex s i < vertex t j at hab
  change (block (vertex t j) : ℕ) ≤ (block (vertex s i) : ℕ) + 1 at hstep
  change W (blockEmbedding c (vertex s i)) (blockEmbedding c (vertex t j)) =
    pathMatrix (T ∘ c) (blockTuple T W c) (vertex s i) (vertex t j)
  rw [block_vertex, block_vertex] at hstep
  rw [blockEmbedding_vertex, blockEmbedding_vertex]
  by_cases h : s = t
  · subst t
    rw [pathMatrix_diag]
    exact hd _ _ _
  · have hst : s < t := ((vertex_lt_vertex_iff s t i j).mp hab).resolve_right
      (fun hs ↦ h hs.1)
    obtain ⟨e, rfl⟩ : ∃ e : Fin m, s = e.castSucc :=
      ⟨⟨s.val, by have := t.isLt; omega⟩, Fin.ext rfl⟩
    have ht : t = e.succ := Fin.ext (by
      change e.val < t.val at hst
      change t.val ≤ e.val + 1 at hstep
      change t.val = e.val + 1
      omega)
    subst t
    rw [pathMatrix_mark]
    change W _ _ = Q.ι _ _ (Q.π _ _ (W _ _))
    have h := hi (vertex (c e.castSucc) i) (vertex (c e.succ) j)
    rw [label_vertex T (c e.castSucc) i, label_vertex T (c e.succ) j] at h
    exact h.symm

/-- A fixed list of visited blocks evaluates to the actual higher twisted operation.
The hypotheses only specify the diagonal twists and the ambient summands of the entries. -/
private theorem pathSum_fixed_blocks
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex t i) (vertex t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    {m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1))
    (i : Fin ((T ∘ c) 0).length) (j : Fin ((T ∘ c) (Fin.last m)).length) :
    Q.ι (((T ∘ c) 0).label i) (((T ∘ c) (Fin.last m)).label j)
        (multipleOperation (T ∘ c) (φ := id) C.m (blockTuple T W c) i j) =
      ∑ P : {P : IncreasingPath
          (vertex (len := sizes T) (c 0) i) (vertex (c (Fin.last m)) j) //
          support (len := sizes T) P = univ.image c},
        evaluate (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) P.val.vertex W := by
  refine (multipleOperation_included (T ∘ c) (φ := id) C.m
    (blockTuple T W c) i j).trans ?_
  have h := pathSum_blockEmbedding (K := K) (M := Q.ambient) (N := Q.ambient)
    (n := n) (m := m) (len := sizes T) c
    (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W
    (pathMatrix (T ∘ c) (blockTuple T W c))
    (blockEmbedding_matrix T W hd hi c)
    (fun a b hab ↦ pathMatrix_zero_of_skip (T ∘ c) (blockTuple T W c) a b hab)
    (a := vertex (len := sizes (T ∘ c)) 0 i)
    (b := vertex (len := sizes (T ∘ c)) (Fin.last m) j)
    (A := vertex (len := sizes T) (c 0) i)
    (B := vertex (len := sizes T) (c (Fin.last m)) j)
    (S := univ.image c)
    (block_vertex (len := sizes (T ∘ c)) 0 i)
    (block_vertex (len := sizes (T ∘ c)) (Fin.last m) j)
    (blockEmbedding_vertex (len := sizes T) c 0 i)
    (blockEmbedding_vertex (len := sizes T) c (Fin.last m) j) rfl
  simp only [← Function.comp_assoc] at h
  rw [blockEmbedding_label T c] at h
  simp only [components_operations_extend (C := C)]
  convert h using 1
  rfl

private def cutEntry (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    {m : ℕ} (c : FunctorComponents.Cuts n m)
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) : Q.ambient :=
  let e := cutEmbedding c
  let i' : Fin ((T ∘ e) 0).length := ⟨i.val, by
    change i.val < (T (c.val 0)).length
    rw [c.prop.2.1]
    exact i.isLt⟩
  let j' : Fin ((T ∘ e) (Fin.last m)).length := ⟨j.val, by
    change j.val < (T (c.val (Fin.last m))).length
    rw [c.prop.2.2]
    exact j.isLt⟩
  Q.ι _ _ (multipleOperation (T ∘ e) (φ := id) C.m (blockTuple T W e) i' j')

/-- Decomposing by the visited blocks evaluates an arbitrary matrix of twisted blocks.
No Maurer--Cartan or closedness condition is imposed on its upper entries. -/
private theorem pathSum_by_blocks
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex t i) (vertex t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    (hn : 0 < n) (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W
        (vertex 0 i) (vertex (Fin.last n) j) =
      ∑ k : Fin n, ∑ c : FunctorComponents.Cuts n (k.val + 1), cutEntry T W c i j := by
  rw [pathSum]
  rw [sum_paths_by_cuts (len := sizes T) (block_vertex 0 i)
    (block_vertex (Fin.last n) j) hn]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  dsimp only [cutEntry]
  simp only [id_eq]
  have h := pathSum_fixed_blocks (C := C) T W hd hi (cutEmbedding c)
    ⟨i.val, by change i.val < (T (c.val 0)).length; rw [c.prop.2.1]; exact i.isLt⟩
    ⟨j.val, by
      change j.val < (T (c.val (Fin.last (k.val + 1)))).length
      rw [c.prop.2.2]
      exact j.isLt⟩
  have hl : vertex (len := sizes T) (cutEmbedding c 0)
      ⟨i.val, by change i.val < (T (c.val 0)).length; rw [c.prop.2.1]; exact i.isLt⟩ =
      vertex 0 i := by
    apply vertex_congr c.prop.2.1 rfl
  have hr : vertex (len := sizes T) (cutEmbedding c (Fin.last (k.val + 1)))
      ⟨j.val, by
        change j.val < (T (c.val (Fin.last (k.val + 1)))).length
        rw [c.prop.2.2]
        exact j.isLt⟩ = vertex (Fin.last n) j := by
    apply vertex_congr c.prop.2.2 rfl
  rw [hl, hr] at h
  exact h.symm

private def directCut : FunctorComponents.Cuts 2 1 :=
  ⟨![0, 2], by
    rw [Fin.strictMono_iff_lt_succ]
    intro e
    obtain rfl := Fin.fin_one_eq_zero e
    decide, rfl, rfl⟩

private def fullCut : FunctorComponents.Cuts 2 2 := ⟨id, strictMono_id, rfl, rfl⟩

private def lastPair : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![1, 2] (by decide)

private theorem multipleOperation_one_family (T : Fin 2 → C.OneSidedTwistedComplex)
    (x : ∀ e : Fin 1, HomCochains (T e.castSucc) (T e.succ)) :
    multipleOperation T (φ := id) C.m x = homDifferential (T 0) (T 1) (x 0) := by
  obtain ⟨A, B, rfl⟩ : ∃ A B, T = ![A, B] :=
    ⟨T 0, T 1, by funext i; fin_cases i <;> rfl⟩
  rw [multipleOperation_one]
  exact LinearMap.congr_fun (homDifferential_eq_matrix _ _).symm (x 0)

private theorem multipleOperation_two_family (T : Fin 3 → C.OneSidedTwistedComplex)
    (x : ∀ e : Fin 2, HomCochains (T e.castSucc) (T e.succ)) :
    multipleOperation T (φ := id) C.m x =
      (twistedCategory C).m.comp (T 0) (T 1) (T 2) (x 0) (x 1) := by
  obtain ⟨A, B, D, rfl⟩ : ∃ A B D, T = ![A, B, D] :=
    ⟨T 0, T 1, T 2, by funext i; fin_cases i <;> rfl⟩
  rw [twisted_comp_eq]
  congr 1
  funext e
  fin_cases e <;> rfl

/-- For three twisted blocks, only the direct unary term and the binary term contribute. -/
private theorem pathSum_three_blocks (T : Fin 3 → C.OneSidedTwistedComplex)
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex t i) (vertex t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    (i : Fin (T 0).length) (j : Fin (T 2).length) :
    pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W (vertex 0 i) (vertex 2 j) =
      cutEntry T W directCut i j + cutEntry T W fullCut i j := by
  change pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W
    (vertex 0 i) (vertex (Fin.last 2) j) = _
  rw [pathSum_by_blocks (C := C) T W hd hi (by decide) i j, Fin.sum_univ_two]
  congr 1
  · apply Fintype.sum_eq_single directCut
    intro c hc
    exact (hc (cuts_one_unique c directCut)).elim
  · apply Fintype.sum_eq_single fullCut
    intro c hc
    exact (hc (Subtype.ext (cuts_two_unique c))).elim

private theorem pathSum_three_blocks_eq (T : Fin 3 → C.OneSidedTwistedComplex)
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex t i) (vertex t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    (i : Fin (T 0).length) (j : Fin (T 2).length) :
    pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W (vertex 0 i) (vertex 2 j) =
      Q.ι ((T 0).label i) ((T 2).label j)
        (homDifferential (T 0) (T 2)
          (fun a b ↦ Q.π _ _ (W (vertex 0 a) (vertex 2 b))) i j +
        (twistedCategory C).m.comp (T 0) (T 1) (T 2)
          (fun a b ↦ Q.π _ _ (W (vertex 0 a) (vertex 1 b)))
          (fun a b ↦ Q.π _ _ (W (vertex 1 a) (vertex 2 b))) i j) := by
  rw [pathSum_three_blocks T W hd hi, map_add]
  congr 1
  · dsimp only [cutEntry]
    rw [multipleOperation_one_family (C := C)]
    rfl
  · dsimp only [cutEntry]
    rw [multipleOperation_two_family (C := C)]
    rfl

private theorem pathSum_last_two_blocks (T : Fin 3 → C.OneSidedTwistedComplex)
    (W : Vertex (sizes T) → Vertex (sizes T) → Q.ambient)
    (hd : ∀ t i j, W (vertex (len := sizes T) t i) (vertex (len := sizes T) t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j))
    (hi : ∀ a b, Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (W a b)) = W a b)
    (i : Fin (T 1).length) (j : Fin (T 2).length) :
    pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W
        (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j) =
      Q.ι ((T 1).label i) ((T 2).label j)
        (homDifferential (T 1) (T 2)
          (fun a b ↦ Q.π _ _ (W (vertex (len := sizes T) 1 a)
            (vertex (len := sizes T) 2 b))) i j) := by
  have hs (P : IncreasingPath (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j)) :
      support (len := sizes T) P = ({1, 2} : Finset (Fin 3)) := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      have hl := block_monotone (len := sizes T) (mem_Icc.mp (P.prop.1 ha)).1
      rw [block_vertex (len := sizes T) 1 i] at hl
      change 1 ≤ (block (len := sizes T) a).val at hl
      have hb : (block (len := sizes T) a).val = 1 ∨ (block (len := sizes T) a).val = 2 := by
        have := (block (len := sizes T) a).isLt
        omega
      rcases hb with hb | hb
      · exact mem_insert.mpr (.inl (Fin.ext hb))
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (Fin.ext hb)))
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_image.mpr ⟨vertex (len := sizes T) 1 i, P.prop.2.1,
          block_vertex (len := sizes T) 1 i⟩
      · obtain rfl := mem_singleton.mp ht
        exact mem_image.mpr ⟨vertex (len := sizes T) 2 j, P.prop.2.2.1,
          block_vertex (len := sizes T) 2 j⟩
  have h := pathSum_fixed_blocks T W hd hi lastPair i j
  have him : univ.image lastPair = ({1, 2} : Finset (Fin 3)) := by decide
  rw [him] at h
  have he : pathSum (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) W
      (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j) =
      ∑ P : {P : IncreasingPath (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j) //
          support (len := sizes T) P = ({1, 2} : Finset (Fin 3))},
        evaluate (fun {_} v ↦ C.m.extend (pathLabel T ∘ v)) P.val.vertex W := by
    rw [pathSum, ← Fintype.sum_subtype_add_sum_subtype
      (fun P : IncreasingPath (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j) ↦
        support (len := sizes T) P = ({1, 2} : Finset (Fin 3)))]
    rw [Finset.sum_eq_zero (s := (univ : Finset
      {P : IncreasingPath (vertex (len := sizes T) 1 i) (vertex (len := sizes T) 2 j) //
        ¬ support (len := sizes T) P = ({1, 2} : Finset (Fin 3))}))
      (fun P _ ↦ (P.prop (hs P.val)).elim), add_zero]
  rw [multipleOperation_one_family (C := C)] at h
  rw [he]
  convert h.symm using 1 <;> rfl

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
