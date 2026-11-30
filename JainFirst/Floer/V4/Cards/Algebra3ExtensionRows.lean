module

public import JainFirst.Floer.V4.Cards.Algebra3BlockPaths
public import JainFirst.TwistedComplexCones
import all JainFirst.Floer.V4.Cards.Algebra3BlockPaths
import all JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexHom
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedTransportCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity

/-!
# The source-block differential of an extension

For an actual extension of `T` by `S`, the twisted Hom differential has diagonal
blocks the two original Hom differentials. Its off-diagonal block is composition
with the closed odd extension edge, using the actual twisted binary operation.
-/

public noncomputable section

open Finset TauCeti
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open HigherPath

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom extension

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}
  (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
  (hf : f ∈ homPiece T S 1) (hc : homDifferential T S f = 0)
  (A : C.OneSidedTwistedComplex)

/-- The rows indexed by the first block of an extension. -/
def extensionRowLeft (x : HomCochains (extension T S f hf hc) A) : HomCochains T A :=
  fun i j ↦ Q.π _ _ (Q.ι _ _ (x (leftBlock T.length S.length i) j))

/-- The rows indexed by the second block of an extension. -/
def extensionRowRight (x : HomCochains (extension T S f hf hc) A) : HomCochains S A :=
  fun i j ↦ Q.π _ _ (Q.ι _ _ (x (rightBlock T.length S.length i) j))

private theorem ι_extensionRowLeft (x : HomCochains (extension T S f hf hc) A)
    (i : Fin T.length) (j : Fin A.length) :
    Q.ι (T.label i) (A.label j) (extensionRowLeft T S f hf hc A x i j) =
      Q.ι _ _ (x (leftBlock T.length S.length i) j) := by
  apply reinclude_at_objects
  · exact blockLabels_left T.label S.label i
  · rfl

private theorem ι_extensionRowRight (x : HomCochains (extension T S f hf hc) A)
    (i : Fin S.length) (j : Fin A.length) :
    Q.ι (S.label i) (A.label j) (extensionRowRight T S f hf hc A x i j) =
      Q.ι _ _ (x (rightBlock T.length S.length i) j) := by
  apply reinclude_at_objects
  · exact blockLabels_right T.label S.label i
  · rfl

private def tripleOrder (B D A : C.OneSidedTwistedComplex) :
    Vertex (sizes (![B, D, A] : Fin 3 → C.OneSidedTwistedComplex)) ≃o
      Fin (B.length + D.length + A.length) :=
  Fin.castOrderIso (by rw [Fin.sum_univ_three]; rfl)

private theorem tripleOrder_zero (i : Fin T.length) :
    tripleOrder T S A (vertex (len := sizes ![T, S, A]) 0 i) =
      leftBlock (T.length + S.length) A.length (leftBlock T.length S.length i) := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := sizes ![T, S, A]) ⟨0, i⟩ : ℕ) = i
  rw [finSigmaFinEquiv_apply]
  simp

private theorem tripleOrder_one (i : Fin S.length) :
    tripleOrder T S A (vertex (len := sizes ![T, S, A]) 1 i) =
      leftBlock (T.length + S.length) A.length (rightBlock T.length S.length i) := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := sizes ![T, S, A]) ⟨1, i⟩ : ℕ) = T.length + i
  rw [finSigmaFinEquiv_apply]
  simp
  rfl

private theorem tripleOrder_two (i : Fin A.length) :
    tripleOrder T S A (vertex (len := sizes ![T, S, A]) 2 i) =
      rightBlock (T.length + S.length) A.length i := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := sizes ![T, S, A]) ⟨2, i⟩ : ℕ) = T.length + S.length + i
  rw [finSigmaFinEquiv_apply]
  simp
  rfl

private theorem rowTripleLabel :
    joinedLabel (extension T S f hf hc) A ∘ tripleOrder T S A =
      pathLabel (![T, S, A] : Fin 3 → C.OneSidedTwistedComplex) := by
  funext a
  obtain ⟨⟨t, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes ![T, S, A])).surjective a
  change joinedLabel (extension T S f hf hc) A (tripleOrder T S A
    (vertex (len := sizes ![T, S, A]) t i)) =
    pathLabel (![T, S, A] : Fin 3 → C.OneSidedTwistedComplex) (vertex (len := sizes ![T, S, A]) t i)
  fin_cases t
  · dsimp only [sizes] at i ⊢
    erw [tripleOrder_zero T S A i, label_vertex, joinedLabel, blockLabels_left]
    exact blockLabels_left T.label S.label i
  · dsimp only [sizes] at i ⊢
    erw [tripleOrder_one T S A i, label_vertex, joinedLabel, blockLabels_left]
    exact blockLabels_right T.label S.label i
  · dsimp only [sizes] at i ⊢
    erw [tripleOrder_two T S A i, label_vertex, joinedLabel, blockLabels_right]
    rfl

private theorem rowTripleComponent {r : ℕ}
    (v : Fin (r + 1) → Vertex (sizes ![T, S, A])) :
    joinedComponent (φ := id) C.m (extension T S f hf hc) A
        ((tripleOrder T S A).toOrderEmbedding ∘ v) =
      C.m.extend (pathLabel ![T, S, A] ∘ v) := by
  change FunctorComponents.extend (Q := Q) (Q' := Q) (f := id) C.m
    ((joinedLabel (extension T S f hf hc) A ∘ tripleOrder T S A) ∘ v) = _
  exact (congrArg (fun label : Vertex (sizes ![T, S, A]) → O ↦
    FunctorComponents.extend (Q := Q) (Q' := Q) (f := id) C.m (label ∘ v))
      (rowTripleLabel T S f hf hc A)).trans (components_operations_extend (C := C) _)

private def rowTripleMatrix (x : HomCochains (extension T S f hf hc) A)
    (a b : Vertex (sizes (![T, S, A] : Fin 3 → C.OneSidedTwistedComplex))) : Q.ambient :=
  joinedMatrix (extension T S f hf hc) A x (tripleOrder T S A a) (tripleOrder T S A b)

private theorem rowTriple_pathSum (x : HomCochains (extension T S f hf hc) A)
    (a b : Vertex (sizes ![T, S, A])) :
    pathSum (fun {_} v ↦ joinedComponent (φ := id) C.m (extension T S f hf hc) A
        ((tripleOrder T S A).toOrderEmbedding ∘ v)) (rowTripleMatrix T S f hf hc A x) a b =
      pathSum (fun {_} v ↦ C.m.extend (pathLabel ![T, S, A] ∘ v))
        (rowTripleMatrix T S f hf hc A x) a b := by
  unfold pathSum
  apply sum_congr rfl
  intro P _
  unfold evaluate
  exact congrArg (fun m ↦ m (fun e ↦ rowTripleMatrix T S f hf hc A x (P.left e) (P.right e)))
    (rowTripleComponent T S f hf hc A P.vertex)

private theorem rowTripleMatrix_diagonal (x : HomCochains (extension T S f hf hc) A)
    (t : Fin 3) (i j : Fin ((![T, S, A] : Fin 3 → C.OneSidedTwistedComplex) t).length) :
    rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) t i) (vertex (len := sizes ![T, S, A]) t j) =
      Q.ι _ _ (((![T, S, A] : Fin 3 → C.OneSidedTwistedComplex) t).δ i j) := by
  unfold rowTripleMatrix
  fin_cases t
  · dsimp only [sizes] at i j ⊢
    erw [tripleOrder_zero T S A i, tripleOrder_zero T S A j, joinedMatrix, blocks_ll]
    change includeMatrix (joinedCochains T S f) (leftBlock _ _ i) (leftBlock _ _ j) = _
    rw [joinedCochains_inclusion, joinedMatrix, blocks_ll]
    rfl
  · dsimp only [sizes] at i j ⊢
    erw [tripleOrder_one T S A i, tripleOrder_one T S A j, joinedMatrix, blocks_ll]
    change includeMatrix (joinedCochains T S f) (rightBlock _ _ i) (rightBlock _ _ j) = _
    rw [joinedCochains_inclusion, joinedMatrix, blocks_rr]
    rfl
  · dsimp only [sizes] at i j ⊢
    erw [tripleOrder_two T S A i, tripleOrder_two T S A j, joinedMatrix, blocks_rr]
    rfl

private theorem rowTripleMatrix_included (x : HomCochains (extension T S f hf hc) A)
    (a b : Vertex (sizes (![T, S, A] : Fin 3 → C.OneSidedTwistedComplex))) :
    Q.ι (pathLabel ![T, S, A] a) (pathLabel ![T, S, A] b)
      (Q.π (pathLabel ![T, S, A] a) (pathLabel ![T, S, A] b)
        (rowTripleMatrix T S f hf hc A x a b)) = rowTripleMatrix T S f hf hc A x a b := by
  rw [← rowTripleLabel T S f hf hc A]
  exact congrFun (congrFun (joinedCochains_inclusion (extension T S f hf hc) A x)
    (tripleOrder T S A a)) (tripleOrder T S A b)

private theorem rowTripleMatrix_zero_one (x : HomCochains (extension T S f hf hc) A)
    (i : Fin T.length) (j : Fin S.length) :
    rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) 0 i) (vertex (len := sizes ![T, S, A]) 1 j) =
      Q.ι (T.label i) (S.label j) (f i j) := by
  unfold rowTripleMatrix
  rw [tripleOrder_zero, tripleOrder_one, joinedMatrix, blocks_ll]
  change includeMatrix (joinedCochains T S f) (leftBlock _ _ i) (rightBlock _ _ j) = _
  rw [joinedCochains_inclusion, joinedMatrix, blocks_lr]
  rfl

private theorem rowTripleMatrix_zero_two (x : HomCochains (extension T S f hf hc) A)
    (i : Fin T.length) (j : Fin A.length) :
    rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) 0 i) (vertex (len := sizes ![T, S, A]) 2 j) =
      Q.ι (T.label i) (A.label j) (extensionRowLeft T S f hf hc A x i j) := by
  unfold rowTripleMatrix
  rw [tripleOrder_zero, tripleOrder_two, joinedMatrix, blocks_lr]
  exact (ι_extensionRowLeft T S f hf hc A x i j).symm

private theorem rowTripleMatrix_one_two (x : HomCochains (extension T S f hf hc) A)
    (i : Fin S.length) (j : Fin A.length) :
    rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) 1 i) (vertex (len := sizes ![T, S, A]) 2 j) =
      Q.ι (S.label i) (A.label j) (extensionRowRight T S f hf hc A x i j) := by
  unfold rowTripleMatrix
  rw [tripleOrder_one, tripleOrder_two, joinedMatrix, blocks_lr]
  exact (ι_extensionRowRight T S f hf hc A x i j).symm

/-- The source off-diagonal differential is the actual twisted composition with the edge. -/
theorem extensionRowLeft_differential (x : HomCochains (extension T S f hf hc) A) :
    extensionRowLeft T S f hf hc A (homDifferential (extension T S f hf hc) A x) =
      homDifferential T A (extensionRowLeft T S f hf hc A x) +
        (twistedCategory C).m.comp T S A f (extensionRowRight T S f hf hc A x) := by
  funext i j
  apply Q.inclusion_injective (T.label i) (A.label j)
  erw [ι_extensionRowLeft, homDifferential_eq_matrix, matrixHomDifferential,
    mixedOperation_included (φ := id) C.m (extension T S f hf hc) A x
      (leftBlock T.length S.length i) j]
  have hp := pathSum_on_embedding (joinedComponent (φ := id) C.m
      (extension T S f hf hc) A) (joinedMatrix (extension T S f hf hc) A x)
    (tripleOrder T S A).toOrderEmbedding
      (vertex (len := sizes ![T, S, A]) 0 i) (vertex (len := sizes ![T, S, A]) 2 j)
    (fun a _ ↦ (tripleOrder T S A).surjective a)
  erw [tripleOrder_zero, tripleOrder_two] at hp
  refine hp.trans ?_
  change pathSum (fun {_} v ↦ joinedComponent (φ := id) C.m (extension T S f hf hc) A
      ((tripleOrder T S A).toOrderEmbedding ∘ v))
    (rowTripleMatrix T S f hf hc A x)
      (vertex (len := sizes ![T, S, A]) 0 i) (vertex (len := sizes ![T, S, A]) 2 j) = _
  refine (rowTriple_pathSum T S f hf hc A x _ _).trans ?_
  erw [pathSum_three_blocks_eq ![T, S, A] (rowTripleMatrix T S f hf hc A x)
    (rowTripleMatrix_diagonal T S f hf hc A x)
    (rowTripleMatrix_included T S f hf hc A x)]
  change Q.ι (T.label i) (A.label j)
    (homDifferential T A (fun a b ↦ Q.π _ _ (rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) 0 a) (vertex (len := sizes ![T, S, A]) 2 b))) i j +
      (twistedCategory C).m.comp T S A
        (fun a b ↦ Q.π _ _ (rowTripleMatrix T S f hf hc A x
          (vertex (len := sizes ![T, S, A]) 0 a) (vertex (len := sizes ![T, S, A]) 1 b)))
        (fun a b ↦ Q.π _ _ (rowTripleMatrix T S f hf hc A x
          (vertex (len := sizes ![T, S, A]) 1 a) (vertex (len := sizes ![T, S, A]) 2 b))) i j) = _
  simp only [rowTripleMatrix_zero_two, rowTripleMatrix_zero_one, rowTripleMatrix_one_two,
    Q.π_ι, Pi.add_apply]

/-- The second source block has its original twisted Hom differential. -/
theorem extensionRowRight_differential (x : HomCochains (extension T S f hf hc) A) :
    extensionRowRight T S f hf hc A (homDifferential (extension T S f hf hc) A x) =
      homDifferential S A (extensionRowRight T S f hf hc A x) := by
  funext i j
  apply Q.inclusion_injective (S.label i) (A.label j)
  erw [ι_extensionRowRight, homDifferential_eq_matrix, matrixHomDifferential,
    mixedOperation_included (φ := id) C.m (extension T S f hf hc) A x
      (rightBlock T.length S.length i) j]
  have hp := pathSum_on_embedding (joinedComponent (φ := id) C.m
      (extension T S f hf hc) A) (joinedMatrix (extension T S f hf hc) A x)
    (tripleOrder T S A).toOrderEmbedding
      (vertex (len := sizes ![T, S, A]) 1 i) (vertex (len := sizes ![T, S, A]) 2 j)
    (fun a _ ↦ (tripleOrder T S A).surjective a)
  erw [tripleOrder_one, tripleOrder_two] at hp
  refine hp.trans ?_
  change pathSum (fun {_} v ↦ joinedComponent (φ := id) C.m (extension T S f hf hc) A
      ((tripleOrder T S A).toOrderEmbedding ∘ v))
    (rowTripleMatrix T S f hf hc A x)
      (vertex (len := sizes ![T, S, A]) 1 i) (vertex (len := sizes ![T, S, A]) 2 j) = _
  refine (rowTriple_pathSum T S f hf hc A x _ _).trans ?_
  erw [pathSum_last_two_blocks ![T, S, A] (rowTripleMatrix T S f hf hc A x)
    (rowTripleMatrix_diagonal T S f hf hc A x)
    (rowTripleMatrix_included T S f hf hc A x)]
  change Q.ι (S.label i) (A.label j)
    (homDifferential S A (fun a b ↦ Q.π _ _ (rowTripleMatrix T S f hf hc A x
      (vertex (len := sizes ![T, S, A]) 1 a) (vertex (len := sizes ![T, S, A]) 2 b))) i j) = _
  simp only [rowTripleMatrix_one_two, Q.π_ι]

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
