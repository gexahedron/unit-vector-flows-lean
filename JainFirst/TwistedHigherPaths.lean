module

public import JainFirst.TwistedComplexShifts
public import JainFirst.TwistedComplexBlockPaths
public import TauCeti.Data.Fin.Basic
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths

/-!
# Marked paths for higher twisted operations

Concatenate the ordered summands of a list of twisted complexes. A path crosses each
successive block boundary once if its steps stay within a block or move to the next block.
The crossing edges are the variable inputs of a multilinear path evaluation.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace HigherPath

variable {n : ℕ} {len : Fin (n + 1) → ℕ}

/-- The vertices obtained by concatenating the ordered blocks of the given sizes. -/
abbrev Vertex (len : Fin (n + 1) → ℕ) := Fin (∑ i, len i)

/-- The vertex at a given position in one of the blocks. -/
def vertex (t : Fin (n + 1)) (i : Fin (len t)) : Vertex len :=
  finSigmaFinEquiv ⟨t, i⟩

/-- The block containing a vertex. -/
def block (a : Vertex len) : Fin (n + 1) :=
  (finSigmaFinEquiv.symm a).1

/-- The position of a vertex inside its block. -/
def position (a : Vertex len) : Fin (len (block a)) :=
  (finSigmaFinEquiv.symm a).2

@[simp]
theorem block_vertex (t : Fin (n + 1)) (i : Fin (len t)) : block (vertex t i) = t := by
  simp [block, vertex]

/-- Recover a concatenated vertex from its block and its position. -/
@[simp]
theorem vertex_block_position (a : Vertex len) : vertex (block a) (position a) = a :=
  finSigmaFinEquiv.apply_symm_apply a

/-- Concatenation orders the blocks lexicographically. -/
theorem vertex_lt_vertex_iff (t s : Fin (n + 1)) (i : Fin (len t)) (j : Fin (len s)) :
    vertex t i < vertex s j ↔ t < s ∨ t = s ∧ (i : ℕ) < j :=
  TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff

/-- Block indices are nondecreasing along the concatenated order. -/
theorem block_monotone : Monotone (block (len := len)) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  · rw [← vertex_block_position a, ← vertex_block_position b, vertex_lt_vertex_iff] at hab
    exact hab.elim le_of_lt (fun h ↦ h.1.le)

variable {a b : Vertex len}

/-- A consecutive path never skips a block. -/
def Consecutive (P : IncreasingPath a b) : Prop :=
  ∀ e, (block (P.right e) : ℕ) ≤ (block (P.left e) : ℕ) + 1

/-- The edges of a path whose endpoints lie in distinct blocks. -/
abbrev Crossing (P : IncreasingPath a b) :=
  {e : Fin P.arity // block (P.left e) < block (P.right e)}

private theorem crossing_right (P : IncreasingPath a b) (hP : Consecutive P)
    (e : Crossing P) : (block (P.right e.val) : ℕ) = (block (P.left e.val) : ℕ) + 1 := by
  have h₁ := hP e.val
  have h₂ : (block (P.left e.val) : ℕ) < block (P.right e.val) := e.prop
  omega

/-- The marked input at a crossing edge is indexed by the block it leaves. -/
def crossingIndex (P : IncreasingPath a b) (e : Crossing P) : Fin n :=
  ⟨block (P.left e.val), e.prop.trans_le (Fin.le_last _)⟩

/-- The marked input starts in the block that the crossing edge leaves. -/
@[simp]
theorem crossingIndex_castSucc (P : IncreasingPath a b) (e : Crossing P) :
    (crossingIndex P e).castSucc = block (P.left e.val) := by
  unfold crossingIndex
  exact Fin.ext rfl

/-- The marked input ends in the next block. -/
theorem crossingIndex_succ (P : IncreasingPath a b) (hP : Consecutive P) (e : Crossing P) :
    (crossingIndex P e).succ = block (P.right e.val) :=
  Fin.ext (crossing_right P hP e).symm

private theorem crossingIndex_injective (P : IncreasingPath a b) :
    Function.Injective (crossingIndex P) := by
  intro e f hf
  apply Subtype.ext
  have hleft := congrArg Fin.castSucc hf
  change block (P.left e.val) = block (P.left f.val) at hleft
  rcases lt_trichotomy e.val f.val with h | h | h
  · have hs := block_monotone (P.vertex.monotone (show e.val.succ ≤ f.val.castSucc from h))
    change block (P.right e.val) ≤ block (P.left f.val) at hs
    rw [← hleft] at hs
    exact (e.prop.not_ge hs).elim
  · exact h
  · have hs := block_monotone (P.vertex.monotone (show f.val.succ ≤ e.val.castSucc from h))
    change block (P.right f.val) ≤ block (P.left e.val) at hs
    rw [hleft] at hs
    exact (f.prop.not_ge hs).elim

private theorem crossingIndex_surjective (P : IncreasingPath a b) (hP : Consecutive P)
    (ha : block a = 0) (hb : block b = Fin.last n) :
    Function.Surjective (crossingIndex P) := by
  intro k
  let v (i : Fin (P.arity + 1)) := 2 * (block (P.vertex i) : ℕ)
  have hk := k.isLt
  have h₀ : v 0 = 0 := by simp [v, P.vertex_zero, ha]
  have h₁ : v (Fin.last P.arity) = 2 * n := by simp [v, P.vertex_last, hb]
  obtain ⟨e, hl, hr⟩ := TauCeti.exists_mem_Icc_castSucc_succ v P.arity_pos.ne'
    (x := 2 * (k : ℕ) + 1) ⟨by rw [h₀]; omega, by rw [h₁]; omega⟩
  change 2 * (block (P.left e) : ℕ) ≤ 2 * (k : ℕ) + 1 at hl
  change 2 * (k : ℕ) + 1 ≤ 2 * (block (P.right e) : ℕ) at hr
  have hstep := hP e
  have hleft : (block (P.left e) : ℕ) = k := by omega
  have hright : (block (P.right e) : ℕ) = (k : ℕ) + 1 := by omega
  refine ⟨⟨e, ?_⟩, Fin.ext hleft⟩
  change (block (P.left e) : ℕ) < block (P.right e)
  omega

/-- The crossing edges of a consecutive path through the whole list index the input tuple. -/
def crossingEquiv (P : IncreasingPath a b) (hP : Consecutive P)
    (ha : block a = 0) (hb : block b = Fin.last n) : Crossing P ≃ Fin n :=
  Equiv.ofBijective (crossingIndex P) ⟨crossingIndex_injective P,
    crossingIndex_surjective P hP ha hb⟩

/-- An edge that does not cross a block boundary stays in a single block. -/
theorem block_eq_of_not_crossing (P : IncreasingPath a b) {e : Fin P.arity}
    (he : ¬ block (P.left e) < block (P.right e)) :
    block (P.left e) = block (P.right e) :=
  (block_monotone (P.left_lt_right e).le).antisymm (le_of_not_gt he)

end HigherPath

section Operations

open HigherPath

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {n : ℕ} (T : Fin (n + 1) → C.OneSidedTwistedComplex)

private abbrev sizes := fun t ↦ (T t).length

private abbrev Inputs (e : Fin n) := HomCochains (T e.castSucc) (T e.succ)

private def positionIn (a : Vertex (sizes T)) {t : Fin (n + 1)} (ha : block a = t) :
    Fin (T t).length :=
  ha ▸ position a

private def pathLabel (a : Vertex (sizes T)) : O :=
  (T (block a)).label (position a)

private theorem label_eq (a : Vertex (sizes T)) {t : Fin (n + 1)} (ha : block a = t) :
    pathLabel T a = (T t).label (positionIn T a ha) := by
  cases ha
  rfl

private theorem label_vertex (t : Fin (n + 1)) (i : Fin (T t).length) :
    pathLabel T (vertex (len := sizes T) t i) = (T t).label i := by
  unfold pathLabel block position vertex
  rw [finSigmaFinEquiv.symm_apply_apply]

private def twistEntry (a b : Vertex (sizes T)) (h : block a = block b) : Q.ambient :=
  let t := T (block a)
  let i := position a
  let j := positionIn T b h.symm
  Q.ι (t.label i) (t.label j) (t.δ i j)

private def inputEntry (a b : Vertex (sizes T)) (k : Fin n)
    (ha : block a = k.castSucc) (hb : block b = k.succ) : Inputs T k →ₗ[K] Q.ambient :=
  let i := positionIn T a ha
  let j := positionIn T b hb
  Q.ι ((T k.castSucc).label i) ((T k.succ).label j) ∘ₗ
    LinearMap.proj j ∘ₗ LinearMap.proj i

private def nextIndex (a b : Vertex (sizes T))
    (h : (block b : ℕ) = (block a : ℕ) + 1) : Fin n :=
  ⟨block a, by have := (block b).isLt; omega⟩

private def pathMatrix (x : ∀ e, Inputs T e) (a b : Vertex (sizes T)) : Q.ambient :=
  if h : block a = block b then twistEntry T a b h
  else if h : (block b : ℕ) = (block a : ℕ) + 1 then
    let k := nextIndex T a b h
    inputEntry T a b k rfl (Fin.ext h) (x k)
  else 0

private theorem pathMatrix_same (x : ∀ e, Inputs T e)
    (a b : Vertex (sizes T)) (h : block a = block b) :
    pathMatrix T x a b = twistEntry T a b h := dite_eq_left h

private theorem pathMatrix_next (x : ∀ e, Inputs T e)
    (a b : Vertex (sizes T)) (k : Fin n) (ha : block a = k.castSucc) (hb : block b = k.succ) :
    pathMatrix T x a b = inputEntry T a b k ha hb (x k) := by
  have h : (block b : ℕ) = (block a : ℕ) + 1 := by simp [ha, hb]
  have hne : block a ≠ block b := by
    intro he
    rw [he] at h
    omega
  rw [pathMatrix, dite_eq_right hne, dite_eq_left h]
  have hk : nextIndex T a b h = k := Fin.ext (congrArg (fun t : Fin (n + 1) ↦ t.val) ha)
  subst k
  rfl

variable {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)

private abbrev JoinedPath (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :=
  IncreasingPath (vertex (len := sizes T) 0 i) (vertex (len := sizes T) (Fin.last n) j)

private def pathTerm (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length)
    (P : JoinedPath T i j) :
    MultilinearMap (RingHom.id K) (Inputs T) (Q'.hom (φ ((T 0).label i))
      (φ ((T (Fin.last n)).label j))) :=
  if hP : Consecutive P then
    let marks := crossingEquiv P hP (block_vertex _ _) (block_vertex _ _)
    let fix (e : {e : Fin P.arity // ¬ block (P.left e) < block (P.right e)}) : Q.ambient :=
      twistEntry T (P.left e.val) (P.right e.val) (block_eq_of_not_crossing P e.prop)
    let ml := g.extend (pathLabel T ∘ P.vertex)
    let variableInput (k : Fin n) :=
      let e := marks.symm k
      have he : crossingIndex P e = k := marks.apply_symm_apply k
      inputEntry T (P.left e.val) (P.right e.val) k
        ((crossingIndex_castSucc P e).symm.trans (congrArg Fin.castSucc he))
        ((crossingIndex_succ P hP e).symm.trans (congrArg Fin.succ he))
    (Q'.π _ _).compMultilinearMap
      (((ml.domDomRestrict _ fix).domDomCongr marks).compLinearMap variableInput)
  else 0

private theorem pathTerm_apply (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length)
    (P : JoinedPath T i j) (x : ∀ e, Inputs T e) :
    pathTerm T g i j P x = Q'.π _ _ ((g.extend (pathLabel T ∘ P.vertex))
      (fun e ↦ pathMatrix T x (P.left e) (P.right e))) := by
  classical
  by_cases hP : Consecutive P
  · rw [pathTerm, dite_eq_left hP]
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domDomRestrict_apply]
    congr 2
    funext e
    by_cases he : block (P.left e) < block (P.right e)
    · rw [dite_eq_left he]
      let marks := crossingEquiv P hP (block_vertex _ _) (block_vertex _ _)
      have hm : marks.symm (marks ⟨e, he⟩) = ⟨e, he⟩ := marks.symm_apply_apply _
      simp only [marks] at hm
      simp only [hm]
      symm
      exact pathMatrix_next T x _ _ (crossingIndex P ⟨e, he⟩) rfl
        (crossingIndex_succ P hP ⟨e, he⟩).symm
    · rw [dite_eq_right he, pathMatrix_same T x _ _ (block_eq_of_not_crossing P he)]
  · rw [pathTerm, dite_eq_right hP, zero_apply]
    unfold Consecutive at hP
    push Not at hP
    obtain ⟨e, he⟩ := hP
    have hzero : pathMatrix T x (P.left e) (P.right e) = 0 := by
      have hne : block (P.left e) ≠ block (P.right e) := by
        intro h
        rw [h] at he
        omega
      rw [pathMatrix, dite_eq_right hne, dite_eq_right (by omega)]
    rw [(g.extend _).map_coord_zero e hzero, map_zero]

/-- Sum the higher components over the paths with one occurrence of each marked input.
The twists are held fixed at all edges within a block. -/
def multipleOperation :
    MultilinearMap (RingHom.id K) (fun e : Fin n ↦ HomCochains (T e.castSucc) (T e.succ))
      (∀ i : Fin (T 0).length, ∀ j : Fin (T (Fin.last n)).length,
        Q'.hom (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))) :=
  MultilinearMap.pi fun i ↦ MultilinearMap.pi fun j ↦
    ∑ P : JoinedPath T i j, pathTerm T g i j P

/-- Evaluation of the multilinear path map is the sum over increasing paths in the
matrix whose diagonal blocks are the twists and whose first upper blocks are the inputs. -/
private theorem multipleOperation_apply (x : ∀ e, Inputs T e)
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    multipleOperation T g x i j =
      Q'.π (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))
        (pathSum (fun {_} v ↦ g.extend (pathLabel T ∘ v)) (pathMatrix T x)
          (vertex 0 i) (vertex (Fin.last n) j)) := by
  simp only [multipleOperation, MultilinearMap.pi_apply, sum_apply, pathSum,
    map_sum, evaluate, pathTerm_apply]
  rfl

private def pathShift (a : Vertex (sizes T)) : ZMod 2 :=
  (T (block a)).shift (position a)

private theorem pathShift_eq (a : Vertex (sizes T)) {t : Fin (n + 1)} (ha : block a = t) :
    pathShift T a = (T t).shift (positionIn T a ha) := by
  cases ha
  rfl

private theorem pathShift_vertex (t : Fin (n + 1)) (i : Fin (T t).length) :
    pathShift T (vertex (len := sizes T) t i) = (T t).shift i := by
  unfold pathShift block position vertex
  rw [finSigmaFinEquiv.symm_apply_apply]

private theorem pathMatrix_included (x : ∀ e, Inputs T e) (a b : Vertex (sizes T)) :
    Q.ι (pathLabel T a) (pathLabel T b)
      (Q.π (pathLabel T a) (pathLabel T b) (pathMatrix T x a b)) = pathMatrix T x a b := by
  by_cases h : block a = block b
  · rw [pathMatrix_same T x _ _ h, label_eq T b h.symm]
    exact congrArg (Q.ι _ _) (Q.π_ι _ _ _)
  · by_cases hn : (block b : ℕ) = (block a : ℕ) + 1
    · let k := nextIndex T a b hn
      have ha : block a = k.castSucc := rfl
      have hb : block b = k.succ := Fin.ext hn
      rw [pathMatrix_next T x _ _ k ha hb, label_eq T a ha, label_eq T b hb]
      exact congrArg (Q.ι _ _) (Q.π_ι _ _ _)
    · simp only [pathMatrix, dite_eq_right h, dite_eq_right hn, map_zero]

private def edgeDegree {i j} (P : JoinedPath T i j) (p : Fin n → ZMod 2)
    (e : Fin P.arity) : ZMod 2 :=
  if h : block (P.left e) < block (P.right e) then p (crossingIndex P ⟨e, h⟩) else 1

private theorem sum_edgeDegree {i j} (P : JoinedPath T i j) (hP : Consecutive P)
    (p : Fin n → ZMod 2) :
    (∑ e, edgeDegree T P p e) = (∑ k, p k) - n + P.arity := by
  let near (e : Fin P.arity) := block (P.left e) < block (P.right e)
  let q (e : Fin P.arity) := edgeDegree T P p e - 1
  let marks := crossingEquiv P hP (block_vertex _ _) (block_vertex _ _)
  have hq : (∑ e : {e // near e}, q e.val) = ∑ k, (p k - 1) := by
    refine Fintype.sum_equiv marks _ _ fun e ↦ ?_
    change edgeDegree T P p e.val - 1 = p (crossingIndex P e) - 1
    rw [edgeDegree, dite_eq_left e.prop]
  have hzero : (∑ e : {e // ¬ near e}, q e.val) = 0 :=
    sum_eq_zero fun e _ ↦ by
      have he : ¬ block (P.left e.val) < block (P.right e.val) := e.prop
      simp only [q, edgeDegree, dite_eq_right he, sub_self]
  have hsum : (∑ e, q e) = ∑ k, (p k - 1) := by
    rw [← Fintype.sum_subtype_add_sum_subtype near q, hq, hzero, add_zero]
  calc
    (∑ e, edgeDegree T P p e) = ∑ e, (q e + 1) := by simp only [q, sub_add_cancel]
    _ = _ := by
      simp only [sum_add_distrib, hsum, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_one]

private theorem projected_edge_mem {i j} (P : JoinedPath T i j) (hP : Consecutive P)
    (x : ∀ e, Inputs T e) (p : Fin n → ZMod 2)
    (hx : ∀ e, x e ∈ homPiece (T e.castSucc) (T e.succ) (p e)) (e : Fin P.arity) :
    Q.π (pathLabel T (P.left e)) (pathLabel T (P.right e))
      (pathMatrix T x (P.left e) (P.right e)) ∈
      (Q.grading (pathLabel T (P.left e)) (pathLabel T (P.right e))).piece
        (edgeDegree T P p e + pathShift T (P.right e) - pathShift T (P.left e)) := by
  let a := P.left e
  let b := P.right e
  by_cases he : block a < block b
  · let k := crossingIndex P ⟨e, he⟩
    have ha : block a = k.castSucc := rfl
    have hb : block b = k.succ := (crossingIndex_succ P hP ⟨e, he⟩).symm
    rw [edgeDegree, dite_eq_left he, pathMatrix_next T x a b k ha hb,
      label_eq T a ha, label_eq T b hb, pathShift_eq T a ha, pathShift_eq T b hb]
    simpa only [inputEntry, LinearMap.comp_apply, LinearMap.proj_apply, Q.π_ι] using
      (mem_homPiece_iff _ _ _ _).mp (hx k) (positionIn T a ha) (positionIn T b hb)
  · have h := block_eq_of_not_crossing P he
    rw [edgeDegree, dite_eq_right he, pathMatrix_same T x a b h,
      label_eq T b h.symm, pathShift_eq T b h.symm]
    simpa only [a, b, twistEntry, pathLabel, pathShift, Q.π_ι] using
      (T (block a)).degree (position a) (positionIn T b h.symm)

/-- Twisting preserves the degree formula for each component. The constant (d) is
(2) for operations and (1) for functor components. -/
theorem multipleOperation_mem_grade (d : ZMod 2)
    (hg : ∀ {r : ℕ}, 0 < r → ∀ (Y : Fin (r + 1) → O) (q : Fin r → ZMod 2)
      (z : ∀ e : Fin r, Q.hom (Y e.castSucc) (Y e.succ)),
      (∀ e, z e ∈ (Q.grading (Y e.castSucc) (Y e.succ)).piece (q e)) →
        g r Y z ∈ (Q'.grading (φ (Y 0)) (φ (Y (Fin.last r)))).piece ((∑ e, q e) + (d - r)))
    (x : ∀ e : Fin n, HomCochains (T e.castSucc) (T e.succ)) (p : Fin n → ZMod 2)
    (hx : ∀ e, x e ∈ homPiece (T e.castSucc) (T e.succ) (p e))
    (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    multipleOperation T g x i j ∈
      (Q'.grading (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))).piece
        ((∑ e, p e) + (d - n) + (T (Fin.last n)).shift j - (T 0).shift i) := by
  simp only [multipleOperation, MultilinearMap.pi_apply, sum_apply]
  refine Submodule.sum_mem _ fun P _ ↦ ?_
  by_cases hP : Consecutive P
  · let Y := pathLabel T ∘ P.vertex
    let sh := pathShift T ∘ P.vertex
    let z (e : Fin P.arity) := Q.π (Y e.castSucc) (Y e.succ)
      (pathMatrix T x (P.left e) (P.right e))
    have hz (e : Fin P.arity) :
        z e ∈ (Q.grading (Y e.castSucc) (Y e.succ)).piece
          (edgeDegree T P p e + sh e.succ - sh e.castSucc) :=
      projected_edge_mem T P hP x p hx e
    have hd := hg P.arity_pos Y _ z hz
    have hi : sh 0 = (T 0).shift i := by
      change pathShift T (P.vertex 0) = _
      rw [P.vertex_zero, pathShift_vertex]
    have hj : sh (Fin.last P.arity) = (T (Fin.last n)).shift j := by
      change pathShift T (P.vertex (Fin.last P.arity)) = _
      rw [P.vertex_last, pathShift_vertex]
    rw [sum_degrees, sum_edgeDegree T P hP p, hi, hj] at hd
    have hdeg :
        (∑ e, p e) - n + P.arity + (T (Fin.last n)).shift j - (T 0).shift i + (d - P.arity) =
          (∑ e, p e) + (d - n) + (T (Fin.last n)).shift j - (T 0).shift i := by abel
    rw [hdeg] at hd
    have hsrc : φ (Y 0) = φ ((T 0).label i) := congrArg φ (by
      change pathLabel T (P.vertex 0) = _
      rw [P.vertex_zero, label_vertex])
    have htgt : φ (Y (Fin.last P.arity)) = φ ((T (Fin.last n)).label j) := congrArg φ (by
      change pathLabel T (P.vertex (Fin.last P.arity)) = _
      rw [P.vertex_last, label_vertex])
    rw [pathTerm_apply]
    change Q'.π _ _ (g.extend Y (fun e ↦ pathMatrix T x (P.left e) (P.right e))) ∈ _
    have hin (e : Fin P.arity) :
        Q.ι (Y e.castSucc) (Y e.succ) (z e) = pathMatrix T x (P.left e) (P.right e) :=
      pathMatrix_included T x (P.left e) (P.right e)
    rw [← funext hin, g.extend_included Y z]
    exact project_mem hsrc htgt hd
  · rw [pathTerm, dite_eq_right hP, zero_apply]
    exact Submodule.zero_mem _

private theorem positionIn_val (a : Vertex (sizes T)) {t : Fin (n + 1)} (ha : block a = t) :
    (positionIn T a ha : ℕ) = position a := by
  cases ha
  rfl

private theorem positionIn_vertex (t : Fin (n + 1)) (i : Fin (T t).length)
    (h : block (len := sizes T) (vertex (len := sizes T) t i) = t) :
    positionIn T (vertex (len := sizes T) t i) h = i := by
  apply Fin.ext
  rw [positionIn_val]
  let e := finSigmaFinEquiv (n := sizes T)
  let z : (k : Fin (n + 1)) × Fin (sizes T k) := ⟨t, i⟩
  have hz := congrArg (fun v : (k : Fin (n + 1)) × Fin (sizes T k) ↦ v.2.val)
    (e.symm_apply_apply z)
  exact hz

private theorem twistEntry_at (a b : Vertex (sizes T)) (t : Fin (n + 1))
    (ha : block a = t) (hb : block b = t) :
    twistEntry T a b (ha.trans hb.symm) =
      let i := positionIn T a ha
      let j := positionIn T b hb
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j) := by
  cases ha
  rfl

private theorem pathMatrix_diag (x : ∀ e, Inputs T e) (t : Fin (n + 1))
    (i j : Fin (T t).length) :
    pathMatrix T x (vertex (len := sizes T) t i) (vertex (len := sizes T) t j) =
      Q.ι ((T t).label i) ((T t).label j) ((T t).δ i j) := by
  rw [pathMatrix_same T x _ _ ((block_vertex (len := sizes T) t i).trans
    (block_vertex (len := sizes T) t j).symm),
    twistEntry_at T _ _ t (block_vertex _ _) (block_vertex _ _)]
  rw [positionIn_vertex T t i _, positionIn_vertex T t j _]

private theorem pathMatrix_mark (x : ∀ e, Inputs T e) (k : Fin n)
    (i : Fin (T k.castSucc).length) (j : Fin (T k.succ).length) :
    pathMatrix T x (vertex (len := sizes T) k.castSucc i) (vertex (len := sizes T) k.succ j) =
      Q.ι ((T k.castSucc).label i) ((T k.succ).label j) (x k i j) := by
  rw [pathMatrix_next T x _ _ k (block_vertex _ _) (block_vertex _ _)]
  simp only [inputEntry, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [positionIn_vertex T k.castSucc i _, positionIn_vertex T k.succ j _]

private theorem pathMatrix_reverse (x : ∀ e, Inputs T e) (a b : Vertex (sizes T))
    (h : block b < block a) : pathMatrix T x a b = 0 := by
  have hn : (block b : ℕ) ≠ (block a : ℕ) + 1 := by
    have := h
    change (block b : ℕ) < block a at this
    omega
  rw [pathMatrix, dite_eq_right h.ne', dite_eq_right hn]

private theorem pairLength (U V : C.OneSidedTwistedComplex) :
    (∑ t : Fin 2, (![U, V] t).length) = U.length + V.length := by
  rw [Fin.sum_univ_two]
  rfl

private def pairOrder (U V : C.OneSidedTwistedComplex) :
    Vertex (sizes (![U, V] : Fin 2 → C.OneSidedTwistedComplex)) ≃o Fin (U.length + V.length) :=
  Fin.castOrderIso (pairLength U V)

private theorem pairOrder_left (U V : C.OneSidedTwistedComplex) (i : Fin U.length) :
    pairOrder U V (vertex (len := sizes ![U, V]) 0 i) = leftBlock U.length V.length i := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := sizes ![U, V]) ⟨0, i⟩ : ℕ) = i
  rw [finSigmaFinEquiv_apply]
  simp

private theorem pairOrder_right (U V : C.OneSidedTwistedComplex) (j : Fin V.length) :
    pairOrder U V (vertex (len := sizes ![U, V]) 1 j) = rightBlock U.length V.length j := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := sizes ![U, V]) ⟨1, j⟩ : ℕ) = U.length + j
  rw [finSigmaFinEquiv_apply]
  simp
  rfl

private theorem pairLabel (U V : C.OneSidedTwistedComplex) :
    joinedLabel U V ∘ pairOrder U V = pathLabel ![U, V] := by
  funext a
  obtain ⟨⟨t, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes ![U, V])).surjective a
  have ht : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases ht with rfl | rfl
  · change Fin U.length at i
    change joinedLabel U V (pairOrder U V (vertex (len := sizes ![U, V]) 0 i)) =
      pathLabel ![U, V] (vertex (len := sizes ![U, V]) 0 i)
    rw [pairOrder_left, label_vertex]
    exact blockLabels_left _ _ _
  · change Fin V.length at i
    change joinedLabel U V (pairOrder U V (vertex (len := sizes ![U, V]) 1 i)) =
      pathLabel ![U, V] (vertex (len := sizes ![U, V]) 1 i)
    rw [pairOrder_right, label_vertex]
    exact blockLabels_right _ _ _

private theorem pairMatrix (U V : C.OneSidedTwistedComplex) (x : ∀ e, Inputs ![U, V] e) :
    (fun a b ↦ joinedMatrix U V (x 0) (pairOrder U V a) (pairOrder U V b)) =
      pathMatrix ![U, V] x := by
  let f : HomCochains U V := x 0
  funext a b
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes ![U, V])).surjective a
  obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes ![U, V])).surjective b
  change joinedMatrix U V f (pairOrder U V (vertex s i)) (pairOrder U V (vertex t j)) =
    pathMatrix ![U, V] x (vertex s i) (vertex t j)
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> decide
  have ht : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · change Fin U.length at i j
    rw [pairOrder_left, pairOrder_left, pathMatrix_diag]
    exact blocks_ll _ _ _ _ _ _
  · change Fin U.length at i
    change Fin V.length at j
    rw [pairOrder_left, pairOrder_right]
    exact (blocks_lr _ _ _ _ _ _).trans
      (pathMatrix_mark (![U, V] : Fin 2 → C.OneSidedTwistedComplex) x (0 : Fin 1) i j).symm
  · change Fin V.length at i
    change Fin U.length at j
    rw [pairOrder_right, pairOrder_left, pathMatrix_reverse,
      show joinedMatrix U V f (rightBlock _ _ i) (leftBlock _ _ j) = 0 from
        blocks_rl _ _ _ _ _ _]
    rw [block_vertex, block_vertex]
    decide
  · change Fin V.length at i j
    rw [pairOrder_right, pairOrder_right, pathMatrix_diag]
    exact blocks_rr _ _ _ _ _ _

/-- The one-input member of the higher path formula agrees with the existing
mixed-block construction. -/
theorem multipleOperation_one {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ) (U V : C.OneSidedTwistedComplex)
    (x : ∀ e : Fin 1, HomCochains (![U, V] e.castSucc) (![U, V] e.succ)) :
    multipleOperation (![U, V] : Fin 2 → C.OneSidedTwistedComplex) g x =
      mixedOperation g U V (x 0) := by
  funext i j
  rw [multipleOperation_apply]
  change Fin U.length at i
  change Fin V.length at j
  let f : HomCochains U V := x 0
  change Q'.π (φ (U.label i)) (φ (V.label j))
    (pathSum (fun {_} v ↦ g.extend (pathLabel ![U, V] ∘ v)) (pathMatrix ![U, V] x)
      (vertex 0 i) (vertex 1 j)) = mixedOperation g U V f i j
  let E := pairOrder U V
  have hp := pathSum_on_embedding (joinedComponent g U V) (joinedMatrix U V f)
    E.toOrderEmbedding (vertex 0 i) (vertex 1 j) (fun a _ ↦ E.surjective a)
  change pathSum (joinedComponent g U V) (joinedMatrix U V f)
      (pairOrder U V (vertex 0 i)) (pairOrder U V (vertex 1 j)) =
    pathSum (fun {_} v ↦ g.extend (joinedLabel U V ∘ pairOrder U V ∘ v))
      (fun a b ↦ joinedMatrix U V f (pairOrder U V a) (pairOrder U V b))
      (vertex 0 i) (vertex 1 j) at hp
  rw [pairOrder_left, pairOrder_right, pairMatrix U V x] at hp
  simp only [← Function.comp_assoc, pairLabel U V] at hp
  rw [← hp, ← mixedOperation_included, Q'.π_ι]

private theorem multipleOperation_included {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (x : ∀ e, Inputs T e) (i : Fin (T 0).length) (j : Fin (T (Fin.last n)).length) :
    Q'.ι (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))
      (multipleOperation T g x i j) =
      pathSum (fun {_} v ↦ g.extend (pathLabel T ∘ v)) (pathMatrix T x)
        (vertex 0 i) (vertex (Fin.last n) j) := by
  rw [multipleOperation_apply, pathSum, map_sum, map_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  let Y := pathLabel T ∘ P.vertex
  let y (e : Fin P.arity) := pathMatrix T x (P.left e) (P.right e)
  change Q'.ι (φ ((T 0).label i)) (φ ((T (Fin.last n)).label j))
    (Q'.π _ _ (g.extend Y y)) = g.extend Y y
  have hi : φ (Y 0) = φ ((T 0).label i) := congrArg φ (by
    change pathLabel T (P.vertex 0) = _
    rw [P.vertex_zero, label_vertex])
  have hj : φ (Y (Fin.last P.arity)) = φ ((T (Fin.last n)).label j) := congrArg φ (by
    change pathLabel T (P.vertex (Fin.last P.arity)) = _
    rw [P.vertex_last, label_vertex])
  unfold FunctorComponents.extend
  simp only [LinearMap.compMultilinearMap_apply]
  exact reinclude_at_objects hi hj _

private theorem pathMatrix_zero_of_skip (x : ∀ e, Inputs T e) (a b : Vertex (sizes T))
    (h : (block a : ℕ) + 1 < block b) : pathMatrix T x a b = 0 := by
  have hne : block a ≠ block b := by
    intro he
    rw [he] at h
    omega
  rw [pathMatrix, dite_eq_right hne, dite_eq_right (by omega)]

private theorem pathMatrix_triangular (x : ∀ e, Inputs T e) (a b : Vertex (sizes T))
    (h : b ≤ a) : pathMatrix T x a b = 0 := by
  obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes T)).surjective a
  obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := sizes T)).surjective b
  change vertex (len := sizes T) t j ≤ vertex (len := sizes T) s i at h
  have hst : t ≤ s := by simpa only [block_vertex] using block_monotone h
  by_cases he : t = s
  · subst t
    change pathMatrix T x (vertex s i) (vertex s j) = 0
    rw [pathMatrix_diag]
    have hij : j ≤ i := le_of_not_gt fun hlt ↦
      (not_lt_of_ge h) ((vertex_lt_vertex_iff s s i j).mpr (Or.inr ⟨rfl, hlt⟩))
    rw [(T s).triangular i j hij, map_zero]
  · change pathMatrix T x (vertex s i) (vertex t j) = 0
    apply pathMatrix_reverse
    simpa only [block_vertex] using hst.lt_of_ne he

end Operations

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
