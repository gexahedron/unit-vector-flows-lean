module

public import JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-!
The descending cut evaluation accepts the entire original punctured
surfaces when all scales vanish. Repeated zero blocks preserve the separation
of every live nodal slot, so a collapsed point never hits a later cut.
-/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The raw lists are ordered, with no duplicate of a still-active node. -/
def RawMarksSeparated (T : DomainTree O) (xs : T.RawFiniteMarks) : Prop :=
  (∀ v, Monotone (xs v)) ∧ ∀ e, CoordinateSeparated (xs (T.parent e)) (T.slot e)

/-- The tracked point is different from every still-active node of its component. -/
def RawPointAway (T : DomainTree O) (xs : T.RawFiniteMarks) (v : Fin (T.edges + 1)) (z : ℂ) : Prop :=
  ∀ e, T.parent e = v → z ≠ (xs (T.parent e) (T.slot e) : ℂ)

private theorem rawCast_eval_separated {m n : ℕ} (h : m = n) (xs : Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hij : i.val = j.val) :
    let ys := (congrArg (fun k : ℕ ↦ Fin k → ℝ) h).mpr xs
    ys i = xs j ∧ (CoordinateSeparated ys i ↔ CoordinateSeparated xs j) := by
  cases h
  cases Fin.ext hij
  exact ⟨rfl, Iff.rfl⟩

private theorem rawCast_mono {m n : ℕ} (h : m = n) (xs : Fin n → ℝ) (hs : Monotone xs) :
    Monotone ((congrArg (fun k : ℕ ↦ Fin k → ℝ) h).mpr xs) := by
  cases h
  exact hs

private theorem movedMark_eq {T : DomainTree O} (xs : T.RawFiniteMarks) {v w : Fin (T.edges + 1)}
    (h : v = w) {i : Fin (T.arity v)} {j : Fin (T.arity w)} (hij : i.val = j.val) :
    xs v i = xs w j ∧ (CoordinateSeparated (xs v) i ↔ CoordinateSeparated (xs w) j) := by
  cases h
  cases Fin.ext hij
  exact ⟨rfl, Iff.rfl⟩

private theorem rawSpliceMarks_zero_mono (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (xs : T.RawFiniteMarks) (hMono : ∀ v, Monotone (xs v)) :
    ∀ w, Monotone (T.rawSpliceMarks hT a xs 0 w) := by
  intro w
  unfold rawSpliceMarks
  dsimp only
  split
  · rename_i hu
    have hAr : (T.rawCutStencil hT a).tree.arity w = mergedArity a := ite_eq_left hu
    exact rawCast_mono hAr _ (coordinateSplice_zero_monotone (hMono _) _ _ _)
  · rename_i hu
    have hAr : (T.rawCutStencil hT a).tree.arity w = T.arity (retainedVertices a w).val := ite_eq_right hu
    exact rawCast_mono hAr _ (hMono _)

private theorem rawSpliceMarks_node (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (xs : T.RawFiniteMarks) (hs : T.RawMarksSeparated xs)
    (f : Fin ((T.rawCutStencil hT a).tree.edges))
    (hNotChild : T.parent (retainedEdges a f).val ≠ a.succ) :
    let A := T.rawCutStencil hT a
    let U := A.tree
    let e := (A.retained f).val
    let ys := T.rawSpliceMarks hT a xs 0
    ys (U.parent f) (U.slot f) = xs (T.parent e) (T.slot e) ∧
      CoordinateSeparated (ys (U.parent f)) (U.slot f) := by
  let A := T.rawCutStencil hT a
  let U := A.tree
  let e := (retainedEdges a f).val
  let x := retainedNodalInput hT a f
  let ys := T.rawSpliceMarks hT a xs 0
  have hV : (retainedVertices a (U.parent f)).val = T.parent e := by
    change (retainedVertices a (contractVertex hT a (T.parent e))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right hNotChild]
  change ys (U.parent f) (U.slot f) = xs (T.parent e) (T.slot e) ∧ CoordinateSeparated (ys (U.parent f)) (U.slot f)
  by_cases hp : T.parent e = T.parent a
  · have hM := hV.trans hp
    have hAr : U.arity (U.parent f) = mergedArity a := ite_eq_left hM
    let t := Fin.cast (congrArg T.arity hp) (T.slot e)
    have ht : t ≠ T.slot a := fun he ↦ (retainedEdges a f).property (hT.2.2.1 e a hp (congrArg Fin.val he))
    let j := spliceInput (T.slot a) (childArity_pos hT a) (.inl ⟨t, ht⟩)
    let marks := coordinateSplice (xs (T.parent a)) (xs a.succ) (T.slot a) (childArity_pos hT a) 0
    have hej : (U.slot f).val = j.val := contractInput_slot_parent hT a x hp
    have hMarks : ys (U.parent f) = (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr marks := by
      unfold ys rawSpliceMarks
      exact dite_eq_left hM
    have H := rawCast_eval_separated hAr marks hej
    have he := movedMark_eq xs hp (i := T.slot e) (j := t) rfl
    have hj : marks j = xs (T.parent a) t := coordinateSplice_parent _ _ _ _ 0 ⟨t, ht⟩
    have hsJ : CoordinateSeparated marks j :=
      coordinateSplice_zero_separates _ _ _ ⟨t, ht⟩ (he.2.mp (hs.2 e))
    rw [hMarks]
    exact ⟨H.1.trans (hj.trans he.1.symm), H.2.mpr hsJ⟩
  · have hCopy : (retainedVertices a (U.parent f)).val ≠ T.parent a := hV ▸ hp
    let v := (retainedVertices a (U.parent f)).val
    have hAr : U.arity (U.parent f) = T.arity v := ite_eq_right hCopy
    let j := Fin.cast (congrArg T.arity hV.symm) (T.slot e)
    have hej : (U.slot f).val = j.val := contractInput_slot_other hT a x hNotChild hp
    have hMarks : ys (U.parent f) = (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr (xs v) := by
      unfold ys rawSpliceMarks
      exact dite_eq_right hCopy
    have H := rawCast_eval_separated hAr (xs v) hej
    have he := movedMark_eq xs hV (i := j) (j := T.slot e) rfl
    rw [hMarks]
    exact ⟨H.1.trans he.1, H.2.mpr (he.2.mpr (hs.2 e))⟩

private theorem lastEdge_not_parent (T : DomainTree O) (hT : T.Valid) (hn : 0 < T.edges)
    (f : Fin ((T.rawCutStencil hT (lastEdge T hn)).tree.edges)) :
    T.parent (retainedEdges (lastEdge T hn) f).val ≠ (lastEdge T hn).succ := by
  let g := (retainedEdges (lastEdge T hn) f).val
  have hlt : g < lastEdge T hn := lt_of_le_of_ne (lastEdge_is_max hn g) (retainedEdges _ f).property
  exact ((hT.2.1 g).trans (Fin.succ_lt_succ_iff.mpr hlt)).ne

private theorem rawSpliceMarks_separated_last (T : DomainTree O) (hT : T.Valid) (hn : 0 < T.edges)
    (xs : T.RawFiniteMarks) (hs : T.RawMarksSeparated xs) :
    let a := lastEdge T hn
    (T.rawCutStencil hT a).tree.RawMarksSeparated (T.rawSpliceMarks hT a xs 0) :=
  ⟨rawSpliceMarks_zero_mono T hT _ xs hs.1,
    fun f ↦ (rawSpliceMarks_node T hT _ xs hs f (lastEdge_not_parent T hT hn f)).2⟩

private theorem rawSplicePoint_zero_last_away (T : DomainTree O) (hT : T.Valid) (hn : 0 < T.edges)
    (xs : T.RawFiniteMarks) (hs : T.RawMarksSeparated xs) (v : Fin (T.edges + 1)) (z : ℂ)
    (hZ : T.RawPointAway xs v z) :
    let a := lastEdge T hn
    let A := T.rawCutStencil hT a
    A.tree.RawPointAway (T.rawSpliceMarks hT a xs 0) (A.vertex v) (T.rawSplicePoint hT a xs 0 v z) := by
  let a := lastEdge T hn
  let A := T.rawCutStencil hT a
  dsimp only
  intro f hf
  let e := (A.retained f).val
  have hNotChild := lastEdge_not_parent T hT hn f
  have hNode := (rawSpliceMarks_node T hT a xs hs f hNotChild).1
  change T.rawSplicePoint hT a xs 0 v z ≠ _
  rw [hNode]
  have hPair : contractVertex hT a (T.parent e) = contractVertex hT a v := (A.parent f).trans hf
  rcases (contractVertex_eq_iff hT a _ _).mp hPair with hp | ⟨hp, hv⟩ | ⟨hp, hv⟩
  · have hv : v ≠ a.succ := hp ▸ hNotChild
    rw [rawSplicePoint, ite_eq_right hv]
    exact hZ e hp
  · rw [rawSplicePoint, ite_eq_left hv, coordinateChildPoint_zero]
    intro h
    let i := Fin.cast (congrArg T.arity hp) (T.slot e)
    have hm := (movedMark_eq xs hp (i := T.slot e) (j := i) rfl).1
    have hEq : xs (T.parent a) (T.slot a) = xs (T.parent a) i := by
      rw [← hm]
      exact ofReal_injective h
    have hsI := (movedMark_eq xs hp (i := T.slot e) (j := i) rfl).2.mp (hs.2 e)
    have hSlot : (T.slot a).val = (T.slot e).val := congrArg Fin.val (hsI _ hEq)
    exact (A.retained f).property (hT.2.2.1 e a hp hSlot.symm)
  · exact (hNotChild hp).elim

private theorem rawSplicePoint_zero_im_nonneg (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (xs : T.RawFiniteMarks) (v : Fin (T.edges + 1)) (z : ℂ) (hZ : 0 ≤ z.im) :
    0 ≤ (T.rawSplicePoint hT a xs 0 v z).im := by
  by_cases hv : v = a.succ
  · simp only [rawSplicePoint, ite_eq_left hv, coordinateChildPoint_zero, ofReal_im, le_rfl]
  · simpa only [rawSplicePoint, ite_eq_right hv] using hZ

private theorem rawSplice_accepts_zero (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (xs : T.RawFiniteMarks) (hs : T.RawMarksSeparated xs) (v : Fin (T.edges + 1)) (z : ℂ)
    (hZ : T.RawPointAway xs v z) :
    T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs 0 v z := by
  let p := xs (T.parent a)
  let b := T.slot a
  have hNext := coordinateGap_pos_of_separated (hs.1 (T.parent a)) b (hs.2 a)
  have hPrev := coordinatePreviousGap_pos_of_separated (hs.1 (T.parent a)) b (hs.2 a)
  have hWidth := coordinateWidth_nonneg_of_monotone (hs.1 a.succ) (childArity_pos hT a)
  refine ⟨⟨(add_pos hPrev hNext).ne', (add_pos_of_pos_of_nonneg hNext hWidth).ne'⟩, ?_⟩
  by_cases hv : v = a.succ
  · simp only [rawSpliceAccepts, ite_eq_left hv, rawSplicePoint, coordinateChildPoint_zero,
      coordinateCutCenter, coordinateInnerRadius, coordinateOuterRadius, zero_mul, add_zero,
      zero_add, sub_self, norm_zero, coordinatePadding]
    exact div_pos (mul_pos hPrev hNext) (mul_pos (by norm_num) (add_pos hPrev hNext))
  · simp only [rawSpliceAccepts, ite_eq_right hv]
    by_cases hp : v = T.parent a
    · simp only [ite_eq_left hp, coordinateInnerRadius, coordinateCutCenter, zero_mul, add_zero]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hZ a hp.symm))
    · simp only [ite_eq_right hp]

/-- All strict cut tests pass at the deepest corner, and the resulting point
has no Cayley pole in the closed upper half-plane. -/
theorem rawCutEval_zero (fuel : ℕ) (T : DomainTree O) (hT : T.Valid) (xs : T.RawFiniteMarks)
    (hs : T.RawMarksSeparated xs) (v : Fin (T.edges + 1)) (z : ℂ)
    (hZ : T.RawPointAway xs v z) (hIm : 0 ≤ z.im) :
    let D := rawCutEval fuel T hT xs (fun _ ↦ 0) v z
    D.accepts ∧ 0 ≤ D.point.im := by
  induction fuel generalizing T z with
  | zero => exact ⟨trivial, hIm⟩
  | succ fuel ih =>
    by_cases hn : 0 < T.edges
    · simp only [rawCutEval, dite_eq_left hn]
      let a := lastEdge T hn
      let A := T.rawCutStencil hT a
      let zs := T.rawSplicePoint hT a xs 0 v z
      have h := ih A.tree A.valid (T.rawSpliceMarks hT a xs 0) (rawSpliceMarks_separated_last T hT hn xs hs)
        (A.vertex v) zs (rawSplicePoint_zero_last_away T hT hn xs hs v z hZ)
        (rawSplicePoint_zero_im_nonneg T hT a xs v z hIm)
      have hk := rawSplice_accepts_zero T hT a xs hs v z hZ
      exact ⟨⟨hk.1, hk.2, h.1⟩, h.2⟩
    · simp only [rawCutEval, dite_eq_right hn, true_and]
      exact hIm

end JainFirst.NativeInterface.V2.DomainTree
