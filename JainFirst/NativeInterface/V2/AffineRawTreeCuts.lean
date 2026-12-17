module

public import JainFirst.NativeInterface.V2.AffineRawSplice
public import JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-!
Evaluate the geometric cuts in a fixed descending order. The real marks are
allowed to repeat, so the same formulas make sense at zero and signed scales.
The stencil uses only the ordered flags and tracks each original source point.
-/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Finite real marks for each component, with repetitions permitted. -/
abbrev RawFiniteMarks (T : DomainTree O) := ∀ v : Fin (T.edges + 1), Fin (T.arity v) → ℝ

/-- The ordered incidence of a single splice, using a fixed domain only
to type the output flags. Its coordinates are supplied separately. -/
def rawCutStencil (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) :
    EdgeSetContraction T hT {e | e ≠ a} :=
  (T.singleAffineContraction hT a (1 / 8) (by norm_num) (by norm_num)).contraction

/-- Insert the raw block at one edge. The stencil fixes all output arities. -/
def rawSpliceMarks (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (xs : T.RawFiniteMarks) (r : ℝ) : (T.rawCutStencil hT a).tree.RawFiniteMarks := by
  intro w
  let u := (retainedVertices a w).val
  by_cases hu : u = T.parent a
  · have hAr : (T.rawCutStencil hT a).tree.arity w = mergedArity a := ite_eq_left hu
    exact (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr
      (coordinateSplice (xs (T.parent a)) (xs a.succ) (T.slot a) (childArity_pos hT a) r)
  · have hAr : (T.rawCutStencil hT a).tree.arity w = T.arity u := ite_eq_right hu
    exact (congrArg (fun n : ℕ ↦ Fin n → ℝ) hAr).mpr (xs u)

/-- A moving source point in the next component's output frame. -/
def rawSplicePoint (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) (xs : T.RawFiniteMarks)
    (r : ℝ) (v : Fin (T.edges + 1)) (z : ℂ) : ℂ :=
  if v = a.succ then
    coordinateChildPoint (xs (T.parent a)) (xs a.succ) (T.slot a) (childArity_pos hT a) r z
  else z

/-- The two nonzero denominators used by the marked affine splice and its cuts. -/
def rawSpliceDenominators (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) (xs : T.RawFiniteMarks) : Prop :=
  let s := T.slot a
  let p := xs (T.parent a)
  coordinatePreviousGap p s + coordinateGap p s ≠ 0 ∧
    coordinateGap p s + coordinateWidth (xs a.succ) (childArity_pos hT a) ≠ 0

/-- The original strict radial cut test at this stage of the splice. -/
def rawSpliceAccepts (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) (xs : T.RawFiniteMarks)
    (r : ℝ) (v : Fin (T.edges + 1)) (z : ℂ) : Prop :=
  let p := xs (T.parent a)
  let s := T.slot a
  let w := T.rawSplicePoint hT a xs r v z
  if v = a.succ then ‖w - (coordinateCutCenter p s r : ℂ)‖ < coordinateOuterRadius p s r
  else if v = T.parent a then coordinateInnerRadius p s r < ‖z - (coordinateCutCenter p s r : ℂ)‖
  else True

/-- A source point in the final raw frame and all the strict cut tests it passed. -/
structure RawCutEvaluation where
  point : ℂ
  accepts : Prop

/-- Follow the same descending edge order through positive, zero, or signed
scales. In the real coordinate list a zero splice is a repeated marked block. -/
def rawCutEval : (fuel : ℕ) → (T : DomainTree O) → (hT : T.Valid) → T.RawFiniteMarks →
    (Fin T.edges → ℝ) → Fin (T.edges + 1) → ℂ → RawCutEvaluation
  | 0, _, _, _, _, _, z => ⟨z, True⟩
  | fuel + 1, T, hT, xs, q, v, z =>
    if h : 0 < T.edges then
      let a := lastEdge T h
      let A := T.rawCutStencil hT a
      let y := T.rawSplicePoint hT a xs (q a) v z
      let D := rawCutEval fuel A.tree A.valid (T.rawSpliceMarks hT a xs (q a))
        (fun e ↦ q (A.retained e).val) (A.vertex v) y
      ⟨D.point, T.rawSpliceDenominators hT a xs ∧ T.rawSpliceAccepts hT a xs (q a) v z ∧ D.accepts⟩
    else ⟨z, True⟩

end JainFirst.NativeInterface.V2.DomainTree
