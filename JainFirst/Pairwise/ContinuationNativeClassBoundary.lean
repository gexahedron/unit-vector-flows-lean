module

public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.StripRelativeClassSquareCore
import all JainFirst.Pairwise.ContinuationNativeLabelledClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore

/-! # Exact labelled end boundaries of continuation strips

The literal two-triangle class has an end boundary determined only by the two
compactified end maps and their labelled endpoints. Consequently two actual
continuation strips with the same ends, even for different data, have identical
labelled end boundaries. The same holds for comparison with an ordinary strip.
Their difference therefore has zero boundary in the labelled chain complex.

These are equalities of actual singular chains. No area, index, fixed-Hamiltonian,
constant-end, or relative-cycle identification hypothesis is needed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {L₀ L₁ : Set M} {input output : C(ChordInterval, M)}

private theorem coordinate_one_face_zero (x : StdSimplex ℝ (Fin 1)) :
    coordinate 1 (simplexFace 0 x) = chordFinish := by
  apply Subtype.ext
  exact (StdSimplex.weights_map_succAbove_of_eq
    (show (0 : Fin 2).succAbove 0 = 1 from rfl) x).trans (by simp)

private theorem coordinate_one_face_one (x : StdSimplex ℝ (Fin 1)) :
    coordinate 1 (simplexFace 1 x) = chordStart := by
  apply Subtype.ext
  exact StdSimplex.weights_map_succAbove_self (1 : Fin 2) x

private theorem boundary_continuationLowerSide_eq (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    (Cₛ L₀).d 1 0 (simplexChain (continuationLowerSide u)) =
      (Cₛ L₀).d 1 0 (simplexChain (continuationLowerSide v)) := by
  change (Cₛ L₀).d 1 0 (squareSimplexChain (X := TopCat.of L₀) (continuationLowerSide u)) =
    (Cₛ L₀).d 1 0 (squareSimplexChain (X := TopCat.of L₀) (continuationLowerSide v))
  rw [d_squareSimplexChain_one, d_squareSimplexChain_one]
  have h (i : Fin 2) : (continuationLowerSide u).comp (simplexFace i) =
      (continuationLowerSide v).comp (simplexFace i) := by
    ext x
    change u.map (coordinate 1 (simplexFace i x), chordStart) =
      v.map (coordinate 1 (simplexFace i x), chordStart)
    fin_cases i
    · dsimp only
      exact (congrArg (fun s ↦ u.map (s, chordStart))
        (coordinate_one_face_zero x)).trans ((u.atInput _).trans
          ((v.atInput _).symm.trans (congrArg (fun s ↦ v.map (s, chordStart))
            (coordinate_one_face_zero x)).symm))
    · dsimp only
      exact (congrArg (fun s ↦ u.map (s, chordStart))
        (coordinate_one_face_one x)).trans ((u.atOutput _).trans
          ((v.atOutput _).symm.trans (congrArg (fun s ↦ v.map (s, chordStart))
            (coordinate_one_face_one x)).symm))
  rw [h 0, h 1]

private theorem boundary_continuationUpperSide_eq (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    (Cₛ L₁).d 1 0 (simplexChain (continuationUpperSide u)) =
      (Cₛ L₁).d 1 0 (simplexChain (continuationUpperSide v)) := by
  change (Cₛ L₁).d 1 0 (squareSimplexChain (X := TopCat.of L₁) (continuationUpperSide u)) =
    (Cₛ L₁).d 1 0 (squareSimplexChain (X := TopCat.of L₁) (continuationUpperSide v))
  rw [d_squareSimplexChain_one, d_squareSimplexChain_one]
  have h (i : Fin 2) : (continuationUpperSide u).comp (simplexFace i) =
      (continuationUpperSide v).comp (simplexFace i) := by
    ext x
    change u.map (coordinate 1 (simplexFace i x), chordFinish) =
      v.map (coordinate 1 (simplexFace i x), chordFinish)
    fin_cases i
    · dsimp only
      exact (congrArg (fun s ↦ u.map (s, chordFinish))
        (coordinate_one_face_zero x)).trans ((u.atInput _).trans
          ((v.atInput _).symm.trans (congrArg (fun s ↦ v.map (s, chordFinish))
            (coordinate_one_face_zero x)).symm))
    · dsimp only
      exact (congrArg (fun s ↦ u.map (s, chordFinish))
        (coordinate_one_face_one x)).trans ((u.atOutput _).trans
          ((v.atOutput _).symm.trans (congrArg (fun s ↦ v.map (s, chordFinish))
            (coordinate_one_face_one x)).symm))
  rw [h 0, h 1]

private theorem continuation_ambient_boundary (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    (Cₛ M).d 2 1
        (simplexChain (u.map.comp lowerTriangle) - simplexChain (u.map.comp upperTriangle)) =
      squareSimplexChain (X := TopCat.of M) (u.map.comp (squareHorizontalEdge 0)) -
        squareSimplexChain (X := TopCat.of M) (u.map.comp (squareHorizontalEdge 1)) +
        (squareSimplexChain (X := TopCat.of M) (u.map.comp (squareVerticalEdge 1)) -
          squareSimplexChain (X := TopCat.of M) (u.map.comp (squareVerticalEdge 0))) := by
  change (Cₛ M).d 2 1 (squareSimplexChain (X := TopCat.of M) (u.map.comp squareLowerTriangle) -
    squareSimplexChain (X := TopCat.of M) (u.map.comp squareUpperTriangle)) = _
  rw [map_sub, d_squareSimplexChain_two, d_squareSimplexChain_two]
  simp only [ContinuousMap.comp_assoc, squareLowerTriangle_face_zero,
    squareLowerTriangle_face_one, squareLowerTriangle_face_two, squareUpperTriangle_face_zero,
    squareUpperTriangle_face_one, squareUpperTriangle_face_two]
  abel

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The labelled end data of an actual strip depend only on its two actual end maps, even when the data differ. This is an equality of chains, before passing to any area evaluation. -/
theorem ContinuationStrip.boundary_polygonClass_eq (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) u.polygonClass =
      PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) v.polygonClass := by
  let L := stripLabels L₀ L₁
  let f := labelledInclusion (TopCat.of M) L
  have hside (j : Bool) (l : (Cₛ (L j)).X 1) :
      (labelledChains (TopCat.of M) L).d 1 0 (PolygonClass.side (X := TopCat.of M) L j 1 l) =
        PolygonClass.side (X := TopCat.of M) L j 0 ((Cₛ (L j)).d 1 0 l) := by
    exact ConcreteCategory.congr_hom
      ((CategoryTheory.Limits.Sigma.ι (fun j ↦ Cₛ (L j)) j).comm 1 0) l
  have hlo {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
      f.f 1 (PolygonClass.side (X := TopCat.of M) L false 1 (simplexChain (continuationLowerSide w))) =
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 0)) := by
    rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
    change (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal L₀))) Zₘ).f 1
        (squareSimplexChain (X := TopCat.of L₀) (continuationLowerSide w)) = _
    rw [chainComplexMap_squareSimplexChain]
    rfl
  have hhi {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
      f.f 1 (PolygonClass.side (X := TopCat.of M) L true 1 (simplexChain (continuationUpperSide w))) =
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 1)) := by
    rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
    change (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal L₁))) Zₘ).f 1
        (squareSimplexChain (X := TopCat.of L₁) (continuationUpperSide w)) = _
    rw [chainComplexMap_squareSimplexChain]
    rfl
  have hend (j : ChordInterval) (hj : j = 0 ∨ j = 1) :
      u.map.comp (squareVerticalEdge j) = v.map.comp (squareVerticalEdge j) := by
    ext x
    rcases hj with rfl | rfl
    · exact (u.atOutput _).trans (v.atOutput _).symm
    · exact (u.atInput _).trans (v.atInput _).symm
  let c {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) : (Cₛ M).X 2 :=
    simplexChain (w.map.comp lowerTriangle) - simplexChain (w.map.comp upperTriangle)
  let l {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) : (labelledChains (TopCat.of M) L).X 1 :=
    PolygonClass.side (X := TopCat.of M) L false 1 (simplexChain (continuationLowerSide w)) -
      PolygonClass.side (X := TopCat.of M) L true 1 (simplexChain (continuationUpperSide w))
  have hinc {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) : f.f 1 (l w) =
      squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 0)) -
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 1)) :=
    (map_sub (f.f 1).hom _ _).trans (congrArg₂ (· - ·) (hlo w) (hhi w))
  have hdl {D₀ : ContinuationData form}
      (w : ContinuationStrip D₀ (fun _ ↦ L₀) (fun _ ↦ L₁) input output) : (labelledChains (TopCat.of M) L).d 1 0 (l w) =
      PolygonClass.side (X := TopCat.of M) L false 0
        ((Cₛ L₀).d 1 0 (simplexChain (continuationLowerSide w))) -
      PolygonClass.side (X := TopCat.of M) L true 0
        ((Cₛ L₁).d 1 0 (simplexChain (continuationUpperSide w))) :=
    (map_sub ((labelledChains (TopCat.of M) L).d 1 0).hom _ _).trans
      (congrArg₂ (· - ·) (hside false _) (hside true _))
  have hambient : (Cₛ M).d 2 1 (c u) - f.f 1 (l u) =
      (Cₛ M).d 2 1 (c v) - f.f 1 (l v) := by
    rw [hinc u, hinc v]
    dsimp only [c]
    rw [continuation_ambient_boundary, continuation_ambient_boundary,
      hend 0 (Or.inl rfl), hend 1 (Or.inr rfl)]
    abel
  have hlabel : (labelledChains (TopCat.of M) L).d 1 0 (l u) =
      (labelledChains (TopCat.of M) L).d 1 0 (l v) := by
    exact (hdl u).trans ((congrArg₂ (fun x y ↦
      PolygonClass.side (X := TopCat.of M) L false 0 x -
        PolygonClass.side (X := TopCat.of M) L true 0 y)
      (boundary_continuationLowerSide_eq u v) (boundary_continuationUpperSide_eq u v)).trans (hdl v).symm)
  change PolygonClass.boundary (X := TopCat.of M) L
      (PolygonClass.ofChains (X := TopCat.of M) L (c u) (l u)) =
    PolygonClass.boundary (X := TopCat.of M) L
      (PolygonClass.ofChains (X := TopCat.of M) L (c v) (l v))
  rw [PolygonClass.boundary_ofChains, PolygonClass.boundary_ofChains]
  exact congrArg₂ (fun x y ↦ inrX f 1 x + inlX f 0 1 rfl y) hambient hlabel


/-- The actual difference of two same-end continuation classes has zero labelled
end boundary, without any condition on their respective Floer data. -/
theorem ContinuationStrip.boundary_polygonClass_sub_eq_zero
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)
      (u.polygonClass - v.polygonClass) = 0 := by
  rw [map_sub, u.boundary_polygonClass_eq v, sub_self]

/-- An actual continuation and an ordinary strip with the same chords have the
same labelled end boundary. No equality between their Floer data is required. -/
theorem ContinuationStrip.boundary_polygonClass_eq_strip {D₀ : StripData form}
    {x y : HamiltonianChord D₀ L₀ L₁}
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val)
    (v : Strip D₀ x y) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) u.polygonClass =
      PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) v.polygonClass := by
  simpa only [Strip.toContinuation_polygonClass] using u.boundary_polygonClass_eq v.toContinuation

/-- The actual continuation-minus-reference difference is closed in the labelled
chain complex. This does not yet identify its Fredholm or Maslov index. -/
theorem ContinuationStrip.boundary_polygonClass_sub_strip_eq_zero {D₀ : StripData form}
    {x y : HamiltonianChord D₀ L₀ L₁}
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val)
    (v : Strip D₀ x y) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)
      (u.polygonClass - v.polygonClass) = 0 := by
  rw [map_sub, u.boundary_polygonClass_eq_strip v, sub_self]

end JainFirst.Floer
