module

public import JainFirst.StripCompactnessRelativeCyclesCore
public import JainFirst.Floer.StripClassCore
public import JainFirst.StripRelativeClassSquareCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# Same-endpoint strips and closed labelled classes

The actual two-triangle class of a Hamiltonian strip has end data determined by
its chords. Consequently the difference of two strips with the same chords is
a sum of single-label relative classes when ambient first homology vanishes.
The Hamiltonian and the target complex structure may depend on time.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

private theorem coordinate_one_face_zero (x : StdSimplex ℝ (Fin 1)) :
    coordinate 1 (simplexFace 0 x) = chordFinish := by
  apply Subtype.ext
  exact (StdSimplex.weights_map_succAbove_of_eq
    (show (0 : Fin 2).succAbove 0 = 1 from rfl) x).trans (by simp)

private theorem coordinate_one_face_one (x : StdSimplex ℝ (Fin 1)) :
    coordinate 1 (simplexFace 1 x) = chordStart := by
  apply Subtype.ext
  exact StdSimplex.weights_map_succAbove_self (1 : Fin 2) x

private theorem boundary_lowerSide_eq (u v : Strip D input output) :
    (Cₛ L₀).d 1 0 (simplexChain (lowerSide u)) =
      (Cₛ L₀).d 1 0 (simplexChain (lowerSide v)) := by
  change (Cₛ L₀).d 1 0 (squareSimplexChain (X := TopCat.of L₀) (lowerSide u)) =
    (Cₛ L₀).d 1 0 (squareSimplexChain (X := TopCat.of L₀) (lowerSide v))
  rw [d_squareSimplexChain_one, d_squareSimplexChain_one]
  have h (i : Fin 2) : (lowerSide u).comp (simplexFace i) =
      (lowerSide v).comp (simplexFace i) := by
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

private theorem boundary_upperSide_eq (u v : Strip D input output) :
    (Cₛ L₁).d 1 0 (simplexChain (upperSide u)) =
      (Cₛ L₁).d 1 0 (simplexChain (upperSide v)) := by
  change (Cₛ L₁).d 1 0 (squareSimplexChain (X := TopCat.of L₁) (upperSide u)) =
    (Cₛ L₁).d 1 0 (squareSimplexChain (X := TopCat.of L₁) (upperSide v))
  rw [d_squareSimplexChain_one, d_squareSimplexChain_one]
  have h (i : Fin 2) : (upperSide u).comp (simplexFace i) =
      (upperSide v).comp (simplexFace i) := by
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

private theorem strip_ambient_boundary (u : Strip D input output) :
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
/-- The labelled end data of an actual strip depend only on its two Hamiltonian
chords. This is an equality of chains, before passing to any area evaluation. -/
theorem Strip.boundary_polygonClass_eq (u v : Strip D input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) u.polygonClass =
      PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) v.polygonClass := by
  let L := stripLabels L₀ L₁
  let f := labelledInclusion (TopCat.of M) L
  have hside (j : Bool) (l : (Cₛ (L j)).X 1) :
      (labelledChains (TopCat.of M) L).d 1 0 (PolygonClass.side (X := TopCat.of M) L j 1 l) =
        PolygonClass.side (X := TopCat.of M) L j 0 ((Cₛ (L j)).d 1 0 l) := by
    exact ConcreteCategory.congr_hom
      ((CategoryTheory.Limits.Sigma.ι (fun j ↦ Cₛ (L j)) j).comm 1 0) l
  have hlo (w : Strip D input output) :
      f.f 1 (PolygonClass.side (X := TopCat.of M) L false 1 (simplexChain (lowerSide w))) =
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 0)) := by
    rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
    change (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal L₀))) Zₘ).f 1
        (squareSimplexChain (X := TopCat.of L₀) (lowerSide w)) = _
    rw [chainComplexMap_squareSimplexChain]
    rfl
  have hhi (w : Strip D input output) :
      f.f 1 (PolygonClass.side (X := TopCat.of M) L true 1 (simplexChain (upperSide w))) =
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 1)) := by
    rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
    change (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal L₁))) Zₘ).f 1
        (squareSimplexChain (X := TopCat.of L₁) (upperSide w)) = _
    rw [chainComplexMap_squareSimplexChain]
    rfl
  have hend (j : ChordInterval) (hj : j = 0 ∨ j = 1) :
      u.map.comp (squareVerticalEdge j) = v.map.comp (squareVerticalEdge j) := by
    ext x
    rcases hj with rfl | rfl
    · exact (u.atOutput _).trans (v.atOutput _).symm
    · exact (u.atInput _).trans (v.atInput _).symm
  let c (w : Strip D input output) : (Cₛ M).X 2 :=
    simplexChain (w.map.comp lowerTriangle) - simplexChain (w.map.comp upperTriangle)
  let l (w : Strip D input output) : (labelledChains (TopCat.of M) L).X 1 :=
    PolygonClass.side (X := TopCat.of M) L false 1 (simplexChain (lowerSide w)) -
      PolygonClass.side (X := TopCat.of M) L true 1 (simplexChain (upperSide w))
  have hinc (w : Strip D input output) : f.f 1 (l w) =
      squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 0)) -
        squareSimplexChain (X := TopCat.of M) (w.map.comp (squareHorizontalEdge 1)) :=
    (map_sub (f.f 1).hom _ _).trans (congrArg₂ (· - ·) (hlo w) (hhi w))
  have hdl (w : Strip D input output) : (labelledChains (TopCat.of M) L).d 1 0 (l w) =
      PolygonClass.side (X := TopCat.of M) L false 0
        ((Cₛ L₀).d 1 0 (simplexChain (lowerSide w))) -
      PolygonClass.side (X := TopCat.of M) L true 0
        ((Cₛ L₁).d 1 0 (simplexChain (upperSide w))) :=
    (map_sub ((labelledChains (TopCat.of M) L).d 1 0).hom _ _).trans
      (congrArg₂ (· - ·) (hside false _) (hside true _))
  have hambient : (Cₛ M).d 2 1 (c u) - f.f 1 (l u) =
      (Cₛ M).d 2 1 (c v) - f.f 1 (l v) := by
    rw [hinc u, hinc v]
    dsimp only [c]
    rw [strip_ambient_boundary, strip_ambient_boundary,
      hend 0 (Or.inl rfl), hend 1 (Or.inr rfl)]
    abel
  have hlabel : (labelledChains (TopCat.of M) L).d 1 0 (l u) =
      (labelledChains (TopCat.of M) L).d 1 0 (l v) := by
    exact (hdl u).trans ((congrArg₂ (fun x y ↦
      PolygonClass.side (X := TopCat.of M) L false 0 x -
        PolygonClass.side (X := TopCat.of M) L true 0 y)
      (boundary_lowerSide_eq u v) (boundary_upperSide_eq u v)).trans (hdl v).symm)
  change PolygonClass.boundary (X := TopCat.of M) L
      (PolygonClass.ofChains (X := TopCat.of M) L (c u) (l u)) =
    PolygonClass.boundary (X := TopCat.of M) L
      (PolygonClass.ofChains (X := TopCat.of M) L (c v) (l v))
  rw [PolygonClass.boundary_ofChains, PolygonClass.boundary_ofChains]
  exact congrArg₂ (fun x y ↦ inrX f 1 x + inlX f 0 1 rfl y) hambient hlabel

end JainFirst.Floer
