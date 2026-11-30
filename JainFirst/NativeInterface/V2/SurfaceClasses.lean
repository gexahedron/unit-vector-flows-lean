module

public import JainFirst.NativeInterface.V2.Decorated
public import JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation

/-!
# Actual fundamental-chain realization for decorated surfaces

A relative class is not a free label on a solution. It is obtained from an oriented
cut square, its expanded map, actual labelled boundary paths and actual chord intervals.
A correction chain is allowed only in the square boundary, so subdivision cannot add
an interior sphere class. Opposite cut paths have identical images. These are explicit
realization obligations, not theorem fields in an assumed analytic theory.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.NativeInterface.V2

/-- Integral singular chains used by the native mapping cone. -/
abbrev SurfaceChains (X : Type) [TopologicalSpace X] :=
  SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) (ModuleCat.of ℤ ℤ)

/-- The oriented cut square used for both discs and annuli. -/
abbrev CutSquare := Floer.ChordInterval × Floer.ChordInterval

/-- Its four boundary edges. -/
def cutBoundary : Set CutSquare :=
  {q | q.1 = Floer.chordStart ∨ q.1 = Floer.chordFinish ∨
    q.2 = Floer.chordStart ∨ q.2 = Floer.chordFinish}

/-- The canonical oriented two-chain on the square, with the native triangle signs. -/
def cutFundamental : ↥((SurfaceChains CutSquare).X 2) :=
  Floer.simplexChain Floer.lowerTriangle - Floer.simplexChain Floer.upperTriangle

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : SurfaceProblem (I := I) (M := M) (O := O))

/-- A genuine labelled boundary path, together with its cut-square source path. -/
structure LabelledSurfacePath where
  /-- Brane label. -/
  label : O
  /-- Signed multiplicity in the oriented boundary. -/
  multiplicity : ℤ
  /-- Actual source path. -/
  source : C(StdSimplex ℝ (Fin 2), CutSquare)
  /-- Actual lifted target path on this brane. -/
  target : C(StdSimplex ℝ (Fin 2), L label)

/-- Coordinate and chain data of the expansion of one native solution. -/
structure ExpandedSurfaceData where
  /-- Expanded continuous map on the cut square. -/
  map : C(CutSquare, M)
  /-- Source parametrization before expansion, collapsed at the chord intervals. -/
  parameter : ℝ × ℝ → ℂ
  /-- A single cut path; its two copies have the same target image. -/
  cut : C(Floer.ChordInterval, ℂ)
  /-- Actual labelled sides. -/
  sides : List (LabelledSurfacePath (M := M) (O := O) (L := L))
  /-- Chord intervals, with signed multiplicity and end label. -/
  ends : List (ℤ × (Fin P.endCount × C(StdSimplex ℝ (Fin 2), CutSquare)))
  /-- Paired opposite cut paths. -/
  seams : List (C(StdSimplex ℝ (Fin 2), CutSquare) ×
    C(StdSimplex ℝ (Fin 2), CutSquare))
  /-- Subdivision correction confined to the source boundary. -/
  correction : ↥((SurfaceChains cutBoundary).X 2)

/-- The actual oriented source two-chain, with boundary-only subdivision correction. -/
def ExpandedSurfaceData.sourceChain (c : ExpandedSurfaceData (L := L) P) :
    ↥((SurfaceChains CutSquare).X 2) :=
  cutFundamental -
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      cutBoundary))) (ModuleCat.of ℤ ℤ)).f 2 c.correction

/-- The canonical mapping-cone class of this expanded map. -/
@[no_expose] def ExpandedSurfaceData.class (c : ExpandedSurfaceData (L := L) P) :
    RelativeClass L := by
  let source : ↥((SurfaceChains M).X 2) :=
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom c.map))
      (ModuleCat.of ℤ ℤ)).f 2 (c.sourceChain P)
  let boundary : ↥((JainFirst.labelledChains (TopCat.of M) L).X 1) :=
    (c.sides.map (fun a ↦ a.multiplicity •
      (JainFirst.PolygonClass.side (X := TopCat.of M) L a.label 1).hom
        (Floer.simplexChain a.target))).sum
  exact JainFirst.PolygonClass.ofChains (X := TopCat.of M) L source boundary

/-- The source has degree one, has positive orientation on its interior, realizes the
native map, and its full oriented boundary is exactly sides, chords and cancelling cuts.
There is no independent integral-class or energy label on the solution. -/
def ExpandedSurfaceData.Realized (c : ExpandedSurfaceData (L := L) P)
    (u : P.Solutions (form := form) (L := L)) : Prop :=
  let interiorSquare := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  Function.Injective c.cut ∧
    ContDiffOn ℝ ∞ (fun t ↦ c.cut (Floer.chordParameter t)) (Icc (0 : ℝ) 1) ∧
    BijOn c.parameter interiorSquare (P.interior \ range c.cut) ∧
    ContDiffOn ℝ ∞ c.parameter interiorSquare ∧
    (∀ q ∈ interiorSquare,
      0 < (fderiv ℝ (fun q ↦ ((c.parameter q).re, (c.parameter q).im)) q).toLinearMap.det) ∧
    (∀ q : CutSquare, ((q.1 : ℝ), (q.2 : ℝ)) ∈ interiorSquare →
      c.map q = u.val (c.parameter (q.1, q.2))) ∧
    (∀ a ∈ c.sides, ∀ t,
      c.map (a.source t) = a.target t ∧
      c.parameter ((a.source t).1, (a.source t).2) ∈ P.side a.label) ∧
    (∀ e ∈ c.ends, ∀ t,
      c.map (e.2.2 t) = P.ends e.2.1
        ⟨t.weights 1, t.weights_nonneg 1, t.weights_apply_le_one 1⟩) ∧
    (∀ e ∈ c.seams, ∀ t, c.map (e.1 t) = c.map (e.2 t)) ∧
    (SurfaceChains CutSquare).d 2 1 (c.sourceChain P) =
      (c.sides.map (fun a ↦ a.multiplicity • Floer.simplexChain a.source)).sum +
      (c.ends.map (fun e ↦ e.1 • Floer.simplexChain e.2.2)).sum +
      (c.seams.map (fun e ↦ Floer.simplexChain e.1 - Floer.simplexChain e.2)).sum

/-- A class map on the native quotient is accepted only with actual fundamental chains. -/
def SurfaceClassRealization
    (classOf : SurfaceModuli (form := form) (L := L) P → RelativeClass L) : Prop :=
  ∀ u : P.Solutions (form := form) (L := L),
    ∃ c : ExpandedSurfaceData (L := L) P,
      c.Realized (form := form) P u ∧ classOf (Quotient.mk _ u) = c.class P

end JainFirst.NativeInterface.V2
