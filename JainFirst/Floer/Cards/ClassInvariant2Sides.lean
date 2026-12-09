module

public import JainFirst.Floer.PolygonFilling
public import Mathlib.Analysis.Convex.Contractible
import all JainFirst.Floer.PolygonFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Contractibility of the labelled side arcs

The closed side arcs in a `PolygonExpansion` have angular length strictly between zero and
one turn. Their parametrizations are embeddings, so each side is homeomorphic to the unit
interval. This supplies the degree-one exactness used in the labelled cone comparison.
-/

public noncomputable section

open Complex Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

/-- A boundary arc shorter than a full turn, with positive angular length, is injective. -/
theorem boundaryArc_injective {a b : ℝ} (hab : a < b) (hlen : b - a < 2 * Real.pi) :
    Injective (boundaryArc a b) := by
  intro s t hst
  have hs : a + (b - a) * (s : ℝ) ∈ Icc a b := by
    constructor <;> nlinarith [s.property.1, s.property.2]
  have ht : a + (b - a) * (t : ℝ) ∈ Icc a b := by
    constructor <;> nlinarith [t.property.1, t.property.2]
  have heq : Circle.exp (a + (b - a) * (s : ℝ)) =
      Circle.exp (a + (b - a) * (t : ℝ)) := by
    apply Subtype.ext
    exact congrArg Subtype.val hst
  have hangle := Circle.exp_injOn_Icc hlen hs ht heq
  apply Subtype.ext
  nlinarith

/-- A positive boundary arc shorter than a full turn is an embedding. -/
theorem isEmbedding_boundaryArc {a b : ℝ} (hab : a < b)
    (hlen : b - a < 2 * Real.pi) : IsEmbedding (boundaryArc a b) :=
  ((boundaryArc a b).continuous.isClosedEmbedding (boundaryArc_injective hab hlen)).isEmbedding

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

/-- Every labelled side of an expansion has positive angular length less than one turn. -/
theorem PolygonExpansion.sideArc_angleBounds (P : PolygonExpansion D) (i : Fin (n + 1)) :
    let a := if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
      else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    a < P.beginAngle i ∧ P.beginAngle i - a < 2 * Real.pi := by
  dsimp only
  by_cases hi : i.val = 0
  · have hiz : i = 0 := Fin.ext hi
    subst i
    simp only [Fin.val_zero, ↓reduceIte]
    have hlast : P.beginAngle 0 < P.endAngle (Fin.last n) := by
      by_cases hn : (0 : Fin (n + 1)) = Fin.last n
      · simpa only [← hn] using (P.angleRange 0).2.1
      · have hlt : (0 : Fin (n + 1)) < Fin.last n :=
          lt_of_le_of_ne (Fin.zero_le _) hn
        exact ((P.angleRange 0).2.1.trans (P.ordered _ _ hlt)).trans
          (P.angleRange (Fin.last n)).2.1
    constructor <;> linarith [(P.angleRange 0).1, (P.angleRange (Fin.last n)).2.2]
  · simp only [hi, ↓reduceIte]
    let j : Fin (n + 1) := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hji : j < i := by
      change i.val - 1 < i.val
      omega
    have hj0 : 0 ≤ P.endAngle j :=
      (P.angleRange j).1.trans (P.angleRange j).2.1.le
    exact ⟨P.ordered j i hji, by linarith [(P.angleRange i).2.2, (P.angleRange i).2.1]⟩

/-- The labelled closed side arc is a subset of the compactified source. -/
@[expose]
def PolygonExpansion.sideSet (P : PolygonExpansion D) (i : Fin (n + 1)) : Set closedDisc :=
  range (boundaryInclusion.comp (P.sideArc i))

/-- The parametrization of a labelled side, with values in that side. -/
@[expose]
def PolygonExpansion.sideParam (P : PolygonExpansion D) (i : Fin (n + 1)) :
    C(ChordInterval, P.sideSet i) :=
  ⟨fun t ↦ ⟨boundaryInclusion (P.sideArc i t), ⟨t, rfl⟩⟩,
    (boundaryInclusion.continuous.comp (P.sideArc i).continuous).subtype_mk _⟩

/-- The side parametrization is a homeomorphism from the unit interval to its image. -/
def PolygonExpansion.sideHomeomorph (P : PolygonExpansion D) (i : Fin (n + 1)) :
    ChordInterval ≃ₜ P.sideSet i := by
  have hbounds := P.sideArc_angleBounds i
  have hi : Injective (boundaryInclusion.comp (P.sideArc i)) := by
    intro s t h
    apply boundaryArc_injective hbounds.1 hbounds.2
    exact Subtype.ext (congrArg (fun z : closedDisc ↦ (z : ℂ)) h)
  exact (boundaryInclusion.continuous.comp (P.sideArc i).continuous).isClosedEmbedding hi
    |>.isEmbedding.toHomeomorph

/-- The labelled sides of the expanded disc are contractible. -/
instance PolygonExpansion.contractibleSpace_sideSet (P : PolygonExpansion D)
    (i : Fin (n + 1)) : ContractibleSpace (P.sideSet i) := by
  have : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (P.sideHomeomorph i).symm.contractibleSpace

/-- The compactified source disc is contractible. -/
instance contractibleSpace_closedDisc : ContractibleSpace closedDisc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

end JainFirst.Floer
