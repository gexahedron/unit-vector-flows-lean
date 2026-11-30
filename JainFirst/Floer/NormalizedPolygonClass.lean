module

public import JainFirst.Floer.ChordReversalChains
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.PolygonFilling
import all JainFirst.RelativeEvaluation

/-! The coned class uses positively parametrized boundary arcs. Subtracting the
output reversal chain gives the signed class used by strip and cap conventions. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}
  {D : PolygonData d form} {P : PolygonExpansion D}
  (L : O → Set M) (label : Fin (n + 1) → O)
  {chord : Fin (n + 1) → C(ChordInterval, M)}
  (u : FilledPolygon P (L ∘ label) chord)

local notation "Ambient" => TopCat.of M
local notation "incl" => labelledInclusion Ambient L

/-- The actual filled polygon class with the output chord written with a
negative coefficient on its forward parametrization. -/
def FilledPolygon.normalizedPolygonClassWithLabels : PolygonClass Ambient L :=
  u.polygonClassWithLabels L label - outputReversalClass L (chord 0)

/-- Recover the raw coned class by adding the literal output correction. -/
theorem FilledPolygon.polygonClassWithLabels_eq_normalized_add :
    u.polygonClassWithLabels L label =
      u.normalizedPolygonClassWithLabels L label + outputReversalClass L (chord 0) := by
  unfold FilledPolygon.normalizedPolygonClassWithLabels
  abel

/-- The actual endpoint convention for every arity. The side endpoints
in the labelled cone are exactly those of the original coned polygon. -/
theorem FilledPolygon.normalizedPolygonClassWithLabels_boundary :
    PolygonClass.boundary (X := Ambient) L (u.normalizedPolygonClassWithLabels L label) =
      inrX incl 1 ((∑ i : Fin n, simplexChain ((chord i.succ).comp orientedEdge)) -
        simplexChain ((chord 0).comp orientedEdge)) +
      inlX incl 0 1 rfl
        (∑ i, PolygonClass.side (X := Ambient) L (label i) 0
          (simplexChain (ContinuousMap.const _ (u.sideMap i 1)) -
            simplexChain (ContinuousMap.const _ (u.sideMap i 0)))) := by
  have hOutput : u.map.comp (boundaryInclusion.comp
      ((boundaryArc (P.beginAngle 0) (P.endAngle 0)).comp orientedEdge)) =
        (reverseChord (chord 0)).comp orientedEdge := by
    ext q
    change u.map (boundaryInclusion (boundaryArc (P.beginAngle 0) (P.endAngle 0)
      (orientedEdge q))) = reverseChord (chord 0) (orientedEdge q)
    rw [u.map_end, ite_eq_left rfl, reverseChord_apply]
    apply congrArg (chord 0)
    exact projIcc_of_mem zero_le_one (unitInterval.symm (orientedEdge q)).property
  have hInput (i : Fin n) : u.map.comp (boundaryInclusion.comp
      ((boundaryArc (P.beginAngle i.succ) (P.endAngle i.succ)).comp orientedEdge)) =
        (chord i.succ).comp orientedEdge := by
    ext q
    change u.map (boundaryInclusion (boundaryArc (P.beginAngle i.succ) (P.endAngle i.succ)
      (orientedEdge q))) = chord i.succ (orientedEdge q)
    rw [u.map_end, ite_eq_right (Fin.succ_ne_zero i)]
  rw [FilledPolygon.normalizedPolygonClassWithLabels, map_sub,
    u.polygonClassWithLabels_eq_conedClass L label,
    P.boundary_conedClass L label u.map u.sideMap (fun _ _ ↦ rfl),
    outputReversalClass_boundary, Fin.sum_univ_succ, hOutput]
  simp only [hInput, map_add, map_sub]
  abel_nf
  ac_rfl

/-- The signed class uses the original evaluation and the inverse of its
output reversal factor. -/
theorem FilledPolygon.normalizedPolygonClassWithLabels_weight {K : Type} [Field K]
    (w : PolygonClass Ambient L →+ Additive Kˣ) :
    (w (u.normalizedPolygonClassWithLabels L label)).toMul =
      (w (u.polygonClassWithLabels L label)).toMul *
        ((w (outputReversalClass L (chord 0))).toMul)⁻¹ := by
  rw [FilledPolygon.normalizedPolygonClassWithLabels, map_sub, toMul_sub, div_eq_mul_inv]

end JainFirst.Floer
