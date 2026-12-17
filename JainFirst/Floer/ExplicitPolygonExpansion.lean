module

public import JainFirst.Floer.ExplicitPolygonExpansionTopology
public import JainFirst.DiscBoundaryExpansionEndLimit
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.DiscBoundaryExpansionEmbedding

/-!
# Initial polygon expansions

Every actual polygon datum has an explicit expanded source. The construction
uses its original punctured disc and original end charts, and replaces each
puncture with its complete, correctly oriented chord interval.
-/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

open DiscBoundaryExpansion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}

/-- The explicit expanded source for any polygon datum, in every arity. -/
def explicitPolygonExpansion (D : PolygonData d form) : PolygonExpansion D where
  beginAngle := DiscBoundaryExpansion.beginAngle d
  endAngle := DiscBoundaryExpansion.endAngle d
  angleRange := DiscBoundaryExpansion.angleRange d
  ordered := fun _ _ hij ↦ endAngle_lt_beginAngle d hij
  embed := expandedSourceMap d
  isEmbedding := isEmbedding_expandedSourceMap d
  range_embed := range_expandedSourceMap_boundaryArc d
  side_embed := by
    intro i
    simpa only [expandedSourceMap_coe, expandedSideLowerAngle, previousIndex] using
      expandPoint_image_side_subtype d i
  endLimit := fun i ↦ expandPoint_endLimit_of_embed d i (D.endChart i)
    (expandedSourceMap d) (expandedSourceMap_coe d)

theorem polygonExpansion_nonempty (D : PolygonData d form) : Nonempty (PolygonExpansion D) :=
  ⟨explicitPolygonExpansion D⟩

@[simp] theorem explicitPolygonExpansion_embed (D : PolygonData d form) (z : d.surface) :
    ((explicitPolygonExpansion D).embed z : ℂ) = expandPoint d z := by
  unfold explicitPolygonExpansion
  exact expandedSourceMap_coe d z

end JainFirst.Floer
