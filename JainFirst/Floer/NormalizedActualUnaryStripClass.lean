module

public import JainFirst.Floer.NormalizedUnarySquare
public import JainFirst.Floer.SignedSquareStationary
public import JainFirst.Floer.UnaryStripExpandedSides
public import JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.PolygonFilling

/-! The class of the actual expanded marked unary polygon is the signed
class of its physical compactified strip. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (d : PolygonDomain 1)
  (L : O → Set M) (label : Fin 2 → O) {chord : Fin 2 → C(ChordInterval,M)}

/-- The normalized native class uses the actual filled map and the exact
physical unary strip chart on its expanded source. -/
theorem normalizedActualUnaryClass_eq_signedSquare
    (u : FilledPolygon (I := I) (explicitPolygonExpansion (polygonData D d)) (L ∘ label) chord) :
    u.normalizedPolygonClassWithLabels L label =
      signedSquareClass L (label 1) (label 0) (u.map.comp (expandedUnaryStripSlice d))
        (fun s ↦ u.map_mem_label_of_mem_sideSet L label 1
          (expandedUnaryStripSlice_sides D d s).1)
        (fun s ↦ u.map_mem_label_of_mem_sideSet L label 0
          (expandedUnaryStripSlice_sides D d s).2) :=
  u.normalizedPolygonClassWithLabels_eq_signedSquare L label (expandedUnaryStripSlice d)
    (expandedUnaryStripSlice_output D d) (expandedUnaryStripSlice_input D d)
    (fun s ↦ (expandedUnaryStripSlice_sides D d s).1)
    (fun s ↦ (expandedUnaryStripSlice_sides D d s).2)

/-- The normalized class of a genuinely stationary filled unary main is zero. -/
theorem normalizedActualUnaryClass_eq_zero_of_stationary
    (u : FilledPolygon (I := I) (explicitPolygonExpansion (polygonData D d)) (L ∘ label) chord)
    (h : ∀ s : ℝ, ∀ t : ChordInterval,
      u.solution.toFun (unaryFullStripChart d (s,t)) = chord 0 t) :
    u.normalizedPolygonClassWithLabels L label = 0 := by
  let F := u.map.comp (expandedUnaryStripSlice d)
  let T : C(ChordInterval × ChordInterval, ChordInterval) := ContinuousMap.snd
  have he : F = (chord 0).comp T := by
    apply compactStripMap_ext
    intro s t
    change u.map (expandedUnaryStripSlice d (stripParameter s,t)) = chord 0 t
    rw [expandedUnaryStripSlice_finite D d, u.map_eq]
    exact h s t
  exact u.normalizedPolygonClassWithLabels_eq_zero_of_stationarySquare L label
    (expandedUnaryStripSlice d) (expandedUnaryStripSlice_output D d)
    (expandedUnaryStripSlice_input D d)
    (fun s ↦ (expandedUnaryStripSlice_sides D d s).1)
    (fun s ↦ (expandedUnaryStripSlice_sides D d s).2)
    (fun s t ↦ congrArg (fun f : C(ChordInterval × ChordInterval, M) ↦ f (s,t)) he)

end JainFirst.Floer.UnaryStrip
