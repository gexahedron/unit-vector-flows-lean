module

public import JainFirst.Floer.UnaryStripExpandedSides
public import JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripFullChart
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Strip

/-! The original filled unary polygon determines a literal native strip. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {d : PolygonDomain 1} {input output : HamiltonianChord D L₀ L₁}

variable (u : FilledPolygon (I := I) (explicitPolygonExpansion (polygonData D d))
  (unarySideSets L₀ L₁) (unaryEndPaths (D := D) (L₀ := L₀) (L₁ := L₁) input output))

local notation "P" => explicitPolygonExpansion (polygonData D d)

/-- The actual filled compactified map, on the actual native strip square. -/
def stripOfFilledPolygonMap : C(ChordInterval × ChordInterval, M) :=
  u.map.comp (expandedUnaryStripSlice d)

/-- On the finite strip, this reads exactly the original polygon solution. -/
theorem stripOfFilledPolygonMap_finite :
    EqOn (stripMap (stripOfFilledPolygonMap u))
      (u.solution.toFun ∘ unaryFullStripChart d) closedStrip := by
  intro p hp
  let t : ChordInterval := ⟨p.2, hp⟩
  have ht : chordParameter p.2 = t := projIcc_of_mem zero_le_one hp
  rw [stripMap, ht, stripOfFilledPolygonMap, ContinuousMap.comp_apply,
    expandedUnaryStripSlice_finite D d, u.map_eq]
  rfl

/-- The native strip obtained from a genuine filled unary polygon. -/
def stripOfFilledPolygon : Strip D input output where
  map := stripOfFilledPolygonMap u
  atOutput := by
    intro t
    rw [stripOfFilledPolygonMap, ContinuousMap.comp_apply, expandedUnaryStripSlice_output D d]
    change u.map (boundaryInclusion (boundaryArc ((P).beginAngle 0) ((P).endAngle 0)
      (reflectedChordParameter t))) = output.val t
    rw [u.map_end]
    have ht : chordParameter (1 - (reflectedChordParameter t : ℝ)) = t := by
      calc
        _ = reflectedChordParameter (reflectedChordParameter t) :=
          projIcc_of_mem zero_le_one (reflectedChordParameter (reflectedChordParameter t)).property
        _ = t := reflectedChordParameter_involutive t
    simpa only [ite_eq_left rfl, ite_true, ht] using
      (show unaryEndPaths input output 0 t = output.val t from rfl)
  atInput := by
    intro t
    rw [stripOfFilledPolygonMap, ContinuousMap.comp_apply, expandedUnaryStripSlice_input D d]
    change u.map (boundaryInclusion (boundaryArc ((P).beginAngle 1) ((P).endAngle 1) t)) =
      input.val t
    rw [u.map_end, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  atLower := by
    intro s
    obtain ⟨t,h⟩ := (expandedUnaryStripSlice_sides D d s).1
    rw [stripOfFilledPolygonMap, ContinuousMap.comp_apply, ← h]
    exact u.map_side 1 t
  atUpper := by
    intro s
    obtain ⟨t,h⟩ := (expandedUnaryStripSlice_sides D d s).2
    rw [stripOfFilledPolygonMap, ContinuousMap.comp_apply, ← h]
    exact u.map_side 0 t
  smooth := (u.solution.smooth.comp (unaryFullStripChart_contDiffOn d).contMDiffOn
    (unaryFullStripChart_bijOn d).mapsTo).congr
      (fun _ hp ↦ stripOfFilledPolygonMap_finite u hp)
  equation := (unaryMap_equation_iff D d u.solution.toFun (stripOfFilledPolygonMap u)
    u.solution.smooth (stripOfFilledPolygonMap_finite u)).1 u.solution.equation
  finiteEnergy := (unaryMap_finiteEnergy_iff D d u.solution.toFun (stripOfFilledPolygonMap u)
    u.solution.smooth (stripOfFilledPolygonMap_finite u)).1 u.solution.finiteEnergy

/-- Filling the compactified source introduces no change of energy. -/
theorem stripOfFilledPolygon_energy : (stripOfFilledPolygon u).energy = u.solution.energy :=
  (unaryMap_energy D d u.solution.toFun (stripOfFilledPolygonMap u)
    u.solution.smooth (stripOfFilledPolygonMap_finite u)).symm

end JainFirst.Floer.UnaryStrip
