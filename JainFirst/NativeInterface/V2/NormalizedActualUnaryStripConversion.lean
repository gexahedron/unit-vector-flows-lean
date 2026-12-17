module

public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
public import JainFirst.Floer.UnaryStripOfFilledPolygon
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripOfFilledPolygon
import all JainFirst.Floer.PolygonFilling

/-! The normalized comparison applies to the strip constructed from the
actual filled unary map and preserves its original energy and values. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (a b : O) {input output : D.Generators a b}
  (d : PolygonDomain 1)

local notation "Q" => UnaryStrip.polygonData (D.pairData a b) d
local notation "P" => explicitPolygonExpansion Q
local notation "chords" => unaryEndPaths input output

omit [MetricSpace M] in
private theorem unarySideSets_eq_labels :
    (L ∘ ![b,a]) = unarySideSets (L a) (L b) := by
  funext i
  fin_cases i <;> rfl

private theorem castUnaryFilled_readback {Q' : PolygonData d form}
    {P' : PolygonExpansion Q'} {L₁ L₂ : Fin 2 → Set M}
    {ends : Fin 2 → C(ChordInterval,M)}
    (h : L₁ = L₂) (u : FilledPolygon P' L₁ ends) :
    let v := cast (congrArg (fun A ↦ FilledPolygon P' A ends) h) u
    v.map = u.map ∧ v.solution.energy = u.solution.energy ∧
      v.solution.toFun = u.solution.toFun := by
  subst L₂
  exact ⟨rfl,rfl,rfl⟩

/-- The actual filled unary class agrees with the signed class of the strip
constructed from this very filled map. -/
theorem exists_normalizedActualUnaryStrip
    (u : FilledPolygon P (L ∘ ![b,a]) chords) :
    ∃ v : Strip input output,
      v.map = u.map.comp (expandedUnaryStripSlice d) ∧
      v.energy = u.solution.energy ∧
      u.normalizedPolygonClassWithLabels L ![b,a] = stripClassWithLabels D a b v ∧
      EqOn (stripMap v.map) (u.solution.toFun ∘ unaryFullStripChart d) closedStrip := by
  let c := cast (congrArg (fun A ↦ FilledPolygon P A chords)
    (unarySideSets_eq_labels (L := L) a b)) u
  obtain ⟨hcMap, hcEnergy, hcPhysical⟩ :=
    castUnaryFilled_readback d (unarySideSets_eq_labels (L := L) a b) u
  change c.map = u.map at hcMap
  change c.solution.energy = u.solution.energy at hcEnergy
  change c.solution.toFun = u.solution.toFun at hcPhysical
  let v := stripOfFilledPolygon c
  have hv : v.map = u.map.comp (expandedUnaryStripSlice d) := by
    change c.map.comp (expandedUnaryStripSlice d) = _
    rw [hcMap]
  have hPhysical := stripOfFilledPolygonMap_finite c
  change EqOn (stripMap v.map) (c.solution.toFun ∘ unaryFullStripChart d) closedStrip at hPhysical
  rw [hcPhysical] at hPhysical
  refine ⟨v, hv, (stripOfFilledPolygon_energy c).trans hcEnergy, ?_, hPhysical⟩
  exact normalizedActualUnaryClass_eq_stripClassWithLabels D a b d u v hv

/-- An actual zero-energy unary main has zero normalized class. -/
theorem normalizedActualUnaryClass_eq_zero_of_zeroEnergy
    (u : FilledPolygon P (L ∘ ![b,a]) chords) (h : u.solution.energy = 0) :
    u.normalizedPolygonClassWithLabels L ![b,a] = 0 := by
  obtain ⟨v,_,he,_,hmap⟩ := exists_normalizedActualUnaryStrip D a b d u
  have hn := v.not_nonstationary_of_energy_eq_zero (he.trans h)
  apply UnaryStrip.normalizedActualUnaryClass_eq_zero_of_stationary (D.pairData a b) d L ![b,a] u
  intro s t
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have hz : (s, (t : ℝ)) ∈ closedStrip := t.property
  have hv := v.stripMap_eq_chord_of_not_nonstationary hn true (s, (t : ℝ))
  change u.solution.toFun (unaryFullStripChart d (s,t)) = output.val t
  refine (hmap hz).symm.trans ?_
  simpa only [ite_true, ht] using hv

end JainFirst.NativeInterface.V2
