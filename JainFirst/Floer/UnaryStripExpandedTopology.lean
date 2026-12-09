module

public import JainFirst.Floer.UnaryStripExpandedEnds
import all JainFirst.Floer.UnaryStripExpandedEnds
import Mathlib.Topology.ContinuousMap.Compact

/-! Continuity of the literal compactified unary map with moving marks. -/

public noncomputable section

open Function Set
open scoped Topology

namespace JainFirst.Floer.UnaryStrip

local notation "Square" => ChordInterval × ChordInterval

/-- Pullback of the same filled map through the actual marked source is jointly
continuous in the mark angles and in the original compact-open map. -/
theorem continuous_comp_expandedUnaryStripSlice {A M : Type}
    [TopologicalSpace A] [TopologicalSpace M]
    {d : A → PolygonDomain 1} (hd : Continuous d)
    {u : A → C(closedDisc,M)} (hu : Continuous u) :
    Continuous (fun a ↦ (u a).comp (expandedUnaryStripSlice (d a))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hsrc : Continuous (fun p : A × Square ↦ expandedUnaryStripMap (d p.1,p.2)) :=
    expandedUnaryStripMap.continuous.comp ((hd.comp continuous_fst).prodMk continuous_snd)
  change Continuous (fun p : A × Square ↦ u p.1 (expandedUnaryStripMap (d p.1,p.2)))
  exact continuous_eval.comp ((hu.comp continuous_fst).prodMk hsrc)

end JainFirst.Floer.UnaryStrip
