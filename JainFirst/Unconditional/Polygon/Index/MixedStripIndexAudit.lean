module

public import JainFirst.NativeInterface.V2.OrdinaryStripIndex
public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Unconditional.Polygon.Index.SelectedGraphWindingComparison
public import JainFirst.Unconditional.Polygon.Index.SelectedMixedIndexChange
public import JainFirst.Unconditional.Polygon.Index.SelectedMixedStripIndex

/-! Axiom audit for the full, sliced and relative ordinary strip indices. -/

/-- info: 'JainFirst.NativeInterface.V2.StripChart.Realized.fullIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.StripChart.Realized.fullIndex_pos

/-- info: 'JainFirst.NativeInterface.V2.nonstationary_of_distinct_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.nonstationary_of_distinct_chords

/-- info: 'JainFirst.Unconditional.Polygon.Index.roundGraphWinding_eq_graphPolygonMaslov_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Index.roundGraphWinding_eq_graphPolygonMaslov_of_closed

/-- info: 'JainFirst.Unconditional.Polygon.Index.exists_selectedMixedStripChart_exactIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Index.exists_selectedMixedStripChart_exactIndex

/-- info: 'JainFirst.Unconditional.Polygon.Index.exists_stripSectionChart_index_eq_selectedRawClassIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Index.exists_stripSectionChart_index_eq_selectedRawClassIndex

/-- info: 'JainFirst.Unconditional.Polygon.Index.selectedStripIndex_sub_eq_closedWinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Index.selectedStripIndex_sub_eq_closedWinding

/-- info: 'JainFirst.Unconditional.Polygon.Index.selectedStripClosedClassDifference_winding_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Index.selectedStripClosedClassDifference_winding_eq_disc

/-- info: 'JainFirst.Native.StripAnalysis.stripEuclidean_index_difference_eq_closedLabelledWinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripEuclidean_index_difference_eq_closedLabelledWinding

/-- info: 'JainFirst.Pairwise.nativeStageBrane_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeStageBrane_valid
