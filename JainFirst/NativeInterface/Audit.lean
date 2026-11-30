module

public import JainFirst.NativeInterface.All

/-!
# Exact signatures and axiom audit for the frozen interface

This audit prints the actual statements and dependencies of the adapters. It does not
assert any of the analytic acceptance propositions. No root audit is modified.
-/

public noncomputable section

#check @JainFirst.NativeInterface.polygon_solves
#check @JainFirst.NativeInterface.matchesEnds_iff
#check @JainFirst.NativeInterface.nondegeneratePair_zero
#check @JainFirst.NativeInterface.polygonNorm_eq
#check @JainFirst.NativeInterface.Coherent.matchesEnds
#check @JainFirst.NativeInterface.twistedWeight_add
#check @JainFirst.NativeInterface.twistedWeight_of_class_sum
#check @JainFirst.NativeInterface.twistedWeight_disc
#check @JainFirst.NativeInterface.fredholmIndex_of_capping
#check @JainFirst.NativeInterface.allIndexRegularity_of_universal
#check @JainFirst.NativeInterface.bubbleInclusive_of_compactification

#check @JainFirst.NativeInterface.CoherentDataAcceptance
#check @JainFirst.NativeInterface.CoherentRegularityAcceptance
#check @JainFirst.NativeInterface.FredholmIndexAcceptance
#check @JainFirst.NativeInterface.NativeChartCoverageAcceptance
#check @JainFirst.NativeInterface.NativeRegularityAcceptance
#check @JainFirst.NativeInterface.AllIndexRegularityAcceptance
#check @JainFirst.NativeInterface.StableExtractionAcceptance
#check @JainFirst.NativeInterface.BoundaryExhaustionAcceptance
#check @JainFirst.NativeInterface.CompactificationAcceptance
#check @JainFirst.NativeInterface.EndGluingAcceptance
#check @JainFirst.NativeInterface.ConstantStripBubbleGluingAcceptance

#print axioms JainFirst.NativeInterface.polygon_solves
#print axioms JainFirst.NativeInterface.matchesEnds_iff
#print axioms JainFirst.NativeInterface.nondegeneratePair_zero
#print axioms JainFirst.NativeInterface.polygonNorm_eq
#print axioms JainFirst.NativeInterface.Coherent.matchesEnds
#print axioms JainFirst.NativeInterface.twistedWeight_add
#print axioms JainFirst.NativeInterface.twistedWeight_of_class_sum
#print axioms JainFirst.NativeInterface.twistedWeight_disc
#print axioms JainFirst.NativeInterface.fredholmIndex_of_capping
#print axioms JainFirst.NativeInterface.allIndexRegularity_of_universal
#print axioms JainFirst.NativeInterface.bubbleInclusive_of_compactification

#print axioms JainFirst.NativeInterface.CoherentDataAcceptance
#print axioms JainFirst.NativeInterface.CoherentRegularityAcceptance
#print axioms JainFirst.NativeInterface.FredholmIndexAcceptance
#print axioms JainFirst.NativeInterface.StableExtractionAcceptance
#print axioms JainFirst.NativeInterface.BoundaryExhaustionAcceptance
#print axioms JainFirst.NativeInterface.CompactificationAcceptance
#print axioms JainFirst.NativeInterface.EndGluingAcceptance
#print axioms JainFirst.NativeInterface.ConstantStripBubbleGluingAcceptance
