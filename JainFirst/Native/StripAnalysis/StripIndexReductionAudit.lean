module

public import JainFirst.Native.StripAnalysis.CayleyStripIndex
public import JainFirst.Native.StripAnalysis.LocalFrameRestriction
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRoundPrincipal
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCompactPrincipal

/-! Public axiom checks for the same-domain strip index reduction. -/

/-- info: 'JainFirst.Native.StripAnalysis.continuous_stripJetOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.continuous_stripJetOperator

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_compatible_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_compatible_homotopy

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible

/-- info: 'JainFirst.Analysis.compactCompatiblePrincipalPath_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.compactCompatiblePrincipalPath_compatible

/-- info: 'JainFirst.Analysis.compactCompatiblePrincipalPath_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.compactCompatiblePrincipalPath_zero

/-- info: 'JainFirst.Analysis.compactCompatiblePrincipalPath_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.compactCompatiblePrincipalPath_one

/-- info: 'JainFirst.Analysis.compactCompatiblePrincipalPath_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.compactCompatiblePrincipalPath_eq_reference

/-- info: 'JainFirst.Analysis.compactCompatiblePrincipalPath_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.compactCompatiblePrincipalPath_formula

/-- info: 'JainFirst.Analysis.continuous_compactCompatiblePrincipalPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.continuous_compactCompatiblePrincipalPath

/-- info: 'JainFirst.Analysis.continuous_compactCompatiblePrincipalCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.continuous_compactCompatiblePrincipalCoefficient

/-- info: 'JainFirst.Analysis.continuous_compactCompatiblePrincipalPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.continuous_compactCompatiblePrincipalPullback

/-- info: 'JainFirst.Analysis.continuous_compactCompatiblePrincipalPullback_toLpTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.continuous_compactCompatiblePrincipalPullback_toLpTop

/-- info: 'JainFirst.Analysis.contDiffOn_compactCompatiblePrincipalPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffOn_compactCompatiblePrincipalPullback

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentreFrame_intertwines_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentreFrame_intertwines_round

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentrePrincipal_eq_model_of_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentrePrincipal_eq_model_of_round

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialReferenceComplex_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialReferenceComplex_compatible

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialReferenceComplex_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialReferenceComplex_matrix

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCentreComplex_round_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCentreComplex_round_eq_reference

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_apply

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_compatible

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_compactCentreComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPrincipal_eq_compactCentreComplex

/-- info: 'JainFirst.Floer.V4.continuous_roundGraphSpatialCompactCentreComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_roundGraphSpatialCompactCentreComplex

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCompactCentreComplex_pullback

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible
