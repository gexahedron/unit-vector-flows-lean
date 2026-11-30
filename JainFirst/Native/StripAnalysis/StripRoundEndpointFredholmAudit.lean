module

public import JainFirst.Native.StripAnalysis.CayleyPrincipalIndex
public import JainFirst.Native.StripAnalysis.CayleyStripIndex
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndex

/-! Public axiom checks for the strip index reduction and both Fredholm endpoints. -/

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible_with_round_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripPrincipal_of_compact_compatible_with_round_fredholm

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible_with_round_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJet_of_compact_compatible_with_round_fredholm

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm
