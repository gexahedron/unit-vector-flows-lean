module

public import JainFirst.NativeInterface.PolygonEndLpComposition
public import JainFirst.NativeInterface.PolygonValueInjective
public import JainFirst.NativeInterface.PolygonFinitePartition
public import JainFirst.NativeInterface.PolygonEndSobolevComposition
public import JainFirst.NativeInterface.PolygonEndTargetComposition
public import JainFirst.Native.StripAnalysis.LocalVariableBoundaryFrame
public import JainFirst.Analysis.FiniteCompactPartitionGuards
public import JainFirst.Native.StripAnalysis.StripScalarCutoffJet

/-! Axiom checks for completed polygon localization and actual cutoff errors. -/

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.writeEndLp_readEndLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.writeEndLp_readEndLp_ae

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.readEndLp_writeEndLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.readEndLp_writeEndLp_ae

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.eq_zero_of_read_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.eq_zero_of_read_eq_zero

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.read_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.read_injective

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.eq_of_weightedValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.eq_of_weightedValue_ae

/-- info: 'JainFirst.NativeInterface.polygonLocalPartition_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonLocalPartition_source

/-- info: 'JainFirst.NativeInterface.polygonLocalPartition_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonLocalPartition_target

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.writeEndW1p_readEndW1p_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.writeEndW1p_readEndW1p_value_ae

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.writeEndLp_readEndLp_fibre_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.writeEndLp_readEndLp_fibre_ae

/-- info: 'JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on

/-- info: 'JainFirst.Analysis.exists_finite_compact_partition_with_guard_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_finite_compact_partition_with_guard_neighborhood

/-- info: 'JainFirst.Analysis.scalar_guard_fderivWithin_of_closed_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.scalar_guard_fderivWithin_of_closed_support

/-- info: 'JainFirst.Native.StripAnalysis.stripFibreJetField_scalar_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripFibreJetField_scalar_cutoff

/-- info: 'JainFirst.Native.StripAnalysis.stripJet_scalar_cutoff_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJet_scalar_cutoff_commutator

/-- info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_mul_of_boundedSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripGrowingValue_mul_of_boundedSupport

