module

public import JainFirst.Floer.RoundTrineDiscAmbientCoordinates
public import JainFirst.Floer.RoundTrineDiscPhysicalTangent
public import JainFirst.Floer.RoundTrineDiscIntrinsicContact
public import JainFirst.Floer.RoundTrineDiscClosedMapJets
public import JainFirst.Floer.RoundTrineDiscMarkedModel
public import JainFirst.Floer.RoundTrineDiscMarkCoordinates
public import JainFirst.Floer.RoundDiscNativeSmoothCore
public import JainFirst.Floer.RoundDiscMarkedPairedZeroChart

/-! Guarded audit of the actual native coordinate and marked model transports. -/

/-- info: 'JainFirst.NativeInterface.V2.compactDiscRawSlotMapLp_represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.compactDiscRawSlotMapLp_represented

/-- info: 'JainFirst.NativeInterface.V2.realCompactDiscJetEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.realCompactDiscJetEquiv

/-- info: 'JainFirst.NativeInterface.V2.roundTrineDiscAmbientWeakEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineDiscAmbientWeakEquiv

/-- info: 'JainFirst.NativeInterface.V2.dense_roundDiscNativeSmoothCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.dense_roundDiscNativeSmoothCore

/-- info: 'JainFirst.PaperFaithful.Pearl2.trineLevelTangent_range_eq_rotatedAffineMomentKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.trineLevelTangent_range_eq_rotatedAffineMomentKernel

/-- info: 'JainFirst.PaperFaithful.Pearl2.roundTrineMarkedCentreContact_iff_intrinsicDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.roundTrineMarkedCentreContact_iff_intrinsicDiagonal

/-- info: 'JainFirst.PaperFaithful.Pearl2.tendsto_roundTrineAffineJets_of_closedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.tendsto_roundTrineAffineJets_of_closedMap

/-- info: 'JainFirst.PaperFaithful.Pearl2.continuous_roundTrineWeakBoundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.continuous_roundTrineWeakBoundaryValue

/-- info: 'JainFirst.PaperFaithful.Pearl2.exists_roundTrineAffineMarkCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.exists_roundTrineAffineMarkCoordinates

/-- info: 'JainFirst.Floer.exists_markedPairedZeroChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_markedPairedZeroChart
