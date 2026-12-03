module

public import JainFirst.Floer.RoundTrineDiscRealCoordinatesAudit
public import JainFirst.Floer.RoundTrineDiscNativeTube
public import JainFirst.Floer.RoundTrineDiscPhysicalFrame
public import JainFirst.Floer.RoundTrineDiscNativeResidual
public import JainFirst.Floer.RoundDiscClassicalJetReadback
public import JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
public import JainFirst.Floer.RoundTrineDiscPhysicalCartesian
public import JainFirst.Floer.RoundTrineDiscAmbientSlice

/-! Guarded audit of the genuine real-model round trine tube and source readouts. -/

/-- info: 'JainFirst.NativeInterface.V2.exists_roundTrineDiscNativeTubularRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundTrineDiscNativeTubularRealization

/-- info: 'JainFirst.NativeInterface.V2.exists_roundTrineDiscNativeFibreFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundTrineDiscNativeFibreFrame

/-- info: 'JainFirst.NativeInterface.V2.hasFDerivAt_roundTrineDiscAmbientResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.hasFDerivAt_roundTrineDiscAmbientResidual

/-- info: 'JainFirst.DiscSobolev.derivativeL_eq_of_smooth_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.derivativeL_eq_of_smooth_representative

/-- info: 'JainFirst.PaperFaithful.Pearl2.eventually_roundTrineNativeMarkedSection_inGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.eventually_roundTrineNativeMarkedSection_inGraph

/-- info: 'JainFirst.PaperFaithful.Pearl2.roundTrineDiscPhysicalCartesianInChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.roundTrineDiscPhysicalCartesianInChart

/-- info: 'JainFirst.NativeInterface.V2.roundTrineDiscAmbientOrbit_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineDiscAmbientOrbit_raw

/-- info: 'JainFirst.NativeInterface.V2.roundTrineDiscAmbientSlice_ker_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineDiscAmbientSlice_ker_iff
