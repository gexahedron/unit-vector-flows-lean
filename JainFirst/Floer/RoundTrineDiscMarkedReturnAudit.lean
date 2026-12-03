module

public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
public import JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient

/-! Guarded audit of the actual round marked-return quotient and native regular operator. -/

/-- info: 'JainFirst.PaperFaithful.Pearl2.roundTrineMarkedPhysicalEval_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.roundTrineMarkedPhysicalEval_affine

/-- info: 'JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedReturnCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedReturnCarrier

/-- info: 'JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedPhysicalReturnChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedPhysicalReturnChart

/-- info: 'JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedReturnQuotientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.exists_roundTrineDiscMarkedReturnQuotientChart

/-- info: 'JainFirst.NativeInterface.V2.roundTrineAmbientResidualL_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineAmbientResidualL_regular

/-- info: 'JainFirst.NativeInterface.V2.roundTrineDiscAmbientSliced_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineDiscAmbientSliced_regular
