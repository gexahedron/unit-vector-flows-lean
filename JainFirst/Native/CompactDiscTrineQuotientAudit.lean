module

public import JainFirst.Native.CompactDiscTrineQuotient

/-! Axiom checks for physical reconstruction and the actual native disc-quotient charts. -/

/-- info: 'JainFirst.NativeInterface.V2.exists_trinePhysicalDisc_of_boundaryZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_trinePhysicalDisc_of_boundaryZero

/-- info: 'JainFirst.NativeInterface.V2.exists_compactTrinePhysicalZeroNeighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_compactTrinePhysicalZeroNeighbourhood

/-- info: 'JainFirst.NativeInterface.V2.exists_compactTrineNativeQuotientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_compactTrineNativeQuotientChart

/-- info: 'JainFirst.NativeInterface.V2.exists_compactTrineNativeQuotientChart_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_compactTrineNativeQuotientChart_at
