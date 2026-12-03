module

public import JainFirst.Floer.RoundDiscProductEquatorRealChart
public import JainFirst.Floer.RoundDiscProductConstantFredholm
public import JainFirst.Floer.RoundDiscProductLinearization
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm

/-! Check the exact native constant kernel, physical coordinate and derivative. -/

/-- info: 'JainFirst.NativeInterface.V2.roundDiscConstantWeakEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscConstantWeakEquiv

/-- info: 'JainFirst.NativeInterface.V2.roundDiscConstantKernelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscConstantKernelEquiv

/-- info: 'JainFirst.NativeInterface.V2.roundDiscConstantResidual_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscConstantResidual_regular

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorCoordinate_symm_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorCoordinate_symm_mem_iff

/-- info: 'JainFirst.NativeInterface.V2.hasMFDerivAt_roundDiscEquatorCoordinate_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.hasMFDerivAt_roundDiscEquatorCoordinate_symm

/-- info: 'JainFirst.NativeInterface.V2.isPseudoholomorphicAt_roundDiscEquatorCoordinate_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.isPseudoholomorphicAt_roundDiscEquatorCoordinate_symm

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorRealChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorRealChart

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductResidual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductResidual_hasFDerivAt

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductSliceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductSliceEquiv

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNative_tubularRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNative_tubularRealization

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeResidual_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeResidual_regular

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeKernel_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeKernel_value
