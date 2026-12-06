module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBaseline
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedCap

/-! Exact endpoint audit for the full selected continuation sections.
The compact contracts are over the actual fixed branes and full chords,
and the two moving contracts carry the original prescribed tracks. -/

@[expose] public noncomputable section

open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.exists_fixedPairNativeSection_of_actualEmbeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fixedPairNativeSection_of_actualEmbeddings

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.exists_retainedOrdinaryFixedPairNativeSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedOrdinaryFixedPairNativeSection

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.exists_compactTraceEndPhysicalNativeSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compactTraceEndPhysicalNativeSection

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.exists_compactTraceEndFinalNativeSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compactTraceEndFinalNativeSection

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_baseline_nativeContinuationSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_baseline_nativeContinuationSection

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_nativeContinuationSection_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_nativeContinuationSection_of_originalPacketWeight
