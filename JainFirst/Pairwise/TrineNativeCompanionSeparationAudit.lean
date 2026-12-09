module

public import JainFirst.Pairwise.TrineNativeCompanionSeparation
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison
import all JainFirst.Floer.V4.PairExistence.NativeStripComparison
import all JainFirst.Pairwise.TrineNativeCompanionSeparation
import Lean

/-! Exhaustive axiom audit of the actual native companion-separation chain. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison,
    `JainFirst.Floer.V4.PairExistence.NativeStripComparison,
    `JainFirst.Pairwise.TrineNativeCompanionSeparation]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native companion-separation module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Native companion-separation audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual native companion separation audit passed for {names.size} declarations."

/-- info: 'JainFirst.Floer.V4.intrinsicStrip_noComparisonPartner_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.intrinsicStrip_noComparisonPartner_dense

/-- info: 'JainFirst.Floer.V4.compactStripMap_eq_of_eqOn_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.compactStripMap_eq_of_eqOn_openStrip

/-- info: 'JainFirst.Floer.V4.nativeStrip_noComparisonPartner_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_noComparisonPartner_dense

/-- info: 'JainFirst.Floer.V4.nativeStrip_noChord_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_noChord_dense

/-- info: 'JainFirst.Floer.V4.nativeStrip_noCompactCompanions_open_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_noCompactCompanions_open_dense

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineHeight_companionSeparatingPoints_open_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineHeight_companionSeparatingPoints_open_dense

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_companionSeparatingPoint_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_companionSeparatingPoint_outside

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_regularCompanionSeparatingPoint_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_regularCompanionSeparatingPoint_outside
