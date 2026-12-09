module

public import JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
public import JainFirst.Pairwise.NativeCylindricalSelectedSplitData
public import JainFirst.Pairwise.NativeCylindricalSplitProjection
import all JainFirst.Pairwise.NativeCylindricalEndReferenceData
import all JainFirst.Pairwise.NativeCylindricalEndPlateaux
import all JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
import all JainFirst.Pairwise.NativeCylindricalSplitCompact
import all JainFirst.Pairwise.NativeCylindricalSplitData
import all JainFirst.Pairwise.NativeCylindricalSelectedSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitProjection
import Lean

/-! Public axiom readouts and exhaustive seven-origin audit. This is a draft
replay target; no compiler or audit output is claimed by this source. -/

#print axioms JainFirst.Pairwise.nativeCylindricalEndReferenceData_lower
#print axioms JainFirst.Pairwise.nativeCylindricalFinalFrame_common_lower
#print axioms JainFirst.Pairwise.exists_nativeCylindricalEnds_aligned_references
#print axioms JainFirst.Pairwise.nativeCylindricalEndPlateau_other_zero
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_at_end
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_at_lower
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.data
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.data_at_end
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.data_at_zeroHamiltonian_end
#print axioms JainFirst.Pairwise.nativeCylindricalSelectedSplitData_at_end
#print axioms JainFirst.Pairwise.nativeCylindricalSelectedSplitData_at_moving_lower
#print axioms JainFirst.Pairwise.NativeCylindricalSplit.projected_strip_analyticAt

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.NativeCylindricalEndReferenceData,
    `JainFirst.Pairwise.NativeCylindricalEndPlateaux,
    `JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences,
    `JainFirst.Pairwise.NativeCylindricalSplitCompact,
    `JainFirst.Pairwise.NativeCylindricalSplitData,
    `JainFirst.Pairwise.NativeCylindricalSelectedSplitData,
    `JainFirst.Pairwise.NativeCylindricalSplitProjection]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Native cylindrical split-data audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native cylindrical split-data audit passed for {names.size} declarations."
