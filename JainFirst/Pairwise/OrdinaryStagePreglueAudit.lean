module

public import JainFirst.Pairwise.OrdinaryStagePreglue
public import JainFirst.Pairwise.OrdinaryStagePreglueTails
public import JainFirst.Pairwise.OrdinaryStagePreglueResidual
public import JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.OrdinaryStagePreglue
import all JainFirst.Pairwise.OrdinaryStagePreglueTails
import all JainFirst.Pairwise.OrdinaryStagePreglueResidual
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import Lean

/-! Exhaustive actual-origin, exported-head and recursive standard-axiom
audit of the four ordinary-stage pregluing implementation modules. Includes
all private and generated declarations; each required public declaration is
checked in its original implementation owner. Source/artifact hashes and
the exact compiler/dependency scope are recorded externally. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.OrdinaryStagePreglue,
    `JainFirst.Pairwise.OrdinaryStagePreglueTails,
    `JainFirst.Pairwise.OrdinaryStagePreglueResidual,
    `JainFirst.Pairwise.OrdinaryStagePreglueBase]
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.OrdinaryStagePreglue.nonempty_chartAt,
      `JainFirst.Pairwise.OrdinaryStagePreglue, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.heightStage_of_chord,
      `JainFirst.Pairwise.OrdinaryStagePreglue, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.selectedChart,
      `JainFirst.Pairwise.OrdinaryStagePreglue, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.PhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglue, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_physicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglue, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_selectedPhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglue, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.finite_family_threshold,
      `JainFirst.Pairwise.OrdinaryStagePreglue, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.exists_round_ball,
      `JainFirst.Pairwise.OrdinaryStagePreglueTails, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.exists_matchingTailC1,
      `JainFirst.Pairwise.OrdinaryStagePreglueTails, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.exists_weightedPhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueResidual, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.FullPhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.LocalChartAt,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.nonempty_localChartAt,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.LocalPhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_localPhysicalPreglue_in_chart,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_localPhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.base_hamiltonian_split,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.base_structure_split,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.baseChord,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.baseStrip,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.baseChart,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.basePreglueFormula,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.BasePregluePacket,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, false),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.BasePregluePacket.map_formula,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_basePregluePacket,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_basePhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.eventually_allStagePhysicalPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true),
    (`JainFirst.Pairwise.OrdinaryStagePreglue.finite_allStage_family_threshold,
      `JainFirst.Pairwise.OrdinaryStagePreglueBase, true)]
  unless required.size == 28 do
    throwError "Ordinary-stage pregluing audit must check exactly twenty-eight public heads"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if owners.contains fullEnv.header.moduleNames[idx.toNat]! then acc.push name else acc
    ).qsort Name.quickLt
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary-stage pregluing implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary-stage pregluing owner is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary-stage pregluing owner is not a direct import-all: {owner}"
    unless names.any (fun name ↦ match fullEnv.getModuleIdxFor? name with
      | none => false
      | some idx => fullEnv.header.moduleNames[idx.toNat]! == owner) do
      throwError m!"Empty ordinary-stage pregluing actual-origin inventory: {owner}"
  let mut seen : Array Name := #[]
  for (name, owner, isTheorem) in required do
    if seen.contains name then
      throwError m!"Duplicate ordinary-stage pregluing public head: {name}"
    seen := seen.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary-stage pregluing public head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary-stage pregluing head is private: {name}"
    unless names.contains name do
      throwError m!"Required ordinary-stage pregluing head is outside the actual origins: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required ordinary-stage pregluing head has no owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required ordinary-stage pregluing head has the wrong owner: {name}"
    if isTheorem then
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required ordinary-stage pregluing head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observed : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive ordinary-stage pregluing axiom in {name}: {axiomName}"
      unless observed.contains axiomName do
        observed := observed.push axiomName
    let owner := match fullEnv.getModuleIdxFor? name with
      | none => Name.anonymous
      | some idx => fullEnv.header.moduleNames[idx.toNat]!
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (seen.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"ORDINARY_STAGE_PREGLUE_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("modules", toJson (owners.map Name.toString)),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("distinct_axioms", toJson ((observed.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_STAGE_PREGLUE_ORIGIN {summary.compress}"
