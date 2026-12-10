module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Paper
public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.NativeIndex
public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Fibre
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Generic
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Tails
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Main
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Compact
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Cylindrical
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Paper
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.NativeIndex
import all JainFirst.Unconditional.ContinuationUnbrokenConvergence.Fibre
import Lean

/-!
Exhaustive recursive axiom scan of every actual declaration originating in
the contribution's implementation modules, including private and generated
declarations. The complete type and axiom set of every origin are logged.
No cached receipt or textual source scan substitutes for this elaborated audit.
-/

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Generic,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Tails,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Main,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Compact,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Cylindrical,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Paper,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.NativeIndex,
    `JainFirst.Unconditional.ContinuationUnbrokenConvergence.Fibre]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i =>
      let originNames := (fullEnv.header.moduleData[i.toNat]!).constNames
      unless originNames.size > 0 do
        throwError m!"empty implementation origin: {m}"
      logInfo m!"ORIGIN {m}: {originNames.size} declarations"
      names := names ++ originNames
    | none => throwError m!"implementation module not imported: {m}"
  for name in names do
    let axes ← collectAxioms name
    for ax in axes do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
    match fullEnv.find? name with
    | some ci => logInfo m!"DECLARATION {name}\nTYPE {ci.type}\nAXIOMS {axes}"
    | none => throwError m!"origin declaration missing: {name}"
  logInfo m!"EXHAUSTIVE_ORIGIN_COUNT {names.size}"

/-! Complete bodies of the public mathematical carrier/contract definitions. -/
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.sameEndStrip
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.CompactUnbrokenConverges
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.CylindricalUnbrokenConverges
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.PaperUnbrokenConverges
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.RetainedNativeState
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.RetainedNativeState.stateOperator
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.fixedPairClosedDifference
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.RetainedIndexFibre
#print JainFirst.Unconditional.ContinuationUnbrokenConvergence.retainedIndexFibreTopology
