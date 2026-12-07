module

public import JainFirst.Unconditional.NativeStripConvergence.Consumer
import all JainFirst.Unconditional.NativeStripConvergence.Consumer
import Lean

/-! # Axiom checks for `NativeStripConvergence.Consumer`

Blueprint action `collar-coverage--native-strip-convergence`. Every public declaration of the module `Consumer`
has an enforced `#guard_msgs` on `#print axioms` (at most `propext`, `Classical.choice`, `Quot.sound`), and an
exhaustive scan checks every constant of the module, private and compiler-generated ones included. -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_designated_hdictRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_designated_hdictRead

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_face_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_face_exists

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_gluingAtFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_gluingAtFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_general_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_general_reading

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let audited : Array Name := #[
    `JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_designated_hdictRead,
    `JainFirst.Unconditional.NativeStripConvergence.Consumer.trine_face_exists,
    `JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_gluingAtFace,
    `JainFirst.Unconditional.NativeStripConvergence.Consumer.stage_general_reading]
  match fullEnv.getModuleIdx? `JainFirst.Unconditional.NativeStripConvergence.Consumer with
  | none => throwError "module not imported"
  | some i =>
    let names := (fullEnv.header.moduleData[i.toNat]!).constNames
    for name in names do
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError m!"non-standard axiom {ax} in {name}"
      unless isPrivateName name || name.isInternal || audited.contains name do
        throwError m!"public declaration not guarded: {name}"
