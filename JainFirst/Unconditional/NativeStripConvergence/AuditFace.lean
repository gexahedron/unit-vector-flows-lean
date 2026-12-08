module

public import JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
import all JainFirst.Unconditional.NativeStripConvergence.FaceReading
import all JainFirst.Unconditional.NativeStripConvergence.Dictionary
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Floer.PolygonGluing
import Lean

/-! # Axiom checks and consumer fit for Agent F's modules of the lane `native_strip_convergence`

Blueprint action `collar-coverage--native-strip-convergence` (targets F1-F4, the face-building
reading). Modules `FaceBuilding`, `FaceReading`, `Dictionary`, `Carriers` of
`JainFirst.Unconditional.NativeStripConvergence`.

1. Every public declaration of the four modules (all 59 public non-internal constants, the equation
   lemma `unaryBlock.eq_1` included) has an enforced `#guard_msgs` on `#print axioms`: at most
   `propext`, `Classical.choice`, `Quot.sound`.
2. An exhaustive scan (`run_cmd`, exporting off) of EVERY constant registered by the four modules,
   private and compiler-generated ones included (`_proof_` terms, private equation lemmas), checks
   with `collectAxioms` that no other axiom occurs, that the public non-internal constants are
   exactly the guarded list, and fails otherwise.
3. Consumer fit: the theorems `hdictRead_assembled` and `unaryPolygonStripPoint_injective` are
   passed literally as the hypotheses `hdictRead` and `hπ` of `Gluing.gluingAtFace_of_stripGluing`;
   the same for the stage carrier with its transported designated pair is
   `Consumer.stage_gluingAtFace` (module `Consumer`, audited in `ConsumerAudit`).
-/

/-! ### `JainFirst.Unconditional.NativeStripConvergence.FaceBuilding` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.configComponent_orbitRep_rigidTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.configComponent_orbitRep_rigidTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_positiveFaceBuilding_eq_stripChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_positiveFaceBuilding_eq_stripChain

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.faceLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.faceLevels

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.faceLevels_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.faceLevels_one

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.faceLevels_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.faceLevels_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.heq_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.heq_generator

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.heq_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.heq_tuple

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.positiveFaceBuilding_unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.positiveFaceBuilding_unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.positiveFaceData_unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.positiveFaceData_unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.rigidTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.rigidTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.rigidTransport_rigidTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.rigidTransport_rigidTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock.eq_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock.eq_1

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerPath

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerTuple_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerTuple_heq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerOutput_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerOutput_heq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerPath

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryBlock_replaceTuple_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryBlock_replaceTuple_heq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryInputs_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryInputs_val

/-! ### `JainFirst.Unconditional.NativeStripConvergence.FaceReading` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges_unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges_unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_stripPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_stripPoint_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace_orbitRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace_orbitRep

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_stripPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_stripPoint_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_translate

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripMap_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripMap_translate

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripPoint_orbitRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripPoint_orbitRep

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_shift

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Dictionary` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_hdictRead_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_hdictRead_assembled

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint_injective

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Carriers` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chordTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chordTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_isolatedFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_isolatedFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_isolated

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_stageCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_stageCarrier

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.hdictRead_trineCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.hdictRead_trineCarrier

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.homeomorph_rigidOfIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.homeomorph_rigidOfIsolated

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isClosed_edgeStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isClosed_edgeStage

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isClosed_globalEquators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isClosed_globalEquators

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isClosed_globalTrine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isClosed_globalTrine

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_left

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_right

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isolatedFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isolatedFace

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isolatedOfRigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isolatedOfRigid

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.isolatedTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.isolatedTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.leftClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.leftClass

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.nonstationaryTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.nonstationaryTransport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.rightClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.rightClass

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated_isolatedOfRigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated_isolatedOfRigid

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripPoint_nonstationaryTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripPoint_nonstationaryTransport

/-! ### Exhaustive scan of every constant of the four modules -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let audited : Array Name := #[
      `JainFirst.Unconditional.NativeStripConvergence.chordTransport,
      `JainFirst.Unconditional.NativeStripConvergence.configComponent_orbitRep_rigidTransport,
      `JainFirst.Unconditional.NativeStripConvergence.exists_hdictRead_assembled,
      `JainFirst.Unconditional.NativeStripConvergence.exists_isolatedFace,
      `JainFirst.Unconditional.NativeStripConvergence.exists_positiveFaceBuilding_eq_stripChain,
      `JainFirst.Unconditional.NativeStripConvergence.exists_unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.faceLevels,
      `JainFirst.Unconditional.NativeStripConvergence.faceLevels_one,
      `JainFirst.Unconditional.NativeStripConvergence.faceLevels_zero,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_isolated,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_sphereProduct,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_assembled_trineProduct,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_sphereProduct,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_of_face_eq_trineProduct,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_stageCarrier,
      `JainFirst.Unconditional.NativeStripConvergence.hdictRead_trineCarrier,
      `JainFirst.Unconditional.NativeStripConvergence.heq_generator,
      `JainFirst.Unconditional.NativeStripConvergence.heq_tuple,
      `JainFirst.Unconditional.NativeStripConvergence.homeomorph_rigidOfIsolated,
      `JainFirst.Unconditional.NativeStripConvergence.isClosed_edgeStage,
      `JainFirst.Unconditional.NativeStripConvergence.isClosed_globalEquators,
      `JainFirst.Unconditional.NativeStripConvergence.isClosed_globalTrine,
      `JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_left,
      `JainFirst.Unconditional.NativeStripConvergence.isOpen_stripPoint_right,
      `JainFirst.Unconditional.NativeStripConvergence.isolatedFace,
      `JainFirst.Unconditional.NativeStripConvergence.isolatedOfRigid,
      `JainFirst.Unconditional.NativeStripConvergence.isolatedTransport,
      `JainFirst.Unconditional.NativeStripConvergence.leftClass,
      `JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges_unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_stripPoint_eq,
      `JainFirst.Unconditional.NativeStripConvergence.nonstationaryTransport,
      `JainFirst.Unconditional.NativeStripConvergence.positiveFaceBuilding_unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.positiveFaceData_unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.rightClass,
      `JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated,
      `JainFirst.Unconditional.NativeStripConvergence.rigidOfIsolated_isolatedOfRigid,
      `JainFirst.Unconditional.NativeStripConvergence.rigidTransport,
      `JainFirst.Unconditional.NativeStripConvergence.rigidTransport_rigidTransport,
      `JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_unaryFace_orbitRep,
      `JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_stripPoint_eq,
      `JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_translate,
      `JainFirst.Unconditional.NativeStripConvergence.stripMap_translate,
      `JainFirst.Unconditional.NativeStripConvergence.stripPoint_nonstationaryTransport,
      `JainFirst.Unconditional.NativeStripConvergence.stripPoint_orbitRep,
      `JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_shift,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock.eq_1,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerPath,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock_innerTuple_heq,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerOutput_heq,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock_outerPath,
      `JainFirst.Unconditional.NativeStripConvergence.unaryBlock_replaceTuple_heq,
      `JainFirst.Unconditional.NativeStripConvergence.unaryFace,
      `JainFirst.Unconditional.NativeStripConvergence.unaryInputs_val,
      `JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint,
      `JainFirst.Unconditional.NativeStripConvergence.unaryPolygonStripPoint_injective
    ]
  let mods : Array Name := #[
    `JainFirst.Unconditional.NativeStripConvergence.FaceBuilding,
    `JainFirst.Unconditional.NativeStripConvergence.FaceReading,
    `JainFirst.Unconditional.NativeStripConvergence.Dictionary,
    `JainFirst.Unconditional.NativeStripConvergence.Carriers]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  let mut publicNI : Array Name := #[]
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
    unless isPrivateName name || name.isInternal do
      publicNI := publicNI.push name
  for n in publicNI do
    unless audited.contains n do
      throwError m!"public declaration not guarded: {n}"
  for n in audited do
    unless publicNI.contains n do
      throwError m!"guarded name not a public declaration of the modules: {n}"
  unless names.size = 96 do
    throwError m!"unexpected number of constants: {names.size}"

/-! ### Consumer fit -/

section ConsumerFit

set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti Topology JainFirst JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open scoped ContDiff Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O}

/-- `hdictRead_assembled` and `unaryPolygonStripPoint_injective` are literally the hypotheses
`hdictRead` and `hπ` of `Gluing.gluingAtFace_of_stripGluing` for the published face buildings. -/
example [Nonempty (FullBuilding D J)] [CompactSpace M] (hTP : TwoPointCharts I M)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (hf : f.val = Sum.inl (unaryFace mid p q))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv : stripPoint (D.pairData a b) input mid v =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p))
    (hend : a ≠ b ∨ output.val ≠ input.val)
    (R₀ : ℝ) (hR₀ : 0 < R₀)
    (glue : ℝ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B)
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀))
    (gs : ℝ → StripModuli input output)
    (hgs : ∀ R, R₀ < R → unaryPolygonStripPoint hData d hLa hLb input output B (glue R) = gs R)
    (hdictConv : ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val →
        nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input) output
          B seq (Sum.inr f))
    (hconvS : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop →
      ModuliBrokenConverges (D.pairData a b) (fun m ↦ gs (R m)) u.val v.val)
    (hcoverS : ∀ s : ℕ → StripModuli input output,
      ModuliBrokenConverges (D.pairData a b) s u.val v.val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ gs R = s m) :
    GluingAtFace (assembledFaceBuildings D J μ hU stat) f :=
  gluingAtFace_of_stripGluing (D.pairData a b) u.val v.val (assembledFaceBuildings D J μ hU stat) f
    (unaryPolygonStripPoint hData d hLa hLb input output B)
    (unaryPolygonStripPoint_injective hData d hLa hLb input output B) R₀ hR₀ glue hcont hinj gs
    hgs hdictConv (hdictRead_assembled hData hTP hU stat d hLa hLb f mid p q hf u v hu hv hend)
    hconvS hcoverS

end ConsumerFit
