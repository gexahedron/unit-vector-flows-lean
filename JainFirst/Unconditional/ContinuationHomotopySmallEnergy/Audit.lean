module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyGradient
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.UniformTame
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.GaugeFamily
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergyReference
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergy
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyReadback
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyCentral
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedParameters
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedWindows
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedMeasure
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedTracks
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedFamilyApplication
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyGradient
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.UniformTame
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.GaugeFamily
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergyReference
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergy
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyReadback
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyCentral
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedParameters
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedWindows
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedMeasure
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedTracks
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedFamilyApplication
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedActualReadings
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedActualReadings
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedGradient
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedGradient
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SelectedGradient
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SelectedGradient
import Lean

/-!
# Exhaustive audit of parameter-uniform native homotopy small energy

Every declaration actually originating in the implementation modules below
is inspected, including private declarations, generated proofs, recursors
and instances. Required public heads retain their exact actual origin and
declaration kind. Their complete closed elaborated types are recorded as
lossless shared Name/Level/Expr constructor tables, including every implicit
argument, universe, proof, binder name and binder annotation. Every emitted
JSON payload is parsed and decoded back, checked by strict Expr.equal and
exact universe-parameter Name equality, then canonically re-encoded to the
same bytes. Metadata and open expressions are rejected, never omitted.
Recursive axioms are restricted to propext, Classical.choice and Quot.sound.

The inventory is intentionally explicit. Every directly or transitively
imported module in this contribution must occur here and must be imported
both publicly and with import-all. Extending the implementation therefore
requires extending the imports, the scopes array and the two count guards.
Mathematical faithfulness still requires the separate statement review.
-/

open Lean Elab Command

/- This audit-only codec is adapted verbatim from the repository's
DiscPhysicalEquation/Audit.lean, with an additional canonical re-encoding
check. Its declarations remain private to this module. No expression
constructor is dropped or replaced by a printer fallback. -/
set_option maxRecDepth 10000

namespace ContinuationHomotopySmallEnergyTypeDag

def schema : String := "continuation-homotopy-small-energy-expr-dag-f15f/v1"

structure Encoder where
  names : Array Json := #[]
  nameIds : Std.HashMap Name Nat := {}
  levels : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {}
  expressions : Array Json := #[]
  expressionIds : ExprStructMap Nat := {}

abbrev EncodeM := StateT Encoder (Except String)

private def row (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

partial def encodeName (name : Name) : EncodeM Nat := do
  if let some index := (← get).nameIds[name]? then
    return index
  let encoded ← match name with
    | .anonymous => pure (row "anonymous")
    | .str parent value => do
      let p ← encodeName parent
      pure (row "str" #[toJson p, toJson value])
    | .num parent value => do
      let p ← encodeName parent
      pure (row "num" #[toJson p, toJson value])
  let index := (← get).names.size
  modify fun state ↦ { state with
    names := state.names.push encoded
    nameIds := state.nameIds.insert name index }
  return index

partial def encodeLevel (level : Level) : EncodeM Nat := do
  -- Level BEq is strict structural equality; Level.isEquiv is not used.
  if let some index := (← get).levelIds[level]? then
    return index
  let encoded ← match level with
    | .zero => pure (row "zero")
    | .succ child => do
      pure (row "succ" #[toJson (← encodeLevel child)])
    | .max left right => do
      let a ← encodeLevel left
      let b ← encodeLevel right
      pure (row "max" #[toJson a, toJson b])
    | .imax left right => do
      let a ← encodeLevel left
      let b ← encodeLevel right
      pure (row "imax" #[toJson a, toJson b])
    | .param name => do
      pure (row "param" #[toJson (← encodeName name)])
    | .mvar _ => throw "Unresolved universe metavariable in public type"
  let index := (← get).levels.size
  modify fun state ↦ { state with
    levels := state.levels.push encoded
    levelIds := state.levelIds.insert level index }
  return index

private def binderTag : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

partial def encodeExpr (expression : Expr) : EncodeM Nat := do
  -- ExprStructMap uses Expr.equal, retaining binder names and binder kinds.
  -- Ordinary BEq Expr is intentionally unsuitable for this serialization.
  if let some index := (← get).expressionIds[ExprStructEq.mk expression]? then
    return index
  let encoded ← match expression with
    | .bvar index => pure (row "bvar" #[toJson index])
    | .sort level => do
      pure (row "sort" #[toJson (← encodeLevel level)])
    | .const name levels => do
      let n ← encodeName name
      let ls ← levels.toArray.mapM encodeLevel
      pure (row "const" #[toJson n, toJson ls])
    | .app function argument => do
      let f ← encodeExpr function
      let a ← encodeExpr argument
      pure (row "app" #[toJson f, toJson a])
    | .lam name type body binder => do
      let n ← encodeName name
      let t ← encodeExpr type
      let b ← encodeExpr body
      pure (row "lam" #[toJson n, toJson t, toJson b, toJson (binderTag binder)])
    | .forallE name type body binder => do
      let n ← encodeName name
      let t ← encodeExpr type
      let b ← encodeExpr body
      pure (row "forallE" #[toJson n, toJson t, toJson b, toJson (binderTag binder)])
    | .letE name type value body nondep => do
      let n ← encodeName name
      let t ← encodeExpr type
      let v ← encodeExpr value
      let b ← encodeExpr body
      pure (row "letE" #[toJson n, toJson t, toJson v, toJson b, toJson nondep])
    | .lit (.natVal value) => pure (row "litNat" #[toJson value])
    | .lit (.strVal value) => pure (row "litStr" #[toJson value])
    | .proj name index body => do
      let n ← encodeName name
      let b ← encodeExpr body
      pure (row "proj" #[toJson n, toJson index, toJson b])
    | .fvar _ => throw "Free variable in public type"
    | .mvar _ => throw "Unresolved expression metavariable in public type"
    | .mdata _ _ => throw "Metadata in public type requires an explicitly extended lossless codec"
  let index := (← get).expressions.size
  modify fun state ↦ { state with
    expressions := state.expressions.push encoded
    expressionIds := state.expressionIds.insert (ExprStructEq.mk expression) index }
  return index

def encode (expression : Expr) (parameters : List Name) : Except String Json := do
  let ((root, universes), state) ← (do
    let root ← encodeExpr expression
    let universes ← parameters.toArray.mapM encodeName
    pure (root, universes)).run {}
  return Json.mkObj [
    ("schema", toJson schema), ("names", toJson state.names),
    ("levels", toJson state.levels), ("expressions", toJson state.expressions),
    ("root", toJson root), ("universe_parameters", toJson universes)]

private def refer {α : Type} (values : Array α) (reference : Json) : Except String α := do
  let index ← reference.getNat?
  match values[index]? with
  | some value => return value
  | none => throw "Out-of-range or forward reference in public-type DAG"

private def binderOfTag : String → Except String BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "Unknown public-type binder kind"

def decode (payload : Json) : Except String (Expr × List Name) := do
  unless (← (← payload.getObjVal? "schema").getStr?) == schema do
    throw "Unknown public-type DAG schema"
  let mut names : Array Name := #[]
  for item in (← (← payload.getObjVal? "names").getArr?) do
    let fields ← item.getArr?
    let name ← match fields.toList with
      | [.str "anonymous"] => pure Name.anonymous
      | [.str "str", parent, .str value] => do
        pure (Name.str (← refer names parent) value)
      | [.str "num", parent, value] => do
        pure (Name.num (← refer names parent) (← value.getNat?))
      | _ => throw "Invalid public-type Name row"
    names := names.push name
  let mut levels : Array Level := #[]
  for item in (← (← payload.getObjVal? "levels").getArr?) do
    let fields ← item.getArr?
    let level ← match fields.toList with
      | [.str "zero"] => pure Level.zero
      | [.str "succ", child] => do
        pure (Level.succ (← refer levels child))
      | [.str "max", left, right] => do
        pure (Level.max (← refer levels left) (← refer levels right))
      | [.str "imax", left, right] => do
        pure (Level.imax (← refer levels left) (← refer levels right))
      | [.str "param", name] => do
        pure (Level.param (← refer names name))
      | _ => throw "Invalid or unresolved public-type universe row"
    levels := levels.push level
  let mut expressions : Array Expr := #[]
  for item in (← (← payload.getObjVal? "expressions").getArr?) do
    let fields ← item.getArr?
    let expression ← match fields.toList with
      | [.str "bvar", index] => do
        pure (Expr.bvar (← index.getNat?))
      | [.str "sort", level] => do
        pure (Expr.sort (← refer levels level))
      | [.str "const", name, universeRows] => do
        let universeIds ← universeRows.getArr?
        let ls ← universeIds.mapM (refer levels)
        pure (Expr.const (← refer names name) ls.toList)
      | [.str "app", function, argument] => do
        pure (Expr.app (← refer expressions function) (← refer expressions argument))
      | [.str "lam", name, type, body, .str binder] => do
        pure (Expr.lam (← refer names name) (← refer expressions type)
          (← refer expressions body) (← binderOfTag binder))
      | [.str "forallE", name, type, body, .str binder] => do
        pure (Expr.forallE (← refer names name) (← refer expressions type)
          (← refer expressions body) (← binderOfTag binder))
      | [.str "letE", name, type, value, body, nondep] => do
        pure (Expr.letE (← refer names name) (← refer expressions type)
          (← refer expressions value) (← refer expressions body) (← nondep.getBool?))
      | [.str "litNat", value] => do
        pure (Expr.lit (.natVal (← value.getNat?)))
      | [.str "litStr", .str value] => pure (Expr.lit (.strVal value))
      | [.str "proj", name, index, body] => do
        pure (Expr.proj (← refer names name) (← index.getNat?) (← refer expressions body))
      | _ => throw "Invalid, open or metadata-bearing public-type expression row"
    expressions := expressions.push expression
  let expression ← refer expressions (← payload.getObjVal? "root")
  let parameterIds ← (← payload.getObjVal? "universe_parameters").getArr?
  let parameters ← parameterIds.mapM (refer names)
  return (expression, parameters.toList)

def checkedEncoding (expression : Expr) (parameters : List Name) : Except String String := do
  if expression.hasMVar || expression.hasFVar || expression.hasLooseBVars then
    throw "Public type is not closed"
  let payload ← encode expression parameters
  let serialized := payload.compress
  let parsed ← Json.parse serialized
  let (decoded, decodedParameters) ← decode parsed
  unless Expr.equal decoded expression do
    throw "Public-type DAG failed strict Expr.equal roundtrip"
  unless decodedParameters == parameters do
    throw "Public-type DAG changed universe-parameter Names"
  let reencoded ← encode decoded decodedParameters
  unless reencoded.compress == serialized do
    throw "Public-type DAG changed under canonical re-encoding"
  return serialized

end ContinuationHomotopySmallEnergyTypeDag

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyStructure, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyStructure_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyLift, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyLift_smooth_on, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyLift_mfderiv, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyLift_holomorphic, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyLift_density, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyStructure_tame_at, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyGradient, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_confined_locally_tame_gradient, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_compact_family_holomorphic_gradient, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.UniformTame, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.frozenFamilyStructure_tame_iff, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_graph_taming, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.physicalFamily_vectorField_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.physicalFamily_jointSmooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.physicalGraphFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.physicalGraphFamily_apply, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.GaugeFamily, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterClock_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterFibreMap_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGauge, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGauge_jointSmooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGauge_inverse_jointSmooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGauge_mfderiv_first, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGauge_mfderiv_vertical, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGaugedStructure, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGaugedStructure_jointSmooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGaugedStructure_horizontal, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGaugedStructure_vertical_tame, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.gaugedGraphFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.gaugedGraphFamily_apply, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.raw_physical_graph_equation, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_read, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_recover, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_equation, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_lower, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_upper, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergyReference, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.referenceSmoothFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.referencePhysicalGraphFamily_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.referenceFrozenFamily_tame, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.referenceFrozenFamily_pairing, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_family_quadratic_bound, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergy, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.continuationRawDensity_eq_tame_pairing, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.continuationRawDensity_nonneg, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterInverseReadout, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterInverseReadout_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterInverseReadout_mfderiv_vertical, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_family_graph_pairing, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_family_graph_density_le, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyReadback, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGraphCarrier, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterGraphCarrier_isCompact, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterStraightenedGraph_mem_carrier, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterAmbientReadback, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterAmbientReadback_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.parameterAmbientReadback_recover, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_parameter_readback, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyCentral, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_family_central_gradient, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedParameters, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineParameter, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.contDiff_affineParameter, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.isCompact_affineParameter_segment, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.relativeScale_mem_parameterInterval, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shiftedParameter_mem_compact_segment, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineMember, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineMember_sameComplexStructure, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineMember_jointSmooth_hamiltonian, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_left_affineMember, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_right_affineMember, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineSmoothFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineSmoothFamily_data, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_fixedDirection_jointSmooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedMovingSmoothFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedMovingSmoothFamily_data, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.sourceShiftSmoothFamily, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.sourceShiftSmoothFamily_agrees, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedWindows, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.long_neck_left_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.long_neck_right_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.long_neck_local_window, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.short_neck_negative_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.short_neck_positive_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.short_neck_central_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_long_neck_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_short_neck_tails, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_left_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_right_ball, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_timeDerivative_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_equation_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_density_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.continuationRawDensity_native, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_density_integrable_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_lower_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_upper_of_agrees, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedMeasure, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.sourceShift_relativeBall_image, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_integral_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_local_mass_of_agrees, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.shifted_continuation_ambient_derivative, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.short_neck_two_patch_cover, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedTracks, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedClockExtended, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedClockExtended_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedClockExtended_lower, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedClockExtended_upper, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineClockExtended, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineClockExtended_smooth, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineClockExtended_lower, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineClockExtended_upper, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.planarGaugeMotion_lower_image, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_left_source_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedData_right_source_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_gauge_image, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineTrack_gauge_image, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_negative_tail, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_positive_tail, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.translatedTrack_short_neck_tails, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSourceReading, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SourceReading, "inductive"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SourceReading.mk, "constructor"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.sourceShift_mem_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SourceReading.closedStrip, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SourceReading.refl, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SourceReading.trans, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.sourceShiftSmoothFamily_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_collar_source_reading, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedFamilyApplication, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_uniform_native_reading_gradient, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedActualReadings, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineLowerLabel, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.roundTripLowerLabel, "definition"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineLowerLabel_negative, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affineLowerLabel_positive, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.roundTripLowerLabel_negative, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.roundTripLowerLabel_positive, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.original_left_source_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.original_right_source_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.affine_member_central_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.original_long_neck_central_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.original_short_neck_collar_reading, "theorem"),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.original_short_neck_central_reading, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedGradient, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.exists_original_translated_gradient, "theorem")]),
    (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.SelectedGradient, #[
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.retained_homotopy_small_energy, "theorem")])]
  unless scopes.size == 21 do
    throwError "Homotopy small energy must audit exactly 21 implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  for owner in fullEnv.header.moduleNames do
    if owner.toString.startsWith "JainFirst.Unconditional.ContinuationHomotopySmallEnergy." &&
        owner != `JainFirst.Unconditional.ContinuationHomotopySmallEnergy.Audit then
      unless ownerSet.contains owner do
        throwError m!"Imported homotopy small-energy source missing from origin inventory: {owner}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete homotopy small-energy public-head inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated homotopy small-energy origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing homotopy small-energy implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Homotopy small-energy origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Homotopy small-energy origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty homotopy small-energy actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated homotopy small-energy required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported homotopy small-energy public head: {name}"
      if isPrivateName name then
        throwError m!"Required homotopy small-energy head is private: {name}"
      unless names.contains name do
        throwError m!"Required homotopy small-energy head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing homotopy small-energy declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required homotopy small-energy head has an open elaborated type: {name}"
      let encodedType ← match
          ContinuationHomotopySmallEnergyTypeDag.checkedEncoding info.type info.levelParams with
        | .ok encoded => pure encoded
        | .error message => throwError m!"Complete homotopy public-type encoding failed for {name}: {message}"
      let publicRow := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type_encoding", toJson ContinuationHomotopySmallEnergyTypeDag.schema),
        ("type_roundtrip", toJson true),
        ("type_reencoding", toJson true),
        ("type", toJson encodedType)]
      logInfo m!"CONTINUATION_HOMOTOPY_SMALL_ENERGY_PUBLIC {publicRow.compress}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating homotopy small-energy declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive homotopy small-energy axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_HOMOTOPY_SMALL_ENERGY_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_HOMOTOPY_SMALL_ENERGY_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 135 do
    throwError "Homotopy small energy must audit exactly 135 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_HOMOTOPY_SMALL_ENERGY_SUMMARY {summary.compress}"
