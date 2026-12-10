module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Charts
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Families
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Native
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Charts
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Families
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Native
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Selected
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
public import JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Selected
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
import all JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Aggregate
import all JainFirst.Unconditional.RelativeHomotopyChartCover.Aggregate
import Lean

/-!
# Exhaustive audit of the original relative homotopy chart cover

Every originating declaration in the ten implementation modules, including
private and generated declarations, is enumerated by its actual compiled
module index and checked recursively for the three standard axioms.
The frozen required-public inventory checks the actual origin, export
visibility and declaration kind of all 62 explicit public heads and both structure constructors.

Every required head emits its complete closed elaborated type as a
lossless Expr DAG. Every required definition additionally emits its full
body by the same codec, retaining the original carriers, section/readout
bindings, reassociation and cover predicates. The encoded JSON is decoded
back and checked with strict Expr.equal and exact universe-parameter Names.
Both chart records are checked against Lean's structure metadata.

This is an executable verification gate. Its source alone is not a
compiler receipt or mathematical acceptance.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Lean Elab Command

namespace RelativeHomotopyChartCoverTypeDag

def schema : String := "relative-homotopy-chart-cover-expr-dag-b80f/v1"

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
  return serialized

end RelativeHomotopyChartCoverTypeDag

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Families,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Native,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Selected,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.Aggregate]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.PositiveNativeCarrier,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.mk,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveSourceDomain,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveNativeDomain,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveSourceDomain_open,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveNativeDomain_open,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.nativeDomain_positive_open,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.PositiveSourceZero,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveHomeomorph,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveHomeomorph_time,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveHomeomorph_parameter,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.positiveHomeomorph_map,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.JointZeroChart.exists_positiveSourceZero,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.exists_countable_positiveChart_subcover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.exists_countable_positiveChart_zero_cover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Charts, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.exists_countable_requiredProblem_zero_cover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Families, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.exists_countable_requiredProblem_chart_cover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Families, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.jointSourceReassociation,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.jointSourceReassociation_apply,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.jointSourceReassociation_symm_apply,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.sourceZeroReassociation,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.mk,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_section,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_physicalMap,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_sourceDomain,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_nativeDomain,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_zeroHomeomorph_readout,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.toJointZeroChart_zeroHomeomorph_inverse,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativePositiveSolutions,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativeTime,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativeParameter,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativeMap,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.continuous_nativeTime,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.continuous_nativeParameter,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.continuous_nativeMap,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.isOpen_positiveNativeCarrier,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativeCarrier_secondCountable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.positiveNativeCarrier_secondCountable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativePoint,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativePoint_time,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativePoint_parameter,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.nativePoint_map,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.jointWeightedState_secondCountable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.jointWeightedState_separable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.compactJointDomain_secondCountable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.movingJointDomain_secondCountable,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalWeightedCharts,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Native, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.LocalChartsAtPositiveSolutions,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Native, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.CountableNativeJointZeroCover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Native, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.countableNativeJointZeroCover_of_localCharts,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Native, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.compact_countableNativeJointZeroCover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Selected, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.moving_countableNativeJointZeroCover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Selected, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.ordinary_fullPairs_finite,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.ordinary_finalFrame_fullPairs_finite,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.retainedEnd_fullPairs_finite,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.retainedEnd_finalFrame_fullPairs_finite,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.movingRoundTrip_fullPairs_finite,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.countableNativeJointZeroCover_allProblems,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.AllProblems, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.ordinary_allStages_countableNativeJointZeroCover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Aggregate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.retainedMoving_allStages_countableNativeJointZeroCover,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.Aggregate, "theorem")]
  unless owners.size == 10 && required.size == 64 do
    throwError "Relative homotopy chart cover must audit ten origins and 64 complete public heads"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate relative homotopy chart-cover implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing relative homotopy chart-cover implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Relative homotopy chart-cover owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Relative homotopy chart-cover owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Relative homotopy chart-cover owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeHomotopyChartCover." then
      unless owners.contains imp.module do
        throwError m!"Imported relative homotopy chart-cover source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate relative homotopy chart-cover required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required relative homotopy chart-cover head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative homotopy chart-cover public head: {name}"
    if isPrivateName name then
      throwError m!"Required relative homotopy chart-cover public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required relative homotopy chart-cover head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required relative homotopy chart-cover head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required relative homotopy chart-cover head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required relative homotopy chart-cover head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required relative homotopy chart-cover head has an open elaborated type: {name}"
      let encodedType ← match
          RelativeHomotopyChartCoverTypeDag.checkedEncoding info.type info.levelParams with
        | .ok encoded => pure encoded
        | .error error =>
          throwError m!"Lossless relative homotopy chart-cover public type encoding failed: {name}: {error}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type_encoding", toJson RelativeHomotopyChartCoverTypeDag.schema),
        ("type_roundtrip", toJson true),
        ("type", toJson encodedType)]
      logInfo m!"RELATIVE_HOMOTOPY_CHART_COVER_PUBLIC {row.compress}"
      if expectedKind == "inductive" then
        unless isStructure fullEnv name do
          throwError m!"Required original chart is not a structure: {name}"
      if expectedKind == "definition" then
        let .defnInfo definition := info |
          throwError m!"Required original-data definition has no definition body: {name}"
        let encodedBody ← match
            RelativeHomotopyChartCoverTypeDag.checkedEncoding definition.value info.levelParams with
          | .ok encoded => pure encoded
          | .error error =>
            throwError m!"Lossless original-data definition-body encoding failed: {name}: {error}"
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("body_fingerprint", toJson ((hash definition.value).toNat)),
          ("body_encoding", toJson RelativeHomotopyChartCoverTypeDag.schema),
          ("body_roundtrip", toJson true),
          ("body", toJson encodedBody)]
        logInfo m!"RELATIVE_HOMOTOPY_CHART_COVER_DEFINITION {bodyRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Relative homotopy chart-cover actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Relative homotopy chart-cover actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive relative homotopy chart-cover axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"RELATIVE_HOMOTOPY_CHART_COVER_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RELATIVE_HOMOTOPY_CHART_COVER_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_HOMOTOPY_CHART_COVER_TOTAL {summary.compress}"
