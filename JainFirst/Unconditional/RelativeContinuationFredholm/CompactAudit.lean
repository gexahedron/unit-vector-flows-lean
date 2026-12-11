module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
public import JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero
import all JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
public import JainFirst.Unconditional.RelativeContinuationFredholm.Compact
import all JainFirst.Unconditional.RelativeContinuationFredholm.Compact
import Lean

/-! Exhaustive actual-origin audit, including unchanged reused compact
dependencies and all private/generated declarations. Each recursive axiom
must be one of Lean's three standard axioms. The terminal theorem's exact
elaborated type is emitted for independent original-contract review. -/

open Lean Elab Command

/-- Explicit post-order tasks for the original indentation-erasure operation. -/
private inductive CompactFredholmAuditEraseTask where
  | visit (format : Std.Format)
  | append
  | group (behavior : Std.Format.FlattenBehavior)
  | tag (value : Nat)

/-- Preserve every original constructor and child order except `nest`.
The worklist avoids recursive traversal; malformed reconstruction fails closed. -/
private def compactFredholmAuditEraseIndent (format : Std.Format) :
    Except String Std.Format := Id.run do
  let mut tasks : List CompactFredholmAuditEraseTask := [.visit format]
  let mut values : List Std.Format := []
  while !tasks.isEmpty do
    let task :: rest := tasks
      | return .error "Indentation erasure has an empty active task stack"
    tasks := rest
    match task with
    | .visit current =>
        match current with
        | .nil => values := .nil :: values
        | .line => values := .line :: values
        | .align force => values := .align force :: values
        | .text text => values := .text text :: values
        | .nest _ inner => tasks := .visit inner :: tasks
        | .append left right =>
            tasks := .visit left :: .visit right :: .append :: tasks
        | .group inner behavior => tasks := .visit inner :: .group behavior :: tasks
        | .tag value inner => tasks := .visit inner :: .tag value :: tasks
    | .append =>
        let right :: left :: rest := values
          | return .error "Indentation erasure append reconstruction underflow"
        values := .append left right :: rest
    | .group behavior =>
        let inner :: rest := values
          | return .error "Indentation erasure group reconstruction underflow"
        values := .group inner behavior :: rest
    | .tag value =>
        let inner :: rest := values
          | return .error "Indentation erasure tag reconstruction underflow"
        values := .tag value inner :: rest
  match values with
  | [result] => return .ok result
  | _ => return .error "Indentation erasure did not produce exactly one result"

run_cmd do
  -- Open the Linux process descriptor directly: Lean isolates ordinary stdout streams.
  let stdout ← IO.FS.Handle.mk "/dev/stdout" .append
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients,
    `JainFirst.Unconditional.RelativeContinuationFredholm.Compact]
  unless owners.size == 16 do
    throwError "Unexpected compact Fredholm origin count"
  let required := `JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedCompactSection_geometricFredholm
  let requiredOwner := `JainFirst.Unconditional.RelativeContinuationFredholm.Compact
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut foundRequired := false
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate compact origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing compact origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Compact origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Compact origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty compact actual-origin inventory: {owner}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive compact axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("axioms", toJson (axioms.map Name.toString))]
      stdout.putStrLn s!"RELATIVE_COMPACT_FREDHOLM_AXIOMS {row.compress}"
      stdout.flush
      if name == required then
        unless owner == requiredOwner && publicEnv.contains name && !isPrivateName name do
          throwError "Compact terminal head has wrong origin or visibility"
        let some (.thmInfo info) := fullEnv.find? name
          | throwError "Compact terminal head is not a theorem"
        if info.type.hasSorry || info.type.hasMVar || info.type.hasFVar then
          throwError "Compact terminal type is not closed and sorry-free"
        let format ← match compactFredholmAuditEraseIndent (repr info.type) with
          | .ok format => pure format
          | .error message => throwError "{message}"
        stdout.putStrLn s!"RELATIVE_COMPACT_FREDHOLM_TYPE {format.pretty}"
        stdout.flush
        foundRequired := true
    total := total + names.size
    stdout.putStrLn s!"RELATIVE_COMPACT_FREDHOLM_ORIGIN {owner}: {names.size}"
    stdout.flush
  unless foundRequired do
    throwError "Missing required compact terminal theorem"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("required_public", toJson (1 : Nat)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  stdout.putStrLn s!"RELATIVE_COMPACT_FREDHOLM_SUMMARY {summary.compress}"
  stdout.flush
