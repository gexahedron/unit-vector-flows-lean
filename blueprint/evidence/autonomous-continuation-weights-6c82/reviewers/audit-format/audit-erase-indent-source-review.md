# Audit representation: erase indentation, preserve the full Expr representation

## Verdict and scope

Source review PASS for the standalone patch `audit-erase-indent.patch`, against the original proof commit `3f924377866a9811ab9d4de8891e681ade14f1e9`. This is a candidate awaiting fresh Lean compiler acceptance, not proof or packet acceptance. The root checkout was not edited.

The only edits are one private audit-formatting helper and replacement of the single `required_type` rendering expression. Reversing exactly those two edits reproduces the original Audit source bytes (SHA256 `332d423851e90b532fabb98454e2a03bbf7f80b14e1ea0edca0eead60e7a802b`). All imports, the seven origin scopes, all 21 public names, declaration-kind checks, export/import-all checks, complete actual-origin enumeration, recursive axiom checks, allowed axioms, JSON field names, origin counts, and summary predicates are otherwise byte-identical. No public mathematical declaration is added, and none of the seven implementation files changes.

Candidate Audit SHA256: `1d1560326ea8f9681db37a578577f75a1f37a315f8f7428b68713466514ca4e1`.

Patch SHA256: `e46208d16a664383cb19846e8cee4d14e8242db24f87ea20a5a36f80656fd91d`.

## Exact change

```lean
/-- Remove indentation directives while retaining every representation text fragment. -/
private def autonomousWeightsAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => autonomousWeightsAuditEraseIndent f
  | .append f g =>
      .append (autonomousWeightsAuditEraseIndent f) (autonomousWeightsAuditEraseIndent g)
  | .group f behavior => .group (autonomousWeightsAuditEraseIndent f) behavior
  | .tag n f => .tag n (autonomousWeightsAuditEraseIndent f)
```

Replace only `toJson (reprStr info.type)` with:

```lean
toJson ((autonomousWeightsAuditEraseIndent (repr info.type)).pretty)
```

## Primary-source basis

The source snapshots are from the exact Lean compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (Lean 4.36.0), fetched through the GitHub primary repository API. `audit-erase-indent-source-review.json` records their byte counts, SHA256 hashes, and Git blob SHA1 values.

| Source | SHA256 |
|---|---|
| [Init/Data/Format/Basic.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Format/Basic.lean) | `4e0c7d6632d2d18dd2a8e9647dd4c7cf0d14dfdfb8cdcb593a6b30a252a96764` |
| [Init/Data/Repr.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Repr.lean) | `d61665f84f97f41c7d49a6e7746621dd6842878b127306ea67a27d706187ec15` |
| [Lean/Expr.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Expr.lean) | `c2483cdc2c5d7444b27b2e4018444b271f1d32571d6740a05946b8d7fe07222b` |
| [Lean/Elab/Deriving/Repr.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/Deriving/Repr.lean) | `6a317309d42a52e8b5f3fc7ad65e1a2c8da237ca26d704dc76e063bfe02ece52` |

`repr a` is `reprPrec a 0`. `reprStr a` is that exact same Format rendered using `.pretty`, whose default width is 120. The Expr source derives `Repr`; the deriving implementation emits full constructor/argument representations using text, concatenation, line, group, and nest. The proposed helper runs after this same representation has been constructed. It neither examines nor rebuilds an Expr.

## Why the transformation is lossless with respect to represented data

Lean 4.36 defines exactly eight Format constructors: `nil`, `line`, `align`, `text`, `nest`, `append`, `group`, and `tag`. All eight are covered explicitly. Every recursive call is on a direct structural child. No partial definition, depth/fuel cap, abbreviation, sharing reference, expression pretty-printer, string truncation, or post-render whitespace stripping is used.

Every `.text s` leaf is returned as `.text s`, byte-for-byte. Both children of every append remain in the same order. Every grouping behavior, tag number, align flag, and line node is retained. Only `.nest indent f` is replaced by the recursively transformed child. Thus every constructor name, delimiter, binder, universe representation, index, metadata representation, and literal already supplied by the original Repr instance remains present. String literal escaping still comes from the unchanged Repr instance; whitespace inside represented string literals is not stripped.

The statement is relative to the original full Repr output: it does not assert that an arbitrary third-party Repr instance is a canonical serialization. No existing representation limitation is enlarged by this transformation.

## Why indentation is guaranteed to disappear

In the primary formatter implementation, `pretty` defaults to `indent := 0` and `column := 0`; `prettyM` initializes the work item with that indent. The `nest` case in `be` is the only case that updates `WorkItem.indent`, adding its argument. All nest nodes have been removed recursively, so every remaining work item keeps indent zero.

The `align` case does not derive a new indentation from the current column and never changes `WorkItem.indent`. It only pads to the existing indent or emits a newline at that indent. With indent zero and a nonnegative current column, its padding branch cannot add any spaces. Keeping align also avoids merging tokens for a general Format whose forced alignment was its only separator.

The `line` case may emit one space or a newline, and literal newlines in `.text s` are emitted with zero inserted indentation. `group` can choose a different line-break layout after nests are erased, but it does not remove text. The formatter remains width-sensitive and complete; no depth-proportional indentation survives. Existing literal spaces remain, as required.

## Why a large width alone was not selected

`Std.Format.pretty (Std.Format.group (repr info.type)) (width := W)` does not truncate terms, so changing width is semantically safe as a layout change. A fixed W does not guarantee a flat output: the representation may exceed it; hard newlines in text and forced alignment can still cause breaks. Erasing only nest directives guarantees removal of generated indentation without depending on a guessed width or the absence of special formatting nodes.

## Remaining validation

The exact helper must still elaborate under the pinned fresh CI compiler. The compact output byte count has not yet been measured, and all remaining non-layout representation text is intentionally emitted in full. The old 518,421,660-byte provider artifact and frozen verifier remain unchanged. A new source/producer identity must bind the changed Audit file and its fresh results before any evidence acceptance.
