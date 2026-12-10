# Inactive seven-origin expression-DAG Audit, V2

This is an uncompiled source candidate. It does not replace the active six-origin
Audit, activate the retained-coefficient consumer, change a contribution manifest,
move a Git ref, or grant proof acceptance. No Lean process was run to prepare it.

The complete Audit is at
`JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean`. Its SHA256 is
`7d6fc3814510260980c8df3a2cad0ae7392578322a0a0aabdd125a007cd0a13f`; it has 46,389
UTF-8 bytes and Git blob identity `23470bf435d8e5c5f7d4b471be944b424f11a7d8`.
That unreferenced blob was created through the Personal GitHub connection and its
immutable readback matched the local source exactly.

## Exact parents and reversible derivation

The Audit parent is the previously reviewed streaming seven-origin candidate,
SHA256 `53b7a65e2c204778993f4db1cde0d6a30547d60e28a9f1968fd4febe8ef609e1`.
`base-streaming-seven.lean` preserves those exact 18,299 bytes. Ten substitutions
in `inverse-operations.json`, reversed in order, recover that entire file
byte-for-byte. `source-delta.patch` presents the same change for reading.

The serializer parent is the frozen six-origin V1 DAG Audit, SHA256
`5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f`, Git blob
`a6d6131dc3a202e48b08ffbe59781f7e6468e320`. Its exact helper block has 26,910 bytes
and SHA256 `0cd76fa06ec996797f17897aad510e0b9d77d62851482f12303521c87a28bff9`.
The V2 helper has 27,327 bytes and SHA256
`d88e4a125fcd6d5c55e4cee6da3c87431913e6704b7ebb350b43d632b7991519`.
Seven substitutions in `helper-v1-to-v2-operations.json` recover the whole V1
helper. `helper-v1-to-v2.patch` isolates these small changes from the Audit wiring.

The seven changes are an explicit schema version, a three-constructor role type
with exact serialized tags, an expected-role parameter and comparison in the
independent root decoder, and the corresponding payload-wrapper signature,
serialized role and decoder call. Literal expression, level, name, string,
BinderInfo and literal codecs are byte-identical to V1. Their rows carry the new
schema identifier through the existing shared schema constant.

`prepare_candidate.py` performs these exact substitutions from the pinned local
parents and refuses to overwrite any nonidentical existing result.
`verify_candidate.py` checks the saved artifacts without writing proof source or
starting Lean. The inverse checks are source-preservation evidence, not compiler
or mathematical validation.

### Frozen review header and a later active copy

The source identity above includes the outer three-line `INACTIVE SEVEN-ORIGIN V2
CANDIDATE` paragraph. If activation is later authorized, its exact removal is a
separate source derivation with a new full-file hash. It must leave the extracted
helper, historical helper comment, imports, all executable statements and every
guard byte-identical. `activation-header-transform.json` records this prospective
single deletion and its resulting identity; no active file is written by that
record. The frozen V1 Audit, this frozen V2 review source and the currently
published V1 codec fixture remain unchanged.

## Why this has a separate schema version

V1's completed root descriptor and root decoder both hardcode
`role="required_type"`. A definition body cannot honestly receive that label.
V2 therefore uses
`relative-universal-kernel-expr-dag-metadata-free-v2` and a private inductive role
type with exactly these cases:

| Expected role | Serialized tag | Original emitted field | Exact expression source | Count |
| --- | --- | --- | --- | ---: |
| `requiredType` | `required_type` | `AXIOMS.required_type` | `ConstantInfo.type` | 24 |
| `supplementalType` | `supplemental_type` | `SUPPLEMENTAL_TYPE.type` | Constructor `ConstantInfo.type` | 1 |
| `definitionBody` | `definition_body` | `DEFINITION_BODY.body` | The selected `DefinitionVal.value` | 1 |

The independent decoder receives the caller's typed expected role. It reads the
role from the actual parsed root string and rejects any different tag. The same
role value is used by the encoder and passed to this decoder. Owner, declaration
and ordered universe parameters still roundtrip exactly, and `Expr.equal` still
compares the independently decoded expression with its exact original before a
completed `DAG_ROOT` record can be emitted.

One counter supplies unique payload IDs to all roles. IDs 0 through 23 are the
required types, in the existing per-origin `Name.quickLt` order. Payload 24 is
`RetainedMovingCoefficientPacket.mk`'s constructor type. Payload 25 is
`RetainedMovingCoefficientPacket.sectionMap`'s body. These last two names have the
same retained-coefficient owner. `sectionMap` also has its own distinct required
type payload; the role and payload ID distinguish its type from its body.

Separate successful-role counters must equal the existing checked counts, their
sum must equal the global payload counter, and that counter must equal 26. The
original exact 7-origin, 24-head and 1-constructor-plus-1-body guards also remain.
`role-inventory.json` lists every required head, actual owner, kind, role and
expression source. `schema.json` gives all node fields, literal constructors,
root fields, decoding checks and record-to-role connections.

## Preserved acceptance requirements

The original complete actual-origin inventory still uses
`fullEnv.constants.fold` and module-origin lookup. It covers private helpers and
generated declarations, requires direct public imports and import-all, and runs
recursive `collectAxioms` on every originating declaration. Only `propext`,
`Classical.choice` and `Quot.sound` remain allowed. No inventory, ownership,
public-visibility, kind, duplicate, missing-origin or axiom check was removed.

All 24 required public names and kinds remain byte-identical. The constructor
must still be public, nonprivate, owned by the retained-coefficient module, have
constructor kind, and have a closed full kernel type. The definition body must
still belong to the public, nonprivate, correctly owned, already checked
`sectionMap` definition and be closed. The body is the exact `d.value` returned by
the existing `ConstantInfo.defnInfo` match. Nothing is unfolded, reduced,
normalized, truncated or stripped from that expression.

All metadata is rejected, including an empty metadata map. Preflight checks
metadata before using the structural memo table; the encoder and decoder repeat
the rejection. A body containing metadata therefore fails this candidate. No
claim is made that actual imported types or bodies are metadata-free.

All accepted expression constructors, ordered children, Name components, universe
levels, binder names and annotations, let `nondep`, projection indices and literal
values are retained. Each actual serialized JSON row is parsed and independently
decoded before its exact string is emitted. The reconstructed expression uses
literal constructors and must pass `Expr.equal`; alpha equivalence is insufficient.
The full node log is mandatory. A descriptor, count or roundtrip flag alone is
not enough for acceptance.

## Retained consumer and contribution manifest

The corresponding files here are exact copies of the frozen inactive inputs:

| File | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| `RetainedCoefficients.lean` | 14,241 | `0bffdf3f8aea59e1616c1e6372b7524907770703170f7f32c70a89e5db2500bd` | `473fece08828054bf481113269f8be430926f555` |
| Seven-root contribution manifest | 703 | `f832f1631dddf8d43b5b554d12e7ee15e64e4f21e4cd2f17f53ec9bec8cb1d8c` | `dd77562224b44f02d2f12ea8f7b491b273c0a2fb` |

The consumer's one-reference, one-coefficient-tuple construction and literal
section identity are unchanged. This adaptation adds no mathematical hypothesis
and supplies no new Fredholm attachment. The active copies and current six-root
manifest were not edited.

## Remaining gates

The isolated codec diagnostic currently being published extracts the exact V1
helper. Its result cannot certify the changed V2 role handling. Before activation,
V2 needs independent exact source/schema review and elaboration, including
successful descriptors for all three roles and rejection when a parsed role
differs from the expected one. Any V1 helper compiler repair must be explicitly
versioned and propagated to a separately reviewed V2 revision; neither frozen
candidate should be silently overwritten.

Actual proof acceptance additionally requires the complete fresh seven-origin
strict run, successful structural roundtrips for all 24+1+1 actual expressions,
the final complete summary and original guards, exact source/compiler/config
identity, all output receipts and independent reconstruction of the full emitted
node records. The common controller and its resource/fresh-module requirements
are outside this preparation and remain unchanged.
