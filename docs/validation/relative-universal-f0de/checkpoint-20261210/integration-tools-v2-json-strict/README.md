# Separate V2 reader for the inactive seven-origin DAG Audit

This directory contains an inactive evidence-reader candidate. It does not edit
the V1 reader, activate Lean source, run Lean, launch a job, move a ref, or accept
any proof. The only execution performed here was Python syntax/source checking
and explicitly synthetic parser/state tests.

Use `read_dag_evidence_v2.py` from this directory for review. It has 37,434 UTF-8
bytes, SHA256
`336c7a6d505717e973311d6873b60e5474aeb390eec0d8116b0d1f69e902d91c`, and Git blob
identity `5d90fcc5ca958a5765536ea51bd7015134ee2114`. Its unreferenced blob was
created through the Personal GitHub connection and immutable readback matched
the complete local source.

## Exact parent and scope

The parent is root's V1 reader revision with strict PHASE handling and
type-sensitive JSON comparison: 20,701 bytes, SHA256
`0714898fd4e3f4bfe18642b818b6f80c1fa68d9f89635df24960842ffe0ee432`.
`base-read_dag_evidence_v1.py` preserves it exactly. The 21 substitutions in
`inverse-operations.json`, reversed in order, recover that entire parent. The
full readable difference is `source-delta.patch`.

The V2 reader requires the explicit wire schema
`relative-universal-kernel-expr-dag-metadata-free-v2`. It rejects V1 rows. Its
source parser compares all seven origins and all 24 required names/kinds against
the exact inventory from the inactive V2 Audit. It also requires precisely the
retained packet's constructor-type entry and `sectionMap` body entry. Changing
the supplied source hash cannot silently authorize different public names or
kinds: those exact inventories must still match.

The intended inactive Audit source is SHA256
`7d6fc3814510260980c8df3a2cad0ae7392578322a0a0aabdd125a007cd0a13f`, with its
separate reviewed header-only activation transformation. The reader still
requires the caller to supply and authenticate the exact actual source and full
log hashes. Its fixed expected inventory is not a substitute for build/source
provenance review.

## Required role accounting

| Role | Payload IDs | Required binding record and field | Count |
| --- | --- | --- | ---: |
| `required_type` | 0 through 23 | `AXIOMS.required_type` | 24 |
| `supplemental_type` | 24 | `SUPPLEMENTAL_TYPE.type` | 1 |
| `definition_body` | 25 | `DEFINITION_BODY.body` | 1 |

Each role has a strict PHASE chain with exact field schemas and owner/name
identity. The 24 required types occur in the original origin/declaration audit.
Only after all seven origin summaries and the entire required-head inventory may
the constructor-type phase begin. The body phase requires the completed
constructor-type record. The parser supplies the expected role to each payload
decoder before seeing its root descriptor. IDs must follow the global sequence;
each completed root must bind to the correct outer record before another payload
can start.

The constructor and body records must agree with their earlier exhaustive
`AXIOMS` declaration records, have the exact expected owner and kind, be public
and nonprivate, and use the correct `required_public` Boolean. Their fields must
be exactly those emitted by the V2 Audit. The final summary must have 7 origins,
24 required types, one supplemental type, one definition body and 26 completed
payloads, with matching separate role counts. Unknown phases, extra records,
partial output and anything after the terminal summary fail.

All literal reference lookup, node decoding and sequential table checks are
byte-identical to the V1 reader. The same is true of its strict JSON parser,
canonical unbounded natural parser, count checks, literal Name helper and
type-sensitive `same_json`. This retains every accepted Name/Level/Expr
constructor and ordered field, rejects metadata, unknown/extra/missing fields,
duplicate JSON keys and forward/wrong-table references, and never expands the
expression tree exponentially.

`same_json` is used for every descriptor echo: the required type and both
supplemental fields. It requires equal Python types recursively before comparing
values, so a JSON number `1` or `1.0` cannot stand in for Boolean `true`.
`typed-json-fix.patch` isolates the three changes from the superseded V2 draft
`a2f13dfe…`. That earlier draft remains separate and must not be used for evidence
readback.

## Explicit universe-name presentation boundary

Literal Name nodes, including numeric and Unicode components, remain fully
reconstructed by the unchanged codec. The redundant outer
`level_parameters : List String` fields on the constructor/body records also
need comparison with the exact ordered Name values in the root descriptor.
This candidate uses the inherited strict ASCII string-component `name_text`
function for that display comparison. A nonempty parameter list containing an
anonymous, numeric-component or non-ASCII name therefore fails explicitly rather
than being approximated or ignored. If the actual output reaches this boundary,
an independently reviewed exact Lean `Name.toString` implementation is required
before that output can be accepted. The current reader does not claim that such
unsupported display names are absent from the actual output.

## Synthetic checks and their limits

`check_reader_v2.py` constructs one invented complete 7/24/1/1 log with minimal
`Sort` expressions, two ordered universe names, private/generated declaration
records, the constructor and body records, and the complete summary. It verifies
that all 26 DAGs and the separate supplemental/body records are reconstructed.
It then checks 34 independently specified rejection cases. Each rejection must
raise the expected `ValueError` message; an unexpected exception or successful
parse fails the test.

The cases cover wrong roles/schema/output fields, misplaced or unknown phases,
wrong identities, duplicate payload IDs, missing bodies, wrong global counts,
metadata, wrong table counts, changed source kind inventory, unsupported display
names and all three roles' descriptor echoes. The echo regressions include
Boolean-to-integer, Boolean-to-float, natural-string-to-number and reversed
universe-parameter arrays.

`synthetic-checks.json` records one successful synthetic fixture and 34 required
rejections. It explicitly sets `proof_acceptance`, `compiler_acceptance` and
`actual_audit_evidence` to false. These invented expressions are not the actual
public kernel types or section body. This report is implementation testing only;
it cannot substitute for authenticated actual output.

## Actual evidence still required

The reader writes all validated literal DAG tables and descriptors, the full
axiom inventory, the supplemental/body rows and a complete readback report.
Successful parsing says only that the representation and accounting agree.
Lean's structural roundtrip result, the compiled kernel declarations, actual
origin completeness, original mathematical contracts, source/compiler/config
identities and the original archive/output receipts all retain their separate
acceptance requirements. No V2 diagnostic job has been prepared or launched.
The 26 actual roles must be exercised and reviewed in the later full Audit.
