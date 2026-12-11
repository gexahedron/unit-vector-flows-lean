# Independent evidence extractor source review

Reviewer: `claims_audit`, 10 December 2026. The extractor and workflow were
authored by `cache_ci`. This review covers their source and compatibility with
the unchanged standard CI controller. It does not certify a future artifact,
mathematical statement or blueprint status.

## Reviewed sources

| Source | SHA-256 |
| --- | --- |
| `tools/lean/continuation_phase_extract_5e363.py` | `035d80f23a648893713a170591c5466fc33560f4175396778b438263479b8232` |
| `.github/workflows/continuation-phase-evidence-5e363.yml` | `e8e41bb598be1de1b7b6d3ecf476a6c86800ca42da5343669d14535bf1a8aa06` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| `.github/workflows/lean-ci.yml` | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |

Result: **pass for evidence transport and source binding**. The extractor's
output remains compiler evidence requiring separate original-contract,
complete exported-type/body and axiom review.

## CI schema and strict scope

The actual `ci.py` implementation was read alongside the extractor. Its
`plan.json` uses `jain-lean-checkpoint-v1`; its strict summary has status
`strict-roots-passed-review-required`; `strict-results.json` contains individual
records and an audit inventory. The extractor checks these actual shapes.

The plan must name the exact continuation phase action and exactly the seven
implementation roots plus two audit roots. Its source hashes must equal the
pin. The summary must identify the same plan and compiler configuration and
report successful strict checks. Every owned root must have a successful,
input-stable strict receipt using the pinned compiler, warning-as-error and
single-thread flags. Its complete log and all owned outputs must have the
receipt's hashes, and no unreceipted strict owned output is permitted. The
inherited dependency record must identify the same owned roots and stable
borrowed inputs.

These are checks of standard compiler receipts, not an independent execution
of Lean. The preserved controller, workflow, source and provenance records
remain available for a reviewer to establish what generated those receipts.

## Producer and source identity

The extraction is restricted to the repository and this contribution branch.
It requires a completed successful standard `lean-ci.yml` pull-request run
with the pinned head commit, branch and attempt. The artifact must belong to
that run, use the matching attempt-specific name, and match the pinned ZIP
size and SHA-256 digest. The checkpoint's producer records must identify that
same repository, run, attempt and executed pull-request merge commit.

The nine Lean source files are fetched at the executed commit and checked
against the plan and pin. The three configuration files are checked against
the compiler identity. The exact contribution manifest and the executed
controller/gate/workflow sources are also preserved. This distinguishes the
pull-request head from the actual merge commit executed by GitHub.

## Byte preservation and archive handling

The downloaded ZIP is hashed as bytes. Its inventory must be exactly the TAR
and checksum file. The TAR digest must match that checksum. The TAR is then
streamed, with every regular-file member checked against the checkpoint's
complete inventory and hash. Duplicate members, missing members, additional
members, symlinks, noncanonical paths and traversal paths are rejected.

All selected run files are exported from their original byte streams without
text decoding, newline conversion, filtering or truncation. Source API base64
is decoded to the original bytes and checked against the stated byte count.
The report records the byte count and hash of every preserved payload written
before the report itself. The final report has no self-referential hash and
must be bound by the final packet or archive digest during evidence review.
The streamed archive and exported packet have explicit size bounds, and the
workflow has a finite timeout. The extractor never restores a cache, runs
Lean, edits source files or changes acceptance metadata.

## Workflow authority and publication boundary

The workflow has only repository-content and Actions read permissions;
checkout does not persist credentials. It invokes the extractor and uploads
the resulting packet only if extraction succeeds. The exact inspection
checkout is recorded in the packet. No controller change or automatic
mathematical acceptance is introduced.

The final immutable pin and the actual extracted packet still require review
after a successful strict producer exists. In particular, this source review
alone does not establish that the Lean declarations compiled, that their
types match the original action, or that their recursive axiom dependencies
are acceptable.
