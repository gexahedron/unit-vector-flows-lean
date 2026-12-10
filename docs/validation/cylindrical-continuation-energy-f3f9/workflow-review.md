# Independent validation-workflow source review

Reviewer: `paper_audit`, independent of the proof authors and the workflow author.
Review kind: source-recipe review only. The actual run, fresh outputs, audit
inventory and complete theorem types remain required acceptance evidence.

## Reviewed recipe

The reviewed file is
`.github/workflows/cylindrical-continuation-energy-f3f9.yml` with SHA-256
`96394b45bff45a0c0d115d6ec7ef42e7915c5a668cdd41cf7592a6fb6baf1de6`.
It is present in local source tree
`41f6dc2163e75fe5b59118c25d97d5801adaa709`.

Source-level decision: **PASS**. No blocking flaw was found in the
source binding, fresh-owned-root procedure, fallback guard or evidence
preservation. This decision grants no compiler acceptance.

The job checks out the triggering source SHA, verifies it against HEAD,
and verifies fixed SHA-256 values for the common controllers, toolchain
and locked dependency configuration. Those six hashes were independently
recomputed from the reviewed checkout. The native cache key is asserted
to be `46bc52e7df9951794fac271d46a5013a`.

The unchanged planner includes all changed Lean sources and the explicit
contribution roots. The manifest includes the seven implementation modules
and their exhaustive audit. The unchanged fresh checker separates borrowed
dependency outputs from owned outputs, removes owned outputs before the
fresh check, records source/import/compiler receipts, and verifies borrowed
dependency stability. Cache availability alone cannot satisfy that gate.

## Independently verified donor metadata

The following was independently read from the repository's GitHub Actions
API, not inferred from the workflow author's report:

| Field | Verified value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Run | `48140773657`, completed with success |
| Workflow | `.github/workflows/lean-ci.yml` |
| Source SHA | `b14a17d1d2d8d0c93267080b0a2d1d783ad6c969` |
| Artifact | `16206578058`, `lean-checkpoint-1` |
| Artifact expiration | Not expired at review |
| Artifact digest | `sha256:c4f5c6be8facc7b1edd67d45f6d8d816cbedfe9690ecff89a7bb388cf370e802` |
| Artifact size | `3473400832` bytes |

The artifact metadata was obtained through the run-artifacts listing.
The workflow retrieves the same metadata and asserts its provenance before
calling the unchanged `ci.py fetch --attempt 1 --allow-pr`. The broader
native cache restore and this donor are build accelerators; neither is
accepted as a new proof check.

The donor is optional only when a complete compatible dependency cache is
already present. On donor failure, the new guard requires `lake --no-build`
to resolve the twelve fixed existing boundary imports, in the exact
native ABI cache namespace, before the proof checker runs. Thus a missing
donor plus incomplete dependency cache fails at that guard instead of
silently starting a large cold dependency rebuild. This guard was
independently reviewed after its addition.

## Preserved evidence

The evidence step runs even after a build failure when planning succeeded.
It rechecks HEAD against both the plan and the triggering source SHA and
requires a clean tracked tree. It preserves every planned source, the
manifest, workflow, common controllers, locked configuration, plan,
latest-run pointer and available donor metadata.

The scoped artifact includes the entire run receipt/log tree except the
borrowed strict namespace. Only planned owned-root output companions are
then copied from that namespace. The original audit stdout, including raw
expression DAGs, is retained by the common run logging. The artifact records
run ID/attempt, workflow SHA/ref, cache and donor outcomes, and a SHA-256 and
byte-count inventory of every preserved file. The inventory intentionally
does not hash itself. Incremental cache publication is separate from the
scoped evidence artifact.

## Acceptance still required

An actual successful run must be checked for matching source hashes,
fresh owned roots, complete recursive axiom inventory and full elaborated
types. Those types must be read against the original complete endpoint,
neck, parameter, degree and selected-data contract. Failure artifacts and
partial progress remain diagnostic evidence only. No status change from
Open to Formalized is justified by this workflow source review alone.
