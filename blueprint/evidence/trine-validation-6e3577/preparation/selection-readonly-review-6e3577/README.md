# Read-only review of the original compactness-selection evidence

This bundle prepares a read-only transport wrapper for the unchanged original
compactness-selection evidence checker. The proof source, original workflow,
checker, and 2,225-entry inherited source map are fixed. The independent external
context pin in the launcher is deliberately unfilled, so the proof-artifact
review cannot run until the exact selected job has completed and its context has
been independently authenticated.

The launcher creates compiler/evidence review records. It does not promote a
blueprint node, change a source or manuscript, create mathematical acceptance, or
write Git objects, refs, pull requests, or repository metadata. The separate
original-contract source review passes for the scoped reduction; actual runtime
and current-main acceptance remain separate gates.

## Fixed identities

| Input | Required identity |
| --- | --- |
| Repository | gexahedron/unit-vector-flows-lean |
| Proof source | 49007d9d917813ecb02bab076f95806765472c1f |
| Original run | 47903016041, attempt 2 |
| Selected job | 147269459287, named compactness-selection |
| Immutable run head | bc908077c4f74ab2dca565c5132f11ad77503426 |
| Original branch | codex/validate-trine-proof-pins-20261207-6e3577 |
| Original workflow | .github/workflows/trine-pins-6e3577.yml |
| Original workflow Git blob | ff58ed1812b51fb4de3bdf50710b8121cc1a63fc |
| Original workflow SHA256 | b299372b18c7348c60474a12a32e768a44e9e2e5d4f67001021fba3de9ec37b9 |
| New evidence artifact name | trine-6e3577-evidence-49007d9d917813ecb02bab076f95806765472c1f-2 |

The run must be completed and this exact selected job must have succeeded.
The actual overall matrix conclusion is preserved, including a non-success
conclusion caused by another job. The historical equation job 147269461726
carried into the attempt-two job listing cannot establish fresh selection
success. Source-490 attempt-one and source-e0c equation artifacts are rejected.

The original conditional checkpoint-fetch step may legitimately be skipped
after a cache hit. The launcher neither requires nor downloads a checkpoint,
and it does not interpret the original producer's checkpoint configuration as
proof of an actual download. Breaking recovery receipts and its post-upload
final-result record do not apply to this original selection workflow.

## Independent external context

Prepare one small JSON envelope only after independently reading the completed
run, the exact selected job and all its steps, the source-490 suffix-two artifact
metadata, and the complete selected-job log. Do not derive this envelope from
the evidence ZIP.

The envelope uses schema trine-selection-readonly-external-context/v1 and has:

- repository and source_commit matching the fixed values above.
- authentication.source equal to independent-github-api-and-completed-job-log,
  and authentication.archive_fields_used_as_authority equal to false.
- run: the authenticated attempt-two run API response, including id,
  run_attempt, head_sha, head_branch, path, event, status, conclusion,
  repository.full_name, and head_repository.full_name.
- job: the exact selected job API response, including id, run_id, run_attempt,
  head_sha, name, status, conclusion, and the complete steps array. Control and
  upload step start/completion times are required for the log boundary checks.
- artifact: the exact new evidence artifact API response, including id, name,
  size_in_bytes, digest, expired, and workflow_run.id/head_sha.
- job_log: run_id, run_attempt, job_id, exact raw bytes, and lowercase sha256.
  Preserve the original UTF-8 bytes, including a BOM if present.
- execution: the exact 12-field identity JSON actually emitted by the original
  selected-job control step: repository, control_path, control_commit,
  control_blob_sha, control_sha256, source_commit, requested_source_commit,
  event_commit, workflow_ref, run_id, run_attempt, and acceptance. The last three
  original identity values keep their original string representation; acceptance
  is identity-only-no-proof-acceptance.
- workflow_contents: requested_ref equal to that actual control_commit,
  requested_path equal to the original workflow path, the exact GitHub API
  contents URL with that ref, and response containing the authenticated
  contents-at-control response, including its complete base64 workflow bytes.
- flat_context: the exact projection described below.

The flat context is derived exclusively from those independently authenticated
fields: repository, source_commit, run_id, run_attempt, job_id, run_status,
run_conclusion, job_conclusion, artifact_sha256, control_commit,
control_blob_sha, event_commit, and workflow_ref. artifact_sha256 preserves
the API form sha256:<64 lowercase hexadecimal characters>. The original
workflow's emitted run_id/run_attempt are strings, while these flat run/job
identifiers are integers. The launcher checks exact equality of the supplied
flat projection before opening the ZIP.

The wrapper re-reads the exact run attempt, job, and artifact API endpoints,
comparing the consumed identity, completion, and success fields. It deliberately
does not compare mutable pull-request association arrays. It also fetches the
immutable original workflow blob and checks its bytes against the independently
pinned contents-at-control response.

The complete log must match its independent byte count and SHA256. The original
control JSON is accepted only as actual output after the closed command echo in
the unique control step's time window. The upload ID, size, bare action-output
SHA256, and artifact URL must come from the unique upload step. Echoed shell
text, duplicate records, wrong step windows, and the wrong source/attempt
artifact cannot substitute.

Once this envelope is reviewed and published as a small immutable Git blob,
replace only CONTEXT_PIN in the launcher with its Git blob, SHA256, and byte
length, recompute the launcher pins in the workflow, and review the exact diff.
The unfilled template must not be launched as a proof review.

## Unchanged checker and separate supplemental census

The original command remains:

~~~text
python3 review_trine_evidence.py selection-evidence.zip \
  --profile compactness-selection \
  --context selection-flat-context.json \
  --upstream-sources compiler-source-map.json \
  --output selection-evidence-review.json
~~~

There is no --job-log option in this frozen checker. The launcher authenticates
the complete log itself and supplies only the independently verified flat
context to the original CLI. The checker and its output bytes remain unchanged.
Its original profile retains the fresh-root, compiler/ABI, source inventories,
six-part output, actual import/companion, audit, standard-axiom, and Check-last
gates.

After that checker succeeds, a separate child with GitHub and Actions tokens
removed reopens the same digest/size-authenticated ZIP through the exact frozen
Evidence class. It calls shards("source-inputs", SOURCE), requiring the hashes
of all 23 additional paths in the independent supplemental manifest. Missing
or conflicting entries fail the overall review. The ZIP handle is closed on
positive and negative paths.

This supplemental gate preserves the 2,225-entry map. Its separate receipt binds
the same source/run/attempt/job, artifact ID/digest/bytes, frozen reader identity,
original checker report digest, supplemental manifest identity, and each checked
path/hash. The source Git blobs and byte lengths in that list are independent
source-review provenance; the archive relation checked here is its source-input
SHA256 for each path.

The supplement is deliberately bounded. It authenticates 23 additional source
identities along the reviewed import traversal and records 28 further absent
import paths that were not expanded. It does not establish complete recursive
closure or claim that those 28 paths exhaust every omission. The source review
of the original action and direct theorem interfaces, the bounded import
identity review, and runtime evidence are separate records.

## Transport, output, and bounds

The fixed repository GET transport is reused byte-for-byte from the breaking
read-only launcher whose nine network/byte-boundary fixtures passed on hosted
run 48023892776, attempt 1, job 147331559513. No new mathematical profile is
introduced here.

Only fixed api.github.com repository GET requests receive the read-only token.
Authenticated redirects are disabled. Signed download requests are newly
constructed without Authorization or Cookie headers, with HTTPS host and
redirect bounds. The complete evidence ZIP is limited to 512 MiB; the frozen
Evidence reader independently enforces its uncompressed bound and inventory,
path, duplicate-member, and symlink checks. The separate multi-gigabyte recovery
checkpoint is never downloaded.

The original checker report is bounded to 256 KiB and emitted exactly in ordered
16 KiB base64 parts with lengths and per-part/whole SHA256. Oversized output
fails instead of truncating a review. The separate supplemental receipt must fit
one 16 KiB part and is emitted with its own exact length, SHA256, and base64.

The output artifact contains:

- selection-evidence-review.json: unchanged original checker bytes.
- selection-supplemental-source-census.json: separate bounded prerequisite check.
- independent-selection-context.json: the exact pinned external envelope bytes.
- selection-flat-context.json: the independently verified projection.
- launcher-provenance.json: actual launcher/control identities and all input
  and output bindings, with explicit no-acceptance/no-write fields.
- inline-report-manifest.json: original report reconstruction instructions.

The standalone bundle manifest records exact source identities; the workflow
template is still an unfilled-context preparation. The root agent alone decides
whether to publish and run a later independently reviewed pin-filled template.

## Focused offline fixtures

The twelve test methods exercise only new selection identity/projection,
step/log, unchanged-CLI, and supplemental-census boundaries. They do not rerun
the nine unchanged transport tests. Tiny invented census ZIPs test the additive
reader boundary only; they are not full proof evidence and never establish a
Lean or mathematical result.

The fixture environment needs four exact files: the selection launcher, its test
module, the frozen common reviewer, and fixtures/original-proof-workflow.yml.
All four are pinned in the bundle manifest. With those files loaded under their
recorded relative names, the command is:

~~~text
python3 -m unittest -v test_trine_selection_review_6e3577
~~~

Fixture execution and proof-artifact review are different events. Preserve the
actual hosted fixture observation when it exists; source-only preparation alone
does not establish that the fixtures executed.
