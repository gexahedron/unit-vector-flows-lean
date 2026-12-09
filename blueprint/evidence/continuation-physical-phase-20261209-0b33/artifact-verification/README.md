# Original integration artifact verification, 0b33

This is an **unexecuted verification recipe**, based on integration source
36152f9966cc77f7e13be7c58d9f74af4312dcac. It adds only the standalone verifier,
its isolated workflow and this note. No producer artifact has been selected
or accepted, and no producer success is asserted here.

Keep these new executable files on the isolated review and verification
branches. The active integration descendant guard does not admit a new
tools/lean verifier. Only subsequent review/result evidence belongs in the
active integration or primary evidence tree.

## Publication and required input

The review checkpoint belongs on
codex/continuation-phase-artifact-review-0b33. Its push does not match the
workflow's execution branch. An independent non-author must review the three
files before the root agent publishes an execution commit on
codex/continuation-phase-artifact-verify-0b33.

An execution commit must add a real, reviewed file at:

    blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/pins.json

The input must contain exactly these keys. This note deliberately provides
no placeholder or invented producer IDs or digests.

| Key | Required meaning |
| --- | --- |
| schema | continuation-phase-artifact-verification-pins-0b33/v1 |
| run_id, run_attempt | Actual successful original integration workflow run and attempt |
| job_id | Its successful fresh-integration-roots job |
| source_commit, source_tree | Exact original event Git commit and root tree, both 40 hexadecimal characters |
| workflow_sha | Actual original workflow commit; this push/dispatch lane requires it to equal source_commit |
| event | Original push or workflow_dispatch event |
| artifact_id | Original uploaded integration evidence artifact |
| artifact_zip_bytes | Exact original ZIP byte length |
| artifact_zip_sha256 | Original ZIP SHA256, corroborated by GitHub artifact metadata |
| evidence_tar_sha256 | Original inner evidence.tar.gz SHA256 |

The original artifact name is derived from the pinned run ID and attempt.
The verifier fails closed if a run is unsuccessful, pins are absent, an
artifact has expired, metadata disagrees, or any complete evidence check
fails. The workflow has contents:read and actions:read permissions only.
It creates no issue, comment, commit, cache, release or artifact.

## What the verifier checks

The standalone Python file reads the original packet as data. It does not
import its Python helpers, execute archive code, invoke Lean or Lake, or
call the producer's scope/pack functions under substituted environment
variables. Original producer identity and the actual verifier identity
are reported separately.

The checks bind the real run/job/artifact to their pins; validate the whole
ZIP digest and byte count, the exact three-entry ZIP inventory, the inner
archive digest and sidecar, both copies of manifest.json, every original
file size and SHA256, and the exact regular-file tar inventory. Paths,
duplicates, symlinks, sparse/special members and encrypted ZIP entries are
rejected. The original bounded payload limit is retained.

The archived sources are independently compared with the pinned producer
Git tree and blob identities. The original main-preserving four-parent
composition, predecessor namespace, current descendant whitelist,
protected audit/manifests, official compiler record, configuration and
unchanged common gate hashes remain checked. The reviewed original packer,
workflow and integration audit blobs are pinned.

The original common plan must select precisely all 34 implementation
owners and the separate integration audit. All 35 original fresh receipts
must report passed, exit 0 and stable inputs with their exact source and
compiler hashes and serialized warning-as-error M10000 command. Every
included one of the 210 compiled companions and every fresh compiler log
is rehashed. Original inherited-input stability records and included
owned-import bindings are checked as records. Both incremental and fresh
driver logs must be present.

The audit transcript must contain exactly the saved ordered 265 public
heads, their complete elaborated types, all 57 expanded definition bodies,
all actual-origin recursive-axiom rows, all 34 owner summaries and one
matching total summary. Public types and actual origins must agree; all
observed recursive axioms must belong to propext, Classical.choice and
Quot.sound. The original transcript corroboration must match the actual
fresh audit log and saved inventory.

These are independent integrity and record-consistency checks. They do
not re-run the kernel or prove the correctness of the original compiler.
The compiler binary and omitted dependency payloads are not included in
the bounded packet and are explicitly **not rehashed by this verifier**.
Their original recorded hashes and stability results remain provenance,
not new artifact qualification.

## Separate exact source graph

The original plan contains only its 35 selected roots; the inherited
artifact namespace may be larger than the actual source closure. The
verifier therefore reconstructs the transitive JainFirst source import
graph independently from the exact pinned producer commit.

The parser follows the reviewed nested-comment/string-aware logic at:

    d92059a5f356a3e652b60f7b5110242a108cac14
    blueprint/evidence/continuation-physical-phase-0b33/integration-graph-81c91c4f/analyze_graph.py
    Git blob c25f3f6817e8ce03724c4e7b07695088f4f34830

A task-owned temporary bare Git object view is fetched from the fixed
repository at the pinned commit. A fixed named promisor origin allows
on-demand retrieval of a reachable source omitted by the 2 MiB fetch
filter; the same 8 MiB source read bound and exact blob checks still apply.
Hooks, outside Git configuration,
credential helpers, replacement objects and HTTP redirects are disabled.
No source checkout or source-code execution occurs. Git uses an ephemeral
child-environment header; neither tokens nor signed download URLs are
printed. The original artifact downloader independently strips
Authorization on cross-host redirects.

The fetched commit and project tree are checked against the producer
identities. Each visited source body is hashed against its Git blob and
given a SHA256. The complete module/path/blob/SHA/import inventory,
dependency-first ordering, actual module count and source classifications
are emitted. No historical closure count is imposed. Membership of
DiscCollarPreglueCloseness.RadialFromCapture and Shell is reported explicitly.
This source graph is not a dependency output qualification or a compiler
result.

## Recovering the complete transcript

A successful verification job emits the original manifest, plan, summary,
strict-results, strict-inherited, scope record, transcript corroboration,
saved declaration inventory, complete fresh integration audit log, and
the separately reconstructed source-graph inventory as bound byte streams.

For each stream, PHASE_VERIFIED_STREAM records its name, original byte
length, SHA256, encoding and number of chunks. PHASE_VERIFIED_CHUNK carries
consecutive zero-based indices, byte lengths, SHA256s and Base64 data in
3072-byte pieces. PHASE_VERIFIED_STREAM_END repeats the complete binding.
The final PHASE_ARTIFACT_VERIFICATION_END records the total stream count.

To review a transcript, obtain the actual verifier job log, collect the
named stream's chunks in order, require every index exactly once and no
extra index, decode Base64, check each chunk's byte length and SHA256,
concatenate the bytes, and verify the stream's whole length and SHA256.
Require matching start/end records and the final complete-stream count.
A clipped UI preview, missing chunk, absent final marker or interrupted
job is not complete evidence. Preserve the actual job log and original
producer/verifier IDs when saving review evidence.

GitHub command parsing is disabled while emitting the data streams;
original content cannot invoke workflow commands. Data are encoded rather
than silently truncated. No original or peer archive is republished.

## Independent review still required

The non-author must inspect the fully recovered public types, expanded
bodies and origin/axiom transcript against the paper and original analytic
contract. That mathematical review is a separate decision. The verifier
always reports independent_mathematical_review:pending and
full_action_acceptance:false, even when every integrity check succeeds.

This recipe supplies no merge decision or new proof claim. The original
full audit and unchanged common gates remain the producer's acceptance
path. Timeouts and failures stay failures: TERM is sent after 25 minutes,
before the 30-minute step and 35-minute job limits, and no success packet
is synthesized after interruption.
