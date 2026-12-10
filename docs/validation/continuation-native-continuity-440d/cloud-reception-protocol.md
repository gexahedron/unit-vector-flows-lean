# GitHub-only evidence reception protocol (source proposal)

This is a source-only fallback for an unavailable local executor. No consumer
workflow or placeholder producer pins have been published. Launch requires an
actual completed, successful producer and independently reviewed exact pins.

## Immutable source drafts

- Reviewed receiver: SHA256
  6650a7173ae8ba6602030ad5fb9b0eb9a03d5d9060805749783ca1ab8a444572.
- Transport helper: Git blob 696a257a512a34e69b1c019c9d440ba4dfbc7f30,
  17,533 UTF-8 bytes; SHA256
  02ecdf627d0781c366a6d335dfbfbee4def4fc945b11e3415b2eb8740cd4523e.
- Consumer workflow: Git blob b165b48a8bf7f99ce90cd0b4c73bdbb4f41ce790,
  4,995 ASCII bytes.
- Root's cloud decoder is reviewed and pinned separately; use its final repaired
  version, including the full 16 MiB binary-boundary test.

The helper's embedded Python selftest has not run because the executor is
unavailable. The workflow runs it before downloading anything. Root reports
passing cloud-decoder tests for complete two-part Unicode/text and binary
reconstruction, ten negative cases, three SHA256 vectors and one UTF-8 vector.
The independent reviewer has accepted the helper and workflow sources, including
the focused actual protocol()/emit() fixture. That prepared fixture exercises
Unicode, non-BMP characters, CRLF, 65,797 binary bytes across the 48 KiB read
boundary, padding, frames, full hashes and changed-part rejection. Its execution
remains a required first step of the eventual consumer run.

## Launch prerequisites

Create a new consumer branch from current main, adding only the receiver,
transport helper, reviewed input files and the distinct consumer workflow.
Do not carry the proof-source changes into this consumer PR: its job reads
compiler evidence and does not rebuild Lean. The proposed exact branch name is
codex/continuation-native-evidence-receive-440d.

The input directory is
docs/validation/continuation-native-continuity-440d/hosted-reception/
and must contain pins.json, artifact-provider.json and workflow-run.json.
These are the reviewed receiver's complete inputs, including raw provider JSON
hashes, immutable artifact id/digest/size, producer run/attempt, distinct provider
head and actual integration commit, compiler/configuration identity and all 65
source hashes. No field is inferred from unverified archive content.

The workflow uses a sparse checkout of those files and the two helpers, Python
3.12 for reception, explicit Python>=3.11 guards, contents:read and actions:read.
GH_TOKEN is scoped only to the immutable artifact download. No Lean installation,
contents-write token, producer modification or peer cancellation is involved.

## What is retained

The unchanged reviewed receiver first verifies the full producer ZIP, gzip and
every checkpoint inventory member, and then retains its original filtered output.
The transport helper checks those retained hashes again.

The compact archive includes every receiver output, all 48 owned strict facets,
all 8 owned logs, complete original 65-root compiler metadata, the checkpoint
inventory, and an additional consumer manifest. No dependency binary body or raw
producer ZIP is republished. The raw producer ZIP is deleted after verification
before the compact package is created.

Direct text transport includes the COMPLETE owned Audit first, all other owned
logs, original plan.json, summary.json, strict-results.json and
strict-inherited.json, receiver report, provider/run/pins JSON and the consumer
manifest. Types, definition bodies, origins, axioms, import rows and compiler
records are not filtered. Their original byte counts and SHA256 values accompany
the text. The full checkpoint inventory is additionally available in the compact
archive; it is not needed to inflate the directly supplied compiler metadata.

## Bounded log protocol

A read-only connector request successfully returned 3,250,278 UTF-8 bytes from
completed upstream job 148299818894: 5,436 lines, the known evidence checksum,
strict-pass marker and final post-job cleanup were present, with no truncation
notice. This is an observed successful size, not a documented connector ceiling.

Each body is limited to 2,490,000 weighted bytes, including 64 bytes of timestamp
allowance per line. Small begin/end frames and the job's normal setup output fit
within the remaining empirical margin. Every body line starts JAIN440D_ and
contains no raw embedded newline. JSON text segments use ASCII escapes; decoding
them reconstructs the original UTF-8 text exactly.

The receiving job always emits part 0. If the actual package and required text fit,
there are no additional jobs or artifact handoff. Otherwise, only necessary
remaining parts run with max-parallel:1. Their temporary handoff artifact contains
only the owned transport parts, its manifest and the hash-pinned helper.

The current bounds are a 16 MiB compact archive and at most 32 transport parts.
Exceeding either bound fails explicitly; it cannot silently omit records or
bodies. The consumer is final-only. Failed-producer reception needs a separately
reviewed progress-mode adaptation.

## Cloud reconstruction

Each job contains one JAIN440D_EXPORT_BEGIN/EXPORT_END pair. It identifies the
consumer run/attempt/commit, part index/count, exact part byte count/hash, whole
payload byte count/hash, and archive byte count/hash.

Remove only the known outer GitHub timestamp/line framing. Require matching
begin/end descriptors, complete contiguous part indices without duplicates,
identical global descriptors, and the expected consumer identity. Reconstruct
each body using its original LF line endings, verify every part SHA256, concatenate
parts in order, and verify the whole payload SHA256.

JAIN440D_TEXT_BEGIN names a file and its byte count/hash. Ordered JAIN440D_TEXT
records hold JSON strings; concatenate their decoded values. Require the matching
TEXT_END, exact segment count and original UTF-8 byte count/hash. This supplies the
actual Audit and original compiler metadata without ZIP or gzip support.

Ordered JAIN440D_B64 records carry the compact archive. Require the matching
ARCHIVE_BEGIN/ARCHIVE_END, segment count, decoded byte count and SHA256. Root can
publish these verified bytes using GitHub's base64 blob input, while publishing the
reconstructed original text files directly.

Missing markers, changed bytes, inconsistent identities or incomplete part sets
are failures. Do not mix consumer attempts. With the current attempt-specific
handoff name, retry the receiving job together with its dependent jobs if needed.

Transport completion does not establish mathematical acceptance. Independent
review of source bindings, the actual full 65-root gate, complete Audit and
original paper contract remains required.
