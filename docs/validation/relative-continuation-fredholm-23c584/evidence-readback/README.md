# Read-only receiver evidence readback

This inactive transport helper makes complete existing receiver files reviewable through decoded job logs when the local execution environment is unavailable. It does not run Lean, restore a cache, access the network, write files, alter the receiver or accepted publisher, or assert mathematical acceptance.

The implementation is 100 lines. Its request binds the exact SHA256 of the receiver's `verification.json` and `evidence-files.json`. It accepts only the receiver's completed evidence-consistency status, checks the index's verification digest, and requires each selected file to match the original retained inventory by length and SHA256. Every component of a requested relative path must be canonical and free of symlinks. Each whole file is hashed before output and again afterward; metadata is rehashed afterward too.

## Frames and bounds

The exporter emits `FREDHOLM_READBACK_BEGIN`, contiguous `FREDHOLM_READBACK_CHUNK` frames, then `FREDHOLM_READBACK_END`. The beginning and end both contain the full selected manifest, metadata pins, request digest, and raw exported-byte count. Chunks contain the exact path, absolute byte offset, byte length, SHA256, and base64 of at most 8,192 original bytes. The end records the exact chunk count and transport completeness. It retains the label `mathematical_acceptance: pending independent review`.

A selection has at most 64 unique files. Each source file is at most 90 MiB and every export is at most 4 MiB of raw data; the unbound template proposes 1 MiB to keep decoded logs manageable. A row selects a single contiguous half-open interval `[start,end)`. `whole_file` must equal whether that interval is exactly `[0,bytes)`; a partial range cannot claim a complete file. Oversized, missing, changed, malformed or conflicting data causes failure. There is no truncation path. An interrupted or failed transcript without the final matching manifest is incomplete.

For offline reconstruction, require matching begin/end manifests, exactly the stated chunk count, the requested path for every chunk, contiguous offsets covering the exact selected intervals, every decoded chunk's length and SHA256, and the total byte count. Before treating a file as fully read, its assembled intervals must cover the whole file exactly once and its reconstructed length/SHA256 must equal the original receiver inventory. A partial interval is transport progress only.

## Concrete pre-acceptance route

The successful, immutable receiver's output already contains all required records. First export its complete `verification.json` and `evidence-files.json`, together with `required-head-index.json` and `audit-summary.json` where the bound permits. For the initial same-job metadata readback, a separately reviewed workflow can bind a selection to the hashes of the just-written receiver outputs; those hashes remain observations until the complete frames are independently reconstructed and checked against that exact receiver/proof provider. The exporter itself never creates a request or stages an artifact.

Use the resulting original inventory to bind later immutable selections for all six `contracts/*.json` files and all six `audits/*.json` files: RawSectionAudit, CompactAudit, MovingAudit, CompactSelectedAudit, CompactCylindricalAudit, and MovingRegularAttachmentAudit. These are the existing complete 70 required-check records over 67 distinct heads, their three definition bodies, and the exhaustive origin/declaration events. If the selected bytes exceed the requested bound, use explicit contiguous ranges in separate read-only jobs; do not omit or summarize records. Any later artifact staging must separately authenticate the exact receiver provider, ZIP and original inventory before invoking this helper.

The accepted publisher remains unchanged and still requires a separate immutable independent mathematical acceptance record with complete-record and original-contract review. Successful readback alone does not satisfy those gates.

## Request and execution

`readback-request.template.json` is unbound and cannot run: its two metadata hashes are null and its selection is empty. A bound row has exactly `path`, `bytes`, `sha256`, `start`, `end`, and `whole_file`. All file lengths/digests come from the exact receiver inventory, except the two metadata files whose full bytes are independently pinned.

```sh
python3 tools/lean/relative_parameter_fredholm_readback_23c584.py --root VERIFIED_RECEIVER_DIRECTORY --request BOUND_SELECTION_JSON
python3 -m unittest discover -s tools/lean -p test_relative_parameter_fredholm_readback_23c584.py -v
```

The focused tests cover complete and partial roundtrips, metadata bootstrap, missing/tampered files, unsafe paths and symlinks, partial ranges falsely labeled complete, export limits, pinned metadata/incomplete receivers, mutation during export, and detection of a missing frame by a reconstruction consumer. They use synthetic transport fixtures and make no proof claim.

No workflow is added or activated by this checkpoint. The tests have been written and source-reviewed but have not been executed while the execution host is unavailable. They must run before this helper is used for evidence acceptance review.
