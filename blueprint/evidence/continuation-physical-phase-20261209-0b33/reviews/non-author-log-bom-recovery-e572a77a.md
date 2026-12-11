# Independent review: bounded BOM compatibility for the original-log recovery reader

Date: 2026-12-10 UTC. Reviewer: `/root/publisher_final_review`, non-author of this reader repair and the original verifier.

## Decision

**GO for the exact additive reader candidate e572a77af676108e0d38fdd9f1657d85c3e05624.** Its only runtime change accepts at most one U+FEFF immediately before a timestamp matching the existing timestamp grammar, at the start of a protocol line. This is a bounded transport-format compatibility correction. No original log bytes are normalized or removed, no original verifier or mathematical source changes, and no acceptance requirement is weakened.

This source GO permits applying the exact reviewed reader to the already reconstructed original successful log with its actual hash, unchanged producer pins and genuine verifier identity. It is not a real-log recovery result, original-artifact acceptance or mathematical acceptance. The ten complete streams and final end marker still must be recovered successfully, and the fresh actual audit bytes must still be bound to the completed mathematical reviews.

## Exact objects inspected

I independently fetched the candidate commit and all three added files, the preserved original reader and the exact successful b47 verifier script. The candidate tree is 7f50a8e811ba193f08dcddb9d31bebf9bd87ec98, with sole parent b1d12c2856251ef7f1779713ee9b971619a0db89. Its complete three-file delta consists only of new owned dated evidence files; it does not modify existing files.

| Object | Git blob | UTF-8 bytes | SHA256 |
| --- | --- | ---: | --- |
| New recover_verifier_log_api_accept_bom_0b33.js | 13abcbb9a216ab293fd9268948c6e45e1ca9c1fb | 34869 | eb5116fe2cc65adb52e6586d9ba2e46235d6205745e4a66dbbf03b95796c01a7 |
| Preserved recover_verifier_log_api_accept_0b33.js | 87c509f705f377b519e55cc81ac464851843ddf5 | 33601 | 975c57c053acb23a0608ad630f689ecc0e35e17fd81a91b1513f953fb273e9c7 |
| recovery-bom-self-test.json | 2146227135886771c2ab110815366db55d64f059 | 1741 | 944f633ea043b5e09333777a0de0a8112561f5c7253f2ef420491790300085bc |
| root-log-bom-compatibility-diagnosis.json | bb74b23b9847af2bd8acf4e379b006cd26ff8999 | 2226 | cf4cb1224457bf9fbd9c83eb20b4ceaebea446d9ea75a9c46dc9262f57b2ddc8 |
| Successful b47 original-artifact verifier | 8d22ad034c0f99789514e15379c2a9ff4327108c | 50866 | 03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559 |

The reader and test files are under `blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/`. The diagnosis is under the sibling `reviews/` directory. The original verifier remains `tools/lean/continuation_phase_artifact_verify_0b33.py` at b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8.

## Exact source-delta analysis

I computed a complete line comparison of both reader sources. It contains one replaced runtime line and eighteen added self-test lines: nineteen additions and one deletion in total. I read every changed line and the surrounding recovery/identity checks.

The old prefix is structurally:

`^(?:TIMESTAMP )?(PHASE_[A-Z_]+) (.*)$`

The new prefix is structurally:

`^(?:(?:\uFEFF)?TIMESTAMP )?(PHASE_[A-Z_]+) (.*)$`

Here TIMESTAMP is exactly the unchanged original grammar: four-digit year, two-digit month/day/time, optional fractional seconds, Z and the existing separating space. The BOM group is nested inside the optional timestamp group and is itself optional with multiplicity at most one. It cannot match a BOM before an untimestamped protocol, a double BOM, a BOM after the timestamp, or a BOM standing in place of the timestamp. No blanket trim, replace, Unicode normalization, malformed-line skip or broader whitespace allowance is introduced.

I then removed exactly the six new tests and reversed only that runtime line. The resulting complete source equals the original reader byte-for-byte, including its comments, newline layout and pinned verifier SHA256. Its SHA256 recomputes to 975c57c053acb23a0608ad630f689ecc0e35e17fd81a91b1513f953fb273e9c7. Thus no other parser, identity, cryptographic, stream or acceptance branch changed.

The input log is still UTF-8 encoded and hashed before protocol parsing. All U+FEFF bytes remain in that hash. The protocol prefix is recognized for extracting the marker and JSON; stream payloads are not rewritten. All producer/verifier identities, explicit pins, report schema and source hash, exact ten-stream order, duplicate/missing/chunk-order checks, canonical base64 checks, chunk and whole-stream hashes, per-stream ends, final marker, and machine-only acceptance boundaries remain identical to the prior reviewed helper. Structural BOMs inside JSON or between the marker and JSON remain rejected by the unchanged JSON parser. Legitimate data content within JSON strings is governed by the original parser and digest checks, unchanged by this repair.

## Independently executed tests

I evaluated the exact new helper in the available JavaScript runtime and called its selfTest with the exact remote b47 verifier source. **All 44 tests passed.** The complete returned JSON equals the separately saved recovery-bom-self-test.json object, not merely its test count. The original 38 tests remain unchanged.

The added positive case alternates protocol lines with and without a single BOM before their timestamps. It recovers all ten synthetic streams, checks the original byte hash including those BOMs, preserves the multi-chunk Unicode stream and retains fullActionAcceptance=false.

The five added negative cases reject:

- Two BOMs before a timestamp.
- One BOM before an untimestamped protocol.
- One BOM after the timestamp and before the protocol marker.
- One BOM between a marker and its JSON.
- One BOM before malformed timestamp text.

The retained tests still cover SHA256 vectors, strict Unicode and base64, duplicate/unsafe JSON values, complete multi-stream framing, missing/duplicate/reordered chunks, wrong chunk and whole-stream digests, wrong lengths and stream order, missing final markers, data after final markers, changed acceptance flags, wrong verifier identity and wrong raw-log digest.

These were genuine JavaScript executions of synthetic fixtures. They are not Lean/Python execution or real original-log recovery. The test result explicitly remains syntheticFixtureOnly=true, actualProducerTranscriptRecovered=false, mathematicalReview=pending and fullActionAcceptance=false.

## Observed compatibility reason and evidence boundary

I read the saved root diagnosis. It records an independently reconstructed 477-part original log at data commit 3a1b0dfffcbbb3b5504d023546a2c93fad002e3c: 31,253,232 bytes, SHA256 1a2d461a5e742bca75b52effbf86a205b6ee565f163b91d697c31e0ee46e1a66, Git blob d6199a525cc904652f3d7eb3d58b9a917c5d50f0. It reports fifteen BOM occurrences at column zero before timestamps, fourteen on protocol chunk lines, with the old reader first refusing line638. Root and the separate archive reviewer report independent raw-byte reconstruction. I did not repeat the 477-part reconstruction in this narrow source-review task, so those raw-log observations are attributed to that diagnosis and those separate reviews.

The appropriate correction is to recognize the observed bounded line prefix while retaining the original bytes. Changing the raw log or weakening stream hashes would destroy the existing transport binding. This candidate does neither.

No original verification run, producer build, source graph, receipt or archive is re-executed by the helper. The old reader and its refusal remain preserved. This report does not convert the successful verifier API conclusion into final acceptance. Successful exact ten-stream recovery and final artifact/global/mathematical binding remain required after this source GO.

## Final bounded verdict

The exact new helper is suitable for recovering the original successful verifier output under the documented BOM-bearing timestamp format. It preserves the earlier strict validation and acceptance boundary. I created only this additive review; no refs, source files, workflows, blueprint nodes or acceptance records were changed.
