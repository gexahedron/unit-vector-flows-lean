# Second final42 validation: complete negative diagnostics

This packet concerns proof `6721f0eb9af8ccec08d06a3fc4d14b1db4769fe5` and workflow `833978c80b42e3949a52cd6f6efad283f261cac6`. The 42-root incremental build failed; the fresh proof phase did not run. It provides no acceptance for the action or any later repaired source.

## Immutable producer and readback

The producer is run **48592382955**, attempt **1**, job **149315562966**. Its diagnostic ZIP **16427444499** is **16,263 bytes**, SHA256 `a6f30124f67d79b90f54b6e37ca5f1644f876bddef23a3c99049c416d90230ea`. The read-only helper verified actual ZIP bytes, provider metadata, exact source/job membership, the full 42-root plan, and all 49 source/config bindings.

The unchanged working reader, repinned at `216a4c43875eb8d925df9004eb6400b498a2b84c`, succeeded in run **48597269523**, attempt **1**, job **149333287545**. It reconstructed all **25,985,866** original incremental bytes with SHA256 `6dcdd52e26c2db0e7fbc1d1c563536f92922a37abb8581d8b09c942ca1baa527`, exactly matching the producer receipt. It normalized five GitHub BOM prefixes and no CRLF lines. The untouched raw job stream was **26,175,530 bytes**, SHA256 `f726548983df7a855ed15d6e2108df04040f67a229f6b814d6814d1d678ae0c9`.

The complete small files were reassembled from bounded lossless base64 chunks, checked for contiguous offsets and exact total sizes, and independently SHA256-hashed in the JavaScript orchestration runtime while the workspace was offline.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| diagnostics.json | 49351 | `840f29ffc6d12d5d128352b2a4f7d3bf768351923dd0ea42bf157e0b49721c93` |
| summary.json | 11368 | `eb81a5bf39a9a9abe8517c38877740efd39220007e4cb9e1b9267c0f0f8c22bc` |
| compiler-bodies.json | 9412 | `ca6af026c9ddf4b5895a3c3e9fad9100c0651b970cc879ff47ff36fd187d198a` |
| reader-report.json | 94778 | `4252887eb0948f25e19f35b5df3aac54179dc07d24cc34c1589c02038de93496` |

## Complete compiler result

The complete compiler-body inventory has **14 messages**: ten source errors, three warnings, and the final build-failed message.

- Two `MovingEndGeometry` cap-inequality proofs fail at lines 63 and 64.
- `CompactNormalizedEnds` fails to match its uninstantiated norm-limit rewrite against the concrete jet product topology at line 144.
- Seven `CompactOperatorCoefficients` messages concern the unreadable derivative typeclass obligation at line 132, the accidentally inferred natural-number derivative domain at line 142, its resulting type mismatch, and the missing canonical operator-space normed-group instance at line 153.
- Two further Operator warnings report a declaration using an elaboration recovery placeholder and a tactic made redundant in the failed declaration context.
- `RawEnds.exists_actualSignedEndFrame_with_covariantDefect` reports an unused `ProperSpace E` section instance at line 173.

The complete messages are in `compiler-bodies.json`. The other JSON files retain the bounded original diagnostic packet, failed summary and complete readback report. Later source repairs must obtain their own successful compiler and fresh audit receipts; this packet does not infer that the displayed failures are fixed.

## Checkpoint provenance and limits

The complete job stream corroborates exactly one final repository checkpoint receipt: **3,905,713,183 bytes**, **107,319 files**, SHA256 `c0a8ba0ba3ee48dbfff1d471cf7515fa9ea26d5a6cc983bc751b6f1948413610`. Outer artifact **16429885896** has provider size **3,905,713,541 bytes** and SHA256 `2e01a6c0b80a774dffced1b6eca4cc3ca8330a3532606ab570ac7d2642a20168`. These are failed-build dependency-progress receipts, not proof acceptance. This readback does not replay the large checkpoint or rehash every cache member.

The complete 25 MB compiler log and receipts are retained in helper artifact **16429297402**, **501,157 bytes**, provider SHA256 `5a57404d6b17b6d94fc04ebcfb5e345e9ce6687bef7d3fd11521452bdbd94e71`. That ZIP itself was not downloaded in this review; the four small files' actual contents were verified through the bounded lossless log transport. The full compiler log is not copied into the repository.
