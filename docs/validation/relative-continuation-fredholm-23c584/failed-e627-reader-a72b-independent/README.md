# Independent review of the failed e627 diagnostic reader

**Accepted for diagnostic retrieval design, with actual execution and completeness still pending.** The reviewed candidate is [a72b0bec](https://github.com/gexahedron/unit-vector-flows-lean/commit/a72b0bec90f1a2a78a30b95a4de317a7930093f1). It changes no mathematical source, build controller, proof gate, acceptance request or blueprint status.

## Exact source and provider binding

The complete workflow is 38,150 bytes, Git blob `f443d912e8891b41b62873011c10c04fe694df4f`, SHA256 `e71874329131b4f6a8b03f3184c7c133aa871e06e4650a4a710e1c3f1dadeb9f`. The entire six-hunk discovery change reverses to the previously successful 216 baseline. Removing the added 70-line observation function and 18-line call recovers the whole 605 discovery checkpoint.

The reviewer independently verified completed failed run 48684330548, attempt 1, job 149643021473, producer e627232d, its sole proof parent 898a8225 and dedicated workflow blob 60e0bfca. The exact current plan and source-identity bytes match their pinned SHA256 values and 43 roots, six audits and 50 guarded files. Both diagnostic and outer checkpoint artifact metadata match the actual run and source. Only metadata and immutable source were fetched; claims retains sole ownership of diagnostic transport.

## Receipt discovery and bounded observations

The reader accepts only a unique final repository checkpoint receipt with exactly archive, sha256, bytes and files. Its path is fixed, its SHA is lowercase 64-hex, and byte/file counts are strictly positive integers rather than booleans. The file-count ceiling is a diagnostic sanity limit. The observed inner receipt is explicitly distinguished from a replay of the archive bytes; known outer artifact metadata is verified separately.

The added index reads only the exact hash-verified incremental log. Matching scoped progress lines are retained whole or an overflow flag is set. Known termination patterns produce bounded context windows with explicit prefix truncation and overflow. Missing progress is reported without inferring a module result. A context row's modules field records the last observed progress context and does not establish crash causation.

All original resource and transport limits remain. The new observations fit within the existing report cap. The reader can report complete only when index retention is complete and the collector includes only the incremental log. It makes no fresh-log reconstruction claim. Full compiler bodies, the report and bounded transport still precede final assertions, preserving useful partial diagnostics if a completeness check fails.

## Acceptance boundary

No workflow was executed or triggered by this review. No actual compiler/audit output was reviewed here, and no checkpoint archive was replayed. The e627 producer is failed, so its pending acceptance request and target-promotion proposal remain disabled. A successful reader run will authenticate diagnostics and progress only; it cannot establish mathematical or fresh-kernel acceptance.

The companion JSON records full identities, checks, limits and review exclusions.
