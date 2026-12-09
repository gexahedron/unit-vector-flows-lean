# Independent review of progress replay

Reviewer: `/root/ownership_and_target`, 9 December 2026. Scope: the current `replay_fresh_progress.py`, README, external progress manifest and recorded verification summary. This is a source and metadata review; I did not run a compiler, perform the full baseline rehash, or execute an actual replay.

## Decision

**PASS for the documented private-namespace replay interface at the bound source hashes.** Replay remains dependency acceleration and is not a fresh owned-root acceptance gate. The original mathematical action remains Open pending the full fresh check and independent acceptance.

Two concrete issues found during this review were fixed by the author before this decision:

1. Python assertions could be disabled by `-O` or `PYTHONOPTIMIZE`. The current script raises explicitly when `__debug__` is false, before argument handling, archive access or output writes. The author reports that the optimized invocation was rejected as intended.
2. Checking a destination and then replacing it left an overwrite race. The current script verifies a new temporary file and installs it with an exclusive atomic hard link. A concurrent existing destination is accepted only if it already has the same bytes; different bytes are refused. There is no artifact replacement operation.

## Checks

The verifier hashes the ordered parts and their full concatenation before inspecting the gzip stream. It admits only regular members, rejects unsafe paths and repeated member names, verifies the manifest's complete size/hash list, and requires exact member coverage. Extraction uses a new directory and exclusive file creation. The recorded verification summary reports 1,026 members, 106 completed module receipts and 636 fresh artifacts; I did not rerun that expensive verification.

Before installing fresh artifacts, replay checks the compiler digest, all three configuration files, pinned package revisions, every recorded baseline source, all six recorded baseline outputs per module, and the recorded present runtime members. Each fresh module requires its current source hash, a successful input-stable receipt and the retained strict-warning flag. Recorded imported artifacts must relocate into the explicit namespace or runtime and have the original hashes. A fresh imported `.olean` whose producer has not yet been admitted blocks its consumer; repeated passes admit an available dependency order, and lack of progress leaves blocked entries with a nonzero result. This does not silently convert a blocked dependency into a usable one.

I parsed the current script and checked all 106 external manifest module entries without hashing the payloads. Every entry has exactly the six expected output names, its receipt is present in the member manifest, and its output hashes agree with the corresponding archived-member entries. No discrepancy was found. The output qualification records preserve source/output hashes and the original receipt hash.

The README correctly requires a compatible separately recovered baseline, a private namespace and one worker. It distinguishes verification from replay, the eight diagnostic owned passes from complete contribution acceptance, and resource interruptions from Lean theorem failures. The final unchanged strict gate must exclude all owned implementation and Audit artifacts and compile them afresh.
