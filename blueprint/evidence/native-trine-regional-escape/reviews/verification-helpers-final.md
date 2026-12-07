# Independent acceptance-verifier follow-up

## Decision

**PASS.** Both acceptance-verifier coverage gaps identified in
`verification-helpers.md` are resolved at this exact verifier SHA-256:

```text
3f7ca85687d801e528504f1c20b6ef11f3fe45f36299aefac06537660d1819da
```

Source reviewed:
`/workspace/scratch/ecb52ac89d85/build/verify_escape_candidate.py`.

Reviewer: `/root/frontier_review`, 6 December 2026. This reviewer authored
none of the verifier or regression code. This report supersedes the two
open follow-ups in the earlier report for this exact verifier version only;
the earlier hosted-helper acceptance and its exact hashes remain unchanged.

## Resource-envelope correction

The independent verifier now derives the exact frozen ordinary cap for every
project module and requires the complete compiler command to equal the
recipe reconstructed with that cap. An arbitrary positive `-M` value no
longer passes.

The only alternate cap is an independently validated inherited-project
one-shot retry. Its predicate excludes all five owned roots and the already
10000-MiB inherited exceptions. It checks the exact failed memory diagnostic,
bounded embedded bytes, failed receipt/log hashes, matching separate history
files, nonnested direct failed invocation, unchanged command except `-M`,
unchanged compiler/configuration/source/import/environment fingerprints,
same producer run/attempt/workflow, ordered finite timestamps, zero competing
workers, at least 12048 MiB available, and stable recursive replay evidence.
The final owned-root loop independently continues to forbid `memoryRetry`.

The new gate is actually called for every project receipt by the main
acceptance function; its returned cap constructs the exact expected command.
It is not merely an unused helper or a regression-only check.

## Published helper and target binding

The verifier now requires both `bootstrap['builder_sha256']` and the logical
`build/lean_build.py` source snapshot to equal the SHA-256 of the published
builder at the supplied immutable helper commit. It likewise binds the
bootstrap target-inventory hash and `new-targets.txt` source snapshot to the
published `targets.txt`. The previous bootstrap-helper binding remains.

## Independent execution of the scoped regression

After reviewing its source and verifying its fixed archive digest guard, I
ran only:

```text
python /workspace/scratch/ecb52ac89d85/build/check_verifier_resources.py
```

The script imports the read-only independent verifier, reads the fixed
predecessor archive, and writes only this session's own regression report.
It does not import the hosted builder, execute Lean, restore caches, or
modify another session.

Observed results:

- 118 archived retry envelopes accepted.
- All 11 targeted corruptions rejected: wrong cap, second retry, competing
  worker, insufficient memory, changed environment, different run, changed
  failure digest, changed compiler recipe, changed inputs, corrupted
  separate history, and an owned-root retry.
- Normal-cap examples were exactly 4096, 6144, 10000 and 10000 MiB.

Regression script SHA-256:
`ef65a46c9e51cbdb4f53e27a47311e9cb4d30fbfa6cb2bec513a9798773b76eb`.

Result file `build/verifier-resource-regression.json` SHA-256 after this
independent rerun:
`67c7786f173a40fc56a539001fc4b66a822ba155da5ecadbbbd0f698596e8a61`.

Predecessor archive digest required and observed by that regression:
`8f6b675b15f68b333e93b75153de25c9b09a48fe246c8a48f63e943d8d5cf6db`.
This rerun checks the fixed predecessor bytes; it does not independently
re-authenticate that predecessor's provider metadata or accept this lane's
new proof sources.

## Remaining acceptance boundary

No current candidate archive has been accepted by this follow-up. The final
proof still requires the actual successful run/job/artifact provider data,
exact archive digest, strict five-root receipts, complete thirty owned output
parts, recursive current-source bindings, and exhaustive four-origin audit
to pass this frozen verifier. Broad blueprint status remains governed by the
same-coherent-family mathematical contract, independently of CI success.
