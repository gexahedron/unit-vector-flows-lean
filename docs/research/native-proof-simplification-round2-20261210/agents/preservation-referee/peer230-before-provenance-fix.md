# Pre-fix provenance failure: retained observations

This is a newly written event note, **not the original failed report or JSON**. The successful rerun had already overwritten those files when the preservation request arrived. Their exact SHA256 values and the actual failure observations remain available from the tool output. No recreated artifact is presented as an original.

## Observed failure

The pre-fix independent check returned 21 passing groups out of 22. Its sole failed group was “both complete immutable shared review lineages and all 29 PEER originals/aliases/decisions/references/reviews/frozen hashes archived exactly”.

In `blueprint/atomic/history/native-proof-simplification-round2-peer230-20261210-before.json`, these two fields did not equal the original activeContract blobs at PEER `12c328d9fde7d002071c04dbacc8672493899ad8`:

- `overlappingBeforeVersions[collar-coverage--disc-local-fullness].peerSourceReview`
- `overlappingBeforeVersions[continuation-analysis--parameter-regularity].peerSourceReview`

All 29 `peerOriginalSourceReviews`, including both affected originals, were already exact. The two original history files, original nodes/decisions/references/aliases/frozen hashes, active review union, graph, source/paper bytes and render checks passed. The defect was therefore in two mislabeled duplicate provenance fields; the originals were not lost.

## Exact hashes observed before overwrite

| Original failed output | SHA256 from the actual pre-fix tool output |
|---|---|
| `peer230-report.md` | `cc32578e760fbe8a80dc3427e83dc9f7b6f0ec8fdd16b94e35e58d254448e896` |
| `peer230-verification.json` | `c7b4a958f6ebb2ca9460b5b979c0006931ee803032d81e0a7e2a66e942ab3592` |
| Checker used | `9cb907720b991f5453bc275ed24a5123caba624c58a0af847bbc7ac0b013bd7d` |

## Correction and final check

Root replaced only those two fields with the immutable PEER activeContract values. Corrected history SHA256: `0b77a45f174cb8d0df93bd1fac9127da1a5a183ffd661966770015bd9ca97dc8`. The writer separately fixed its object-copy handling for reproducibility.

The same independent checker then passed all 22 groups. Final report SHA256: `1d253940f06a4100b7c78af7c65b9db1d783661a67abc2037609a813b41c7d32`; final verification SHA256: `c05d0a48672c694cc7cf220fe4a5d5d4f986cd7c3def2712c402a74777d917d9`. The adjacent final files remain unchanged. No compiler, builder, model or subagent was used for this correction check.
