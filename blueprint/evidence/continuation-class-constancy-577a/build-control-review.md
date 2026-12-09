# Hosted build control review

The root reviewer inspected the exact scoped workflow and exporter, separately
from their author. The workflow triggers on this contribution branch only, with
read-only repository/Actions permissions and no cancellation of another run.
It retains the existing shared ABI cache, official pinned Lean/mathlib setup,
and the unchanged common incremental and fresh checker. The contribution
manifest selects precisely nine implementation/consumer roots plus Audit.
Each fresh root uses warnings as errors, one compiler thread and the standard
compiler/import/output receipts; no proof or audit gate is weakened.

The exporter checks the complete scope before compilation and checks frozen
source, plan/base/run identity, compiler identity, stable inputs, all ten fresh
receipts and all sixty companion outputs for a passing packet. It packages
owned evidence before saving the large resumable cache/checkpoint. Failure
packets retain their failed status and cannot serve as acceptance.

A runtime CHECKED_BASE_SHA argument-count defect found by root review was fixed
before publication. The author then exercised complete synthetic packaging and
rejections for wrong branch, missing base, wrong source, missing output companion,
wrong compiler and unstable inputs. These are infrastructure fixture tests, not
Lean or mathematical proof evidence. Root independently checked the actual
contribution plan against the exact-scope guard and confirmed all six reused
mathematical files remain byte-identical to their recorded baseline.

An independently authored receiver must still check the real hosted packet and
official run metadata, reconstruct the exhaustive audit inventory, and bind the
actual elaborated public types to the original action before acceptance.

`tools/lean/continuation_class_constancy_577a_evidence.py`: `5452dde03be7fa041d424b439937a78c299177e4323b552002db00c10babd857`

`.github/workflows/continuation-class-constancy-577a.yml`: `15d17d11b3b07b267b6db2e04ae6d02dfbd3e3745d9ea48f5c4755923fe7f0f0`

`JainFirst/Unconditional/ContinuationClassLocalConstancy/Audit.lean`: `9e80eed21c8e9142db00b5a5e9aec4fa66dbc9918c2f1cac5e58b03052530e14`

## Pinned portable baseline: independent root review

The warm-run controls were reviewed separately from their author on 9 December
2026. A zero-duration Actions cache restore suggested the original run had no
compatible shared entry; that observation is not itself proof of a cache miss.
The new fallback is gated on the actual empty `cache-matched-key` output. The
fixed `-portable-v1` concurrency suffix permits one separate warm run without
cancelling the original run or any parallel contributor.

The pinned baseline is successful standard main run `48169698680`, attempt 1,
source `8dff0128950400292d98f16e584be93e058ac31e`. Root independently retrieved
the complete official run-attempt and artifact metadata, preserved beside this
review as `portable-baseline-run.json` and `portable-baseline-artifact.json`.
Artifact `16223281123` is the unique `lean-checkpoint-1`, with provider ZIP digest
`c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f` and
3,599,096,777 bytes. Root also inspected the complete official producer job log
(saved in the task build directory): its pack record at
`2026-12-08T22:02:07.2617967Z` binds the inner archive to
`3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051`,
3,599,096,419 bytes and 101,476 files.

The helper checks the fixed official producer, artifact, exact inner checksum
and size, compiler/configuration identity, original checkpoint marker and
producer fields. It calls unchanged `ci.py restore` with the fixed checksum;
that common routine validates the full inventory, paths, hashes and ABI before
installing cache/progress files. There is no production pin override. The
helper retains eight small provenance files and removes the large downloaded
payload. A failed download or restore emits a bounded diagnostic before
failing. Read-only GitHub permissions suffice.

The exporter binds this successful restore to the exact consuming source and
includes the helper source and provenance in the complete owned packet. It
does not include borrowed binaries or treat restoration as proof acceptance.
The independent checker compares separately fetched official authority, fixed
identities/digests, safe original marker inventory, actual command/log hashes
and cache-miss gating, then applies all pre-existing ten-root, sixty-companion,
closed-public-type and exhaustive recursive-axiom gates. It explicitly states
that the omitted cache payload was authenticated by the reviewed hosted helper
and common restore, not locally rehashed by the small-packet reviewer.

Root inspected all changed control paths, independently confirmed the exact
configuration hashes against this checkout and reran all nine transport tests.
They passed, including execution of the unchanged real restore on two tiny
synthetic files. The original exporter fixture and six rejection cases also
passed in author verification. These tests are infrastructure checks only.
No local Lean process or large checkpoint download was used. The mathematical
modules, audit, contribution roots and common CI driver remain unchanged.

The source closure comparison gives a conservative reuse bound: all 3,271
existing project modules in the Main/Topology closure have identical source
blobs at the baseline, and its two successful roots require 2,530 of our 3,273
project modules. The cumulative checkpoint may cover more; no stronger coverage
claim is made without its actual authenticated inventory.

Reviewed warm-run control fingerprints:

- `.github/workflows/continuation-class-constancy-577a.yml`: `66e21d342697e0526ccb78cfad5b3fc2b3194a84335e763e13d6c154db4f3475`
- `tools/lean/continuation_class_constancy_577a_bootstrap.py`: `61ada857860fa5d8c14c7b26aa274b4a0bd31b059b35792636da8c1f677ea579`
- `tools/lean/continuation_class_constancy_577a_evidence.py`: `434f282e6c0204097e2fa9bed0e126c5a80d00bf2f8953fdee4119e640aa52a3`
- `tools/lean/continuation_class_constancy_577a_bootstrap_test.py`: `478e0ee7eda112f795684174f8a320905b6cf4d03d540e4a6065fb767790b694`

## Retry after actual compiler feedback

Run `48210042921` authenticated and restored the pinned baseline successfully,
then failed at the new Topology module before any fresh-root audit was run.
The exact diagnostic was the unresolved existing `BraneData` namespace plus
Lean 4.36 reducibility/local-instance warnings. The separate mathematical review
records the narrow repair; this failed run supplies no theorem acceptance.

The retry tries the exact cache saved by source
`9e874c92bfd40f0614241dcffc3ab97f6e5df4b6` before the general compatible ABI
prefix. This prevents the later cancellation checkpoint of the superseded cold
run from taking precedence over the already restored full warm baseline. The
ordinary current-source cache key, ABI prefix fallback, pinned portable fallback
on a real miss, unchanged common build, ten fresh roots and independent review
remain intact. A failed proof producer supplies dependency progress only.

Retry workflow SHA-256: `714b0846fca5e54a6837b4e659ea9d55bec778ebfff99b5c5c65eafeead31fae`.
