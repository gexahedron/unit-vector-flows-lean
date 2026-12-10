# Historical broad warm run: terminal evidence

Run [48290162506](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48290162506), job 148255230859, completed with **failure** at the historical source pin `7dc93e6e5b46341d4f5d12fa0144fece6c29b8cf`. Its compiler step ran from 11:22:23 to 15:52:36 UTC on 2026-12-09 and ended at the configured 270-minute timeout. The full decoded log is preserved as `job.log`, SHA256 `f8ed8219dee0780f239d16baa06acbbd830307eced91d35f763d2f503fc4dc0d`; `review.json` records the exact source, timing and outcome bindings.

## Concrete compiler findings

The first owned compiler diagnostic appeared at 15:34:54 UTC in the historical `ReferenceFrame.lean`, line 70: the smoothness proof supplied a direct lambda where Lean expected the corresponding `uncurry` function. That source also produced the already-known value-zero, dependent tangent-space rewrite and dropped-binder errors at lines 88, 95, 120 and 165.

The only other Lean error file in the complete log was historical `RotationAlignment.lean`, line 80 at 15:36:28 UTC. Lean could not unfold the unexposed `sphereRawTangent` definition to match the supplied equality.

These are earlier source revisions. The exact current comparison pin is `a5b41c1e0e67c260476d4088a12767f41a4803ff`:

| Module | Historical failed source SHA256 | Current source SHA256 |
|---|---|---|
| ReferenceFrame | `61eaf8e0f9f475e0ba053f0d97e6745b5ee03a9c73e46f5385dc123f036eed84` | `929556419edab2e31c1858a00e2d529613703de6c55459881b96c424b4636104` |
| RotationAlignment | `afbded51e50f5f60dd5585fec77982679da8e853d65c768b7b8f8f1b2646526c` | `785866717eb959a7f54bdb4af521b33cf70f2738ff6d3afcbf425c488b25ee6c` |

The current ReferenceFrame source has already passed the separately verified hosted native-core run 48314280622. The current RotationAlignment source has a strict successful local receipt, source SHA and six output hashes recorded in the bounded diagnostic evidence; its actual receipt identity is preserved in `review.json`. This historical run supplies no new failure against those current bytes.

The final logged successful dependency build was `JainFirst.Pairwise.NativeSelectedStageActualPhase` at 15:52:35 UTC, with Lake progress label `[22430/22550]`. No successful owned-module build line appears in this log, and the full exhaustive audit did not finish. The progress labels are diagnostic output, not a reproducible dependency certificate.

## Cache preservation failed despite the step status

The cache-save step is marked **success** by GitHub's step API, but the action's actual log states that cache saving failed. Tar detected the artifacts directory changing while it was read, exited with code 1, and the cache action logged a failure warning. Consequently **this run establishes no newly saved reusable cache**.

Evidence packaging then failed because `.lean-ci/latest.json` did not exist. The upload step was skipped, and the post-completion artifact query returned an empty list. There is no bounded artifact archive to download or silently substitute for these missing outputs.

Final cleanup terminated orphan Python, Lake and Lean processes after the cache/pack attempts. Together with the changing-directory error, this supports a workflow shutdown/archiving race after the hard timeout. The log does not identify the individual writer. Any repair should make the owned build workers quiescent before archiving and preserve explicitly partial evidence when the common build record is absent; it should retain all common proof and acceptance gates.

## Scope

This record preserves an actual unsuccessful historical run and its diagnostic progress. It does not accept the full 33-owner/257-head phase action or the 34-owner/264-head integrated action, and it does not weaken the independent 12-owner/49-head native-core acceptance or the six strict local geometry passes. The reviewer performed no compilation, source/gate edit, job cancellation or large artifact download.
