# Independent review: temporary frozen-junction cache launcher

## Exact source and decision

Reviewed candidate: `.github/workflows/continuation-class-junction-b88d.yml`, Git blob `fefdbb53ce2b93d3ba1263bb367a7302fbe01cdd`.
Protected comparison workflow: `.github/workflows/lean-ci.yml`, Git blob `e0b977163e7c0807ed16a601cce58e8fb57b4c06`.

This source review approves the narrowly scoped temporary launcher as a cache-reuse/build transport. It is not proof acceptance or a claim that the launcher has executed. The protected workflow and common build/controller/gate files are not changed by this candidate. The temporary file must be removed before the eventual PR276 merge, as specified by its author and root.

## Scope

The launcher is push-only on `codex/continuation-level-class-b88d`, with an exact repository/event/ref job guard. Its only contribution value is the literal `ci/lean/contributions/continuation-class-junction-b88d.json`; module inputs are the empty literal. The reviewed manifest is `e057aa581cc71e7452146b925d94c9a0b31a1b8e`, with 15 implementation roots and one audit root.

Permissions remain read-only for contents and actions. Checkout retains `persist-credentials: false`. There is no new message, publication, merge, or source-mutation step in the workflow.

## Mechanical preservation checks

I compared the complete two source blobs and independently checked:

- Existing 440d pinned fallback block: byte-identical.
- Common contribution planner block: byte-identical.
- Every step from locked package restoration through incremental build, scoped fresh checks, native cache save, common checkpoint packing and artifact upload: byte-identical.
- Concurrency group and `cancel-in-progress: false`: byte-identical.
- Read-only permissions: byte-identical.

The existing planner sets `fresh=true` when given this nonempty literal contribution. The unchanged build passes `--fresh` to the common controller. No compiler warning gate, actual-origin audit, source/import stability check, or cache-admission check is disabled.

## Fallback and provenance

The new fallback is restricted to that exact push branch, literal manifest, a nonempty planned root set, and an empty native `cache-matched-key`.

I independently read GitHub's official `actions/cache` restore action contract, blob `3c5e5aeae0bba2d2e1b58b05768cf7e023dc835f`. It distinguishes an exact `cache-hit` from `cache-matched-key`, which also reports prefix restores. The condition therefore does not redownload the full artifact merely because a compatible prefix cache was restored.

The source pins the accepted producer run `48577258015`, attempt 1, exact source `710923956d1daf71755b34d132931872e7fbaf4d`, original branch, workflow path, workflow_dispatch event, and completed-success state. The artifact is `16420379706` (`lean-checkpoint-1`), repository identity `1477884363`.

Pinned outer ZIP: 3,871,617,192 bytes, SHA256 `40d922a43cdedc5685b3636d7ec606633d1d11d27a95e62e1812620e7d0da6fd`.
Pinned inner checkpoint: 3,871,616,834 bytes, SHA256 `c22d11a6aa2c08079cbff7f8776bf89b2adc55a7f9ef5403e0a17bf5f54b91b4`.

These values agree with the accepted producer receipt `d06982c499d894678a4326df3b36864e5ed0b17b`; the run identity also agrees with my independently retrieved accepted-run metadata. The build agent's fresh artifact/provenance assessment is `96954d7a831201a7e271a82900c752b04972c188`.

Before downloading, the workflow checks producer and artifact metadata, including unexpired status, exact IDs, source, branch, repository IDs, size and digest. After download it checks the actual ZIP bytes, exact two-member inventory and member kinds, the authenticated inner checksum, and inner declared/extracted size. The unchanged common restorer then receives the pinned inner SHA256. The outer ZIP is removed before cache staging.

## Limits

No checkpoint archive bytes were downloaded or independently rehashed by this review. Their accepted provenance and the source's runtime byte checks are reviewed separately from execution. The standard runner/cache path may reuse fewer than all new dependencies; this affects speed, not the fresh acceptance requirement. No numerical disk-headroom or future runtime-success claim is made.

Final acceptance still requires the exact executed source/manifest/controller binding, successful scoped fresh compilation of all 16 roots, complete actual-origin audit, and independent compiled-contract review.
