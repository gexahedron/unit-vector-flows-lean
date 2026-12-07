# Independent preflight: second hosted continuity verification epoch

Reviewer: `/root/frontier_review`, independently of the helper/verifier author. Review is read-only. No hosted helper, pinning script, verifier acceptance path, compiler or workflow was executed.

**Finding:** the inspected four-root candidate preserves the reviewed strict verification recipe and has no identified concrete helper defect. **This is not final activation or artifact acceptance.** Its predecessor checkpoint remains deliberately `UNPINNED`. In addition, the root has now commissioned a separate smaller-parameter-neighborhood consumer, `NativeTrineRegionalContinuityLocal.lean`; its addition requires a new proof/audit inventory, source pin, helper payload and verifier review before activation. The four-root counts below describe only the currently inspected candidate.

## Exact inspected candidate

- Helper tree: `/workspace/scratch/ecb52ac89d85/build/hosted-continuity/.github`, eleven files.
- Source pin: `9cd864efaf1c594070b54f262621ed232e328d28`.
- Independent verifier: `build/verify_continuity_candidate.py`, SHA256 `c89793714ce0ac412af72bb76043119b97af422174d545b2f3175c0037f6bd92`.
- Pinning helper: `build/pin_continuity_proof.py`, SHA256 `a2ae0cf7c4656126d83e9745e4480cace45b56fa477b6564d13dcda55ffce832`.
- All eleven helper digests matched `build/continuity-helper-preparation.json`.
- All four source digests matched the actual published git blobs at the source pin and the unchanged working source bytes: Tube `0769838bf3550b46e83a6bbc410ed6ff938b066f4ca3d938993cc317ef3063b0`; Continuity `a6c0d9758d5aa53150efead75161c298b11b456b868cdabba6853d662e365880`; Family `af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4`; Audit `4c34770baa4fdcca04d350672859e7d95df87d9a4750ead872f7afeff49e365a`.

## Differences from the frozen first recipe

`lean_build.py` and `source_policy.py` are byte-identical to the already reviewed compact-escape epoch. The builder remains SHA256 `62a1c38b970769a2c2702693f737ea8abb0f976ce7aa3428f8839708fc95f106`. The inherited source/receipt/output checks, recursive changed-source replay, ordinary resource caps, and bounded inherited-only one-shot memory retry are unchanged. Owned roots remain freshly strict, never retried, with all six output suffixes required.

Other execution changes are the source inventory, script directory, owned workspace marker, and candidate/schema/job/concurrency/artifact/cache labels for the new native-continuity epoch. The workflow path remains the existing `.github/workflows/trine-compact-escape-validation.yml`; it replaces that epoch on the same verification PR rather than adding a second workflow. Own branch, own repository, original validation base and disposable GitHub-hosted Linux guards remain. Preparation still refuses existing mirrored workspace/toolchain paths before mutation. Old logical producer paths are used only inside that disposable hosted workspace.

The one substantive execution strengthening is exact predecessor-marker equality. `run_validation.py` now requires `ci-cache-pin.json` to exist and equal the published `SPEC['checkpoint_marker']` exactly. The second independent verifier separately checks the archived marker against that same published spec. The earlier broad base/owned-epoch recognition is removed.

## Checkpoint and activation gate

The candidate spec is currently `checkpoint_key = "UNPINNED"` and `checkpoint_marker = {"state": "UNPINNED"}`. No `continuity-hosted-publication.json` exists. The workflow rejects an unpinned key before preparing the runner.

The intended predecessor is the same PR's exact cache key

`trine-compact-escape-v1-linux-x64-ecb52-run-47662202030-attempt-1`.

The pin helper requires separately supplied authenticated provider metadata showing first run `47662202030`, attempt 1, helper head `5be5b74eab21626d21782a3aa2dc1f89041486cb`, successful completed run/job, and the exact successful owned-cache save step. It also requires the supplied job log to record that exact cache key. It then pins the first epoch's exact marker: proof `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6`, baseline `1cabafaff1e8a0c9833e419511dd08a774218a27`, original compiler digest, original run/attempt strings, schema and scope.

The workflow restores only its pinned key, fails on a miss, and checks the matched key equals the expected one. There is no inaccessible sibling-PR fallback. New progress is saved under a distinct native-continuity cache key, preserving the first epoch. These source-level checks do not replace independent authentication of the actual first run and cache-save observation.

## Verifier and audit inventory

The inspected candidate checks four freshly strict owned roots and all twenty-four owned output parts. Its actual-origin audit covers three implementation origins and seventeen required public declarations: thirteen theorems and four definitions. I compared the verifier's owner/head/kind inventory with the frozen Lean audit, including the two final supplied-native-recovery and original-quotient corollaries.

The verifier's exact resource-budget checks, complete inherited one-shot retry-envelope validation, failed receipt/log history comparisons, source/configuration/environment stability, producer identity, zero competing-worker requirement, minimum available memory, builder/target inventory bindings, and provider/archive authentication are unchanged from the fixed first verifier. The new diff changes only the audited inventory/paths/schema/markers/counts and adds exact restored-marker equality.

The original first verifier remains unchanged at SHA256 `3f7ca85687d801e528504f1c20b6ef11f3fe45f36299aefac06537660d1819da`. No first helper or first proof source was changed by this preparation or review.

## Required follow-up

1. Review the additional Local consumer and its exhaustive audit changes independently.
2. Repin the final published source and exact expanded roots/origins/public-head inventory; check every six-part output count and verifier inventory together.
3. Independently authenticate the first successful cache save, inspect the concrete pinned spec and upload payload, and review any additional helper changes before activation.
4. Accept the second result only after its own successful provider-bound archive and separate independent final review. No blueprint action is promoted by this preflight.

All Python files inspected here parsed successfully through `ast.parse`; this was a static syntax check only.
