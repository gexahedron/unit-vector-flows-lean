# Root review: scoped publication staging repair

Date: 2026-12-10. Result: **PASS for the exact source repair below**. The actual native output and all mathematical/compiler acceptance remain unchanged. Activation still requires the concrete bound request and independent repair/staging review.

## Exact controls

- Publisher: 37,805 bytes, Git blob `7a381ec9fa85eca99b92c36618d5b545688ae8e6`, SHA256 `5f53090d4d48847562a32019bc5ae5811e3bb8823dee3534c16a917f35b25602`.
- Workflow: 3,465 bytes, Git blob `fc36598493902ae963031414d79a5ad970f75994`, SHA256 `f52556728352086b928f1768c71cea9fbfec4bf51d6e92d4c04f2d56e26ba890`.

Root read the complete repair diff, its final scoped-inventory adjustment, and the complete revised workflow, starting from the previously approved publisher (SHA256 `87b11865d5aa916183938bbb43b1b111e8c87ed666f0c31fd354f0c03d983ae2`) and the complete revised workflow. The change is limited to retry ancestry, scoped ignored-file visibility/staging, additional evidence-byte checks and preserved delta diagnostics.

## Observed failure and independent diagnosis

Actual run `48636132866/1`, job `149472869980`, at head `1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6` completed its promoter, unchanged builder, all fourteen exact output-byte checks and scope checks. Its log then stopped at the pre-stage publication-delta assertion, before git add, commit or push. Root fetched and read the actual job log and independently checked that the owned branch still pointed to that unchanged activation head.

The actual failure artifact is ID `16452310154`, 4,229,636 bytes, provider SHA256 `78c3def1a2619e0182518cbbff5313ce07ad74866f454c94a5326312fad85fab`. Its pre-commit receipt is not evidence that a push succeeded.

Root read the tracked .gitignore. The native and independent contract reviewers separately reproduced the exact cause: .gitignore line21, `/docs/*`, hides all eleven newly created runtime evidence files from `git ls-files --others --exclude-standard`. Git applies the indexed ignore file in a sparse checkout even when its physical file is absent. The independent diagnostic is `publication-ignore-diagnostic-48636132866.json`, blob `ba1c90dcb409903c8d512bac3f3dd6d4ba32a68e`, SHA256 `64ac76318344075362cb07947435a5495f82058e51e98f5def253e902d4460ed`.

## Repair review

The new helper lists all untracked files, including ignored files, only beneath the exact fresh owned `publication-RUN-ATTEMPT/` directory. Their union with the existing ordinary changed-path set must equal exactly the fourteen accepted outputs and eleven enumerated evidence paths. Both missing and extra sets are printed and preserved as genuine runtime diagnostics.

The controller requires the exact eleven evidence filenames, copies the sealed runtime bytes, checks each destination against its length/SHA256/Git-blob metadata, and checks the exact path set again. It stages the fourteen outputs normally and uses force-add only for the explicit eleven byte-verified evidence paths. It verifies both staged and committed output/evidence bytes and retains exact staged/commit path-set checks. The common .gitignore remains unchanged; no blanket add or force push is introduced.

The receipt explicitly records ignored-file handling and the actual observed path classification. The additional diagnostic is retained in the workflow artifact without silently adding another committed evidence path.

## Actual-file staging verification

The real-byte diagnostic passed before the workspace went offline. Root fetched and read its complete durable JSON through GitHub: blob `ff16882fad9a46296d4947d1c2afef22cdc8349e`, SHA256 `6346c2390a869b32a49f260c62a73528358f2c601930fa941330f20957421050`. It uses the authenticated failed-run ZIP, fourteen actual output files and eleven actual evidence files with H1's real sparse index. All twenty-five staged bytes and all twenty-five resulting local Git-tree entries match those authenticated bytes; an unexpected owned file is rejected and an unrelated ignored file is not staged.

This diagnostic also caught a Git2.56 sparse-index distinction: the scoped `--ignored --exclude-standard` inventory can return no evidence paths despite index-aware ignore checks matching all eleven. The final implementation uses plain `ls-files --others -z -- EXACT_OWNED_PREFIX` and labels the result as owned untracked files including ignored files. Its exact union and byte checks remain unchanged. Root read the final source adjustment and confirmed that the workflow changed only its source SHA pin from the prior reviewed repair.

## Preserved history and acceptance

The next activation H2 must be a direct single-parent child of the actual failed activation H1 `1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6`. H1 must still have the accepted native baseline B `2f85c29a094b0df8f9be089a619ea48edd1866dc` as its exact parent. The complete B-to-H2 activation delta remains restricted to the explicitly pinned owned controls, request and review files. This retains the failed attempt in ordinary fast-forward history.

Replay remains at B with proof/native main `844de0b8beaa113bbe1dacbf871737da4f50b42b`. The independently reviewed publication-main lease remains `57721fb0fd8483fda57451baae12a994f5db7b20`. The pinned additive-main guard, original fourteen hashes, authentic native timestamp, single-field normalization, clean input checks, repeated remote leases and ordinary owned-branch push are unchanged.

No new Lean compilation, native mathematical acceptance or blueprint promotion is required. The later actual retry run, committed evidence and exact published outputs still require readback before a normal PR merge.
