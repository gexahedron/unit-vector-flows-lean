# Independent review of the owned evidence staging repair

**Decision: PASS for the exact repair below.** This addendum updates only publisher staging and follow-up activation. The mathematical acceptance, native baseline, fourteen accepted outputs, additive-main review, and ordinary branch-publication safeguards remain unchanged.

Reviewer: independent contract-review agent `/root/resume_contract`.
Date: 10 December 2026.

## Observed failure and independently confirmed cause

GitHub run `48636132866`, job `149472869980`, ran at activation `1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6`. I read the provider job metadata and actual job log through the GitHub connector. The failure is the pre-staging check at publisher line 563: `changed_paths(root) == allowed_changes`. It occurs after exact replay-output checks and before Git staging, commit, or push.

The tracked root ignore file is Git blob `6a08fd2432f2072bcb8d07c57cf59d93275ef9a7`, SHA256 `7f130da9c489288301f4c22ebe264fb765f645eff896863ae492bb26ba0a8b0e`. Its line 21 rule, `/docs/*`, excludes all eleven newly written run-evidence files. The old changed-path helper used `git ls-files --others --exclude-standard`, so those eleven files were omitted from the observed delta.

I independently checked all eleven exact intended evidence paths with ordinary index-aware `git check-ignore -v --stdin`; every one reports `.gitignore:21:/docs/*`. This also applies when the physical ignore file is absent from the sparse checkout: its tracked index entry has the skip-worktree flag, and Git reads the indexed ignore rules. A preliminary `--no-index` probe suppressed this fallback; the ordinary index-aware check resolved the apparent discrepancy.

The separately executed isolated-H diagnostic agrees for both materialized and absent sparse ignore files. Its report is `ignore-diagnostic.json`, SHA256 `64ac76318344075362cb07947435a5495f82058e51e98f5def253e902d4460ed`. This is a publication bookkeeping failure, not a Lean or mathematical failure.

A pre-publication real-byte staging diagnostic also exposed a Git 2.56 sparse/pathspec distinction: the bounded `ls-files --others --ignored --exclude-standard -- <prefix>` query returns no evidence files. I independently reproduced the three exact relevant query forms against an isolated H index/worktree: the ordinary global inventory returns zero evidence files, the bounded ignored-filter inventory returns zero, and the bounded plain untracked inventory returns all eleven. The final source uses the last form. The interim ignored-filter proposal was not activated.

## Exact repaired controls

| Repository path | Bytes | SHA256 | Git blob |
|---|---:|---|---|
| `tools/lean/homotopy_end_preglue_publish_158e49.py` | 37805 | `5f53090d4d48847562a32019bc5ae5811e3bb8823dee3534c16a917f35b25602` | `7a381ec9fa85eca99b92c36618d5b545688ae8e6` |
| `.github/workflows/homotopy-end-preglue-publish-158e49.yml` | 3465 | `f52556728352086b928f1768c71cea9fbfec4bf51d6e92d4c04f2d56e26ba890` | `fc36598493902ae963031414d79a5ad970f75994` |

I fetched the exact failed and final publisher/workflow Git blobs and reviewed their complete source delta. I independently checked the final byte lengths and SHA256 values. The real-byte staging diagnostic described below loaded this exact final publisher source.

## Narrow staging repair

The final `publication_delta` retains the existing global tracked/unignored-file inventory and additionally enumerates **all untracked files, including ignored files, only inside the exact new owned run-specific evidence directory**, using `git ls-files --others -z -- <exact prefix>`. It rejects an invalid directory prefix and checks that returned paths cannot escape it. Its diagnostics accurately distinguish the scoped untracked inventory from the paths missing in the ordinary global inventory.

The controller requires the explicit eleven evidence filenames and exact union of those paths with the fourteen reviewed outputs. Missing and extra path sets are recorded outside the repository and checked before staging. The receipt includes this diagnostic, and the final complete path union is checked again after sealing receipt bytes.

The fourteen outputs are added normally. Only the exact eleven individually byte-verified evidence paths are added with `git add --force -- <explicit paths>`. There is no blanket force-add, directory-wide staging, ignore-policy edit, or force push. The complete staged path set must still equal the exact twenty-five-path allowance.

The repair strengthens the original publication checks by comparing each staged evidence file with its sealed runtime bytes and repeating the evidence-byte comparison on the final local commit. The existing staged and committed fourteen-output byte checks remain intact.

The workflow changes only its publisher hash pin and adds the outside-repository delta diagnostic to the always-preserved job artifact.

## Completed real-byte staging diagnostic

I read the completed actual-evidence staging report, Git blob `ff16882fad9a46296d4947d1c2afef22cdc8349e`, 12,534 bytes, SHA256 `6346c2390a869b32a49f260c62a73528358f2c601930fa941330f20957421050`. It records use of the fourteen authentic accepted output files and eleven authentic failed-run evidence files with the actual H1 Git tree and sparse ignore/index rules. The final controller's bounded inventory gives exactly twenty-five files, with no missing or extra paths. All twenty-five staged file bytes and their unreferenced tree metadata passed; an unexpected file inside the owned prefix was rejected, and an ignored sentinel outside the prefix was not staged.

That concrete staging execution was performed by the evidence agent. My independent checks covered the provider failure, exact Git query discrepancy, full repaired source delta, immutable final file hashes, and the completed diagnostic report. No further build or test is required before the ordinary reviewed activation.

## Ordinary follow-up ancestry and unchanged proof boundary

The next activation must be a direct single-parent child of the actual failed activation `1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6`. The failed activation must still have native baseline `2f85c29a094b0df8f9be089a619ea48edd1866dc` as its sole parent. The complete cumulative B-to-activation allowlist remains enforced. This preserves the failed source, request, and activation in normal Git history without resetting the branch.

The proof/native main stays `844de0b8beaa113bbe1dacbf871737da4f50b42b`; the separately verified publication-main lease stays `57721fb0fd8483fda57451baae12a994f5db7b20`. Actual replay still takes place at detached B. The accepted native timestamp, all fourteen output hashes, one-field timestamp normalization, exact main-advance guard, repeated remote leases, and ordinary non-force owned-branch push are unchanged.

This reviewer performed read-only provider and Git diagnosis plus targeted source review. No hosted identity was simulated, no publisher main function was executed, and no real checkout/index, commit, or ref was changed. The follow-up hosted execution and its eventual committed/published bytes still require review.
