# Independent source review: parallel warm validation activation variant

Reviewer: frontier. This reviews the exact separate inactive candidate and its operational activation delta from the previously reviewed checkpoint-restored retry. It does not execute, publish, or activate the helper and does not grant compiler or mathematical acceptance.

## Exact reviewed bytes

| Candidate file | Bytes | SHA-256 |
| --- | ---: | --- |
| `tools/lean/continuation_preglue_retry_preflight_69a1.py` | 24040 | `3cf10fa4f8d026ecf355238c77386acdb38fd4dfb8f788296c0f359dd4d026d9` |
| `.github/workflows/lean-ci.yml` | 5710 | `e7254a2b37593ce3c2e9825e9a011ff8881a3cd58b003c313e8eccb0a78b0208` |
| `ci/lean/continuation-preglue-checkpoint-retry-69a1.json` | 145 | `dcb2d85db5042870305371d74afb10c031cb4bf2e32767fdba63f04e4614b1b8` |
| `evidence-review/continuation_preglue_verify_retry_69a1.py` | 28066 | `92609d1333f8004b507b5be61d0f1373ca34633db8f95a03d809da84bf08aaa6` |

Configuration remains `ready=false`; its explicit activation reason is `in-progress-primary-after-90-minutes`. The earlier failed-primary retry's four reviewed files remain byte-for-byte unchanged (script 4f7d7328, workflow 31d4c5eb, config 57b1e2d0, verifier e9a8467e). The prior full source review remains at `checkpoint-retry-candidate-69a1/evidence-review/source-review-frontier.md`, SHA-256 `7705a7c0a72f1992fa20623fc0e27e80d8ee3566cab90553a15ff7471adefa5f`.

Both current Python files parse with `ast.parse`; current YAML parses with BaseLoader. I independently compared actual files, not only the supplied diff. All original top-level source/controller/donor constants are AST-identical except the exact helper branch name. The existing `require`, `sha`, `write`, `git`, `check_source`, `download`, `api`, `check_run`, and `check_plan` function bodies are unchanged. Changes are confined to the new activation predicates and guards, preflight provenance, guard attachment, command dispatch, workflow ordering/conditions, and cascading hashes.

## Actual provider-bound activation

The original primary remains the fixed standard run `48492787649`, attempt 1, job `148967553093`, proof head `9f6a9fbbf2a37484e4e6b55f24ac43366acc616f`. The new `active_primary` checks its exact repository, run/attempt/head/workflow/event, then requires the run, the exact job, and the unique incremental/fresh build step all to be `in_progress` with an explicitly present null conclusion. A completed, queued, missing, different, cancelled, successful or failed primary/build step cannot pass these predicates.

The actual helper run is separately read from the provider using the real GITHUB_RUN_ID and GITHUB_RUN_ATTEMPT already validated by unchanged `check_source`. It must be an in-progress push on the exact new branch `codex/continuation-preglue-checkpoint-parallel-69a1`, at the genuine helper HEAD, same workflow path, correct repository names and numeric IDs, and null conclusion. The helper's real `created_at` and the primary build step's real `started_at` must be canonical UTC provider timestamps. The script computes their difference directly and requires at least 5400 seconds. There is no manually supplied elapsed time, altered clock, falsified workflow SHA, or rewritten GITHUB identity.

The original checked-out source constraint remains one isolated helper commit directly on 9f with exactly the workflow/script/config paths changed. Every one of the 17 owned proof sources and the fixed common controllers/configuration/contribution/review documents remains hash-bound to the previously reviewed bytes. Activation changes an operational timing decision, not any mathematical premise or source proof.

## Bounded rechecks and stopping duplicate work

The first active-primary check occurs before donor acquisition. Immediately before the large artifact ZIP request, the script reads the primary run/job/build step again and requires the same original build-start timestamp. If the primary/build step has ended, the archive transfer does not begin. Small provider/log receipts already obtained are preserved by the always-run small artifact upload.

After successful unchanged common restoration, a separate `guard-before-build` step performs the third bounded state check. It requires the same original build timestamp, and runs before locked package restoration or project Lean work. There is no polling loop, wait loop, cancellation request, or mutation of the original run. The helper's token remains restricted to read-only API requests.

The post-restore guard writes a new `retry-guard/guard.json` even if the active-state check fails after entering its try/finally. That receipt records success or failure, its actual helper source, hashes of the newly obtained provider files, and the SHA-256 of the original preflight report. The original `retry-preflight/preflight.json` is not rewritten. Successful attachment requires exact original preflight inventory, exact new guard inventory, no symlinks, matching source, and the guard's binding to the immutable initial receipt before copying both under the genuine current run.

Both package restoration and project build require successful common restore and successful post-restore guard. Common cache-save, pack, and checkpoint upload now also require that the build step was not skipped. Thus a guard-triggered stop does not repack the restored donor as redundant validation output. The separate small preflight/guard artifact is always retained. These are explicit checkpoint boundaries; no claim is made that provider state cannot change later between ordinary workflow steps.

## Unchanged cache and acceptance boundary

The fixed failed donor remains run 48488734682/attempt 1/job 148956565714, compiled merge a1a9ec2, artifact 16375115929. Its outer ZIP and inner tar hashes, raw job log pin, source/ABI checks and complete common-restore authentication are unchanged from the independent prior review. Only the unchanged common `ci.py restore --sha256` restores project outputs. The new helper still makes its own genuine current-source plan and runs `ci.py build --fresh --jobs 1 --memory-mib 10000` on the explicit complete contribution.

The workflow still uses read-only contents/actions permissions, one exact push branch, no persisted checkout credentials, and no arbitrary module/base inputs. The script remains hash-pinned in the workflow. The original collector remains unchanged. Relative to the previously reviewed retry verifier, the new verifier changes only the exact workflow SHA to `e7254a2b...78b0208`; I mechanically confirmed restoring that one hash reproduces the exact prior verifier bytes. Relative to original verifier 1452, the only differences remain the separate helper's exact workflow SHA, the required push event, and the additional compiled-source-equals-head guard.

All final evidence requirements are preserved: the genuine provider and artifact binding; unchanged original source/plan/summary; 17 fresh owned roots with 102 facets; original actual import/source/output hashes; all 42 public declarations and eight complete contract bodies; exhaustive 16-origin recursive standard-three-axiom checks; and independent mathematical review. Successful completion of either workflow alone is not acceptance. The original primary continues without cancellation, and its result must still be checked for exact scope and full evidence.

## Result

No blocking source or interface issue was found in this exact inactive parallel variant. The operational delta matches root's explicit decision to prepare cache-restored validation after over 90 minutes of an active opaque primary, while preserving and rechecking that primary. The candidate remains inactive and unexecuted in this review. Root owns any separately checked ready=true config, exact commit/ref publication, provider/run pinning, and eventual full evidence acceptance. No proof source, node, assumption, peer lane, or original standard verifier was modified.
