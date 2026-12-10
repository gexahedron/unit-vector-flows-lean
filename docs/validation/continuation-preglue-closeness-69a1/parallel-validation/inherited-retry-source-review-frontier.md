# Independent source review: inactive checkpoint-restored retry

Reviewer: frontier, independently of the candidate author paper_review. Scope: candidate sources only, static parsing/pin comparisons, and read-only comparison with original provider metadata/logs. No candidate helper was imported, executed, published, activated, or used to compile Lean in this review.

## Reviewed exact files

| Candidate file | Bytes | SHA-256 |
| --- | ---: | --- |
| `tools/lean/continuation_preglue_retry_preflight_69a1.py` | 18955 | `4f7d732801f79a5fc2386f1a85419f28876ddcc6c83d40c0f1d3fd61fa73263d` |
| `.github/workflows/lean-ci.yml` | 5202 | `31d4c5eb07d2f7d2df9b9c83bf97c86f47d544c1da6288ea4fb87c22402f92ba` |
| `ci/lean/continuation-preglue-checkpoint-retry-69a1.json` | 111 | `57b1e2d00161469e9f91f321145278e9b760fe863b6758e6bc6be44ae1c088b7` |
| `evidence-review/continuation_preglue_verify_retry_69a1.py` | 28066 | `e9a8467e6b37db9e44b89573ab1ac9c7909a8851a8cb5fa802c9e7030219c3ad` |

The config is inactive (`ready=false`, `activation_reason=null`). Both Python files parse with `ast.parse`; YAML parses with BaseLoader. All 25 original proof/controller/configuration/contribution/review source pins independently match immutable proof head `9f6a9fbbf2a37484e4e6b55f24ac43366acc616f`. No helper code was imported for those checks.

## Source, scope, and producer identity

The helper is restricted to one pushed commit directly parented by 9f, with exactly three changed paths: the workflow, added preflight script, and added config. All 17 owned source bytes and the unchanged common `ci.py`/`lean_gate.py`, configuration, contribution, and author-separated source reviews are checked against fixed hashes. The preflight script itself is hash-pinned in the exact workflow. It checks the real repository, helper branch, push event, HEAD, GITHUB_SHA, GITHUB_WORKFLOW_SHA, run ID, and attempt; it never assigns substitute GITHUB identity values.

The workflow has one read-only job (`contents:read`, `actions:read`) and only the exact helper-branch push trigger. Checkout credentials are not persisted. Its first task after Python setup checks the preflight hash and the inactive/actual-primary-failure gate, before toolchain installation, restoration, package downloads, or compilation. A future activation must still be a single reviewed helper commit directly on 9f, not an unreviewed second descendant that would fail this source guard.

The common plan is invoked with the one exact contribution and no base diff or arbitrary module input. `check-plan` requires the action, all 17 exact roots, Audit alone as the audit root, no whole-project expansion, and all source hashes. The build command is the unchanged common controller with explicit `--fresh --jobs 1 --memory-mib 10000`. Installation, infrastructure tests, locked package restoration, official mathlib cache, common pack, and checkpoint upload remain the standard commands. No shared mutable Lake tree, ad hoc project output copy, replacement fresh checker, or altered kernel/axiom gate is introduced.

## Donor integrity and restoration boundary

The fixed donor is run `48488734682`, attempt 1, job `148956565714`, head `6ebf65e5d6761524f9e7d0ca18dfdc70911cae73`, compiled merge `a1a9ec2aa5315e53bcf4d04d9edf26096369bdf2`. Independent read-only provider metadata confirms the completed failed run/job and artifact `16375115929`, `lean-checkpoint-1`, repository IDs 1477884363, the original head, unexpired status, outer ZIP size 3363072227 and digest `4a58251e76ff97611da3a6e67800a1908feb9021a37358c3494d707307b86aaa`.

I independently re-encoded the already fetched original job log: 177833 UTF-8 bytes, SHA-256 `b8a08a23fa853f644e1cfcc854732b33a840f081cb621cad7f273581f7917961`. Its actual common plan has exactly 17 roots, one Audit, the original action, and no whole-project expansion. Its common-pack record gives inner tar size 3363071869, SHA-256 `12237faba88398b11aaea4962813dbe617cd192ebae924e88568e387988e2f32`, and 94695 inventoried files. These exact metadata/log pins match the candidate. This source review did not redownload the 3.36 GB artifact or claim to have independently verified all its binary members.

At execution, the preflight must establish the exact completed primary failure and exact failed donor run/attempt/job/artifact/log before restoration. The primary run/job pin `48492787649`/`148967553093` and 9f head independently match the saved original provider snapshot `capacity-snapshot-20261210T074529Z.json`. A running, successful, cancelled, wrong-attempt, or wrong-source primary cannot satisfy the activation guard.

The candidate downloads the artifact by fixed artifact ID, bounds and verifies actual ZIP bytes against the provider-and-review pin, rejects unexpected ZIP members, nonregular/encrypted entries and invalid sizes, then streams only the tar transport file while checking its externally pinned size/hash. It also requires the original checksum file to equal that fixed tar digest. A bounded read of the first JSON marker checks donor compiled source, true producer identity, compiler/configuration ABI, and inventory count. It does not restore any checkpoint payload itself. Only the unchanged `ci.py restore --sha256` authenticates the full archive inventory and members, checks current ABI and safe destinations, and restores cache/progress.

API requests are fixed-repository read-only GETs through `gh api`; only that step receives the read-only token. The script does not construct Authorization headers, put a token into a URL, or manually forward headers to redirect storage hosts. It uses the same GitHub CLI redirect boundary as the separately reviewed original collector. Bounded streaming kills a still-running subprocess on failure. No shell interpolation of provider data or execution of archive contents occurs.

## Receipt preservation and exact evidence variant

After the actual current build, provenance attachment verifies the genuine latest run path, its equality with the exact current plan, all original preflight file hashes, and the absence of symlinks before copying receipts beneath that current run. It cannot label a restored donor run as the current producer. Common pack therefore binds those original donor/provider/log/helper/config receipts into its ordinary inventory, and the unchanged collector retains them under the selected run. A separate raw preflight artifact preserves transport diagnostics if restoration fails; that artifact grants no compiler or proof acceptance.

The original collector remains exactly SHA-256 `64f2ee9bbbf5d4f77934bc1a24d4e95b4b260663c08094fc7e00320fab5b7fd8`. The original standard verifier at commit `1452ee086a028467ed375a8181b0d63deefda60b`, SHA-256 `fe3d6564e82d3daa8e5659a811cf19d1728cb1ced75df8170dedfd657356f3d2`, remains unchanged. I independently diffed the separately named retry variant against those original bytes: the only changes are the exact workflow SHA, the one required event `pull_request` to `push`, and the additional equality `compiled_source == head_sha`. This replaces a producer pin for a separately reviewed helper; it does not add a generic allowed-producer list.

All original final gates remain: exact source/controller/configuration hashes; provider/run/job/artifact identities; unchanged original plan and summaries; all 17 fresh roots and 102 output facets; actual imported hashes and borrowed namespace exclusions; full 42 public-head types and eight contract bodies; exhaustive 16-origin recursive standard-three-axiom checking; and independent mathematical acceptance. The helper output would be evidence for its real pushed helper source whose proof bytes equal 9f, not a fabricated successful standard PR run at 9f.

## Reviewed fail-closed refinements

The current bytes add only two narrow safeguards to the initially reviewed candidate. Before any provider download, preflight saves bounded `gh --version` and `gh api --help` receipts and requires the documented `--allow-escape-sequences` flag. The current official GitHub CLI manual lists this option at https://cli.github.com/manual/gh_api (Options); local older CLI installations need not support it. The candidate keeps the raw flag and fails before downloads if the runner lacks it. Actual downloaded ZIP/log size and SHA checks remain mandatory, so this capability check is not substituted for byte integrity.

Both locked-package restoration and the Lean build now explicitly require `steps.restore.outcome == 'success'`, preventing an unexpected skipped restore from starting package work or a cold build. I independently removed just these capability/receipt additions, the two guards, and their cascading source/workflow hash updates in memory; the resulting hashes reproduce all three initially reviewed candidates exactly. Both revised Python files still parse and the revised YAML parses. No original source, common controller, source/audit inventory, provider identity rule, or final acceptance gate changed.

## Conclusion and activation boundary

No blocking source or interface issue was found in this exact inactive candidate. This is source-review approval of the proposed mechanism, not approval to run it while the primary is active and not proof acceptance. Root must first inspect the actual completed primary result and decide whether this exact-source retry is warranted. Any activated config/new helper commit and subsequent provider/artifact pin require their usual exact-byte readback. The unchanged primary route and current proof branch remain authoritative until then.
