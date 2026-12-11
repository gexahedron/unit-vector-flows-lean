# Geometry PR integration-cache route — bounded source review

## Finding

The current shared workflow can seed a main-scoped cache from the original portable checkpoint produced at `fe59918d3a4805eccba235f39e45abbe04c4febf`, without workflow or restorer changes. This remains conditional on actual geometry acceptance and the complete terminal checkpoint identity. The compiler/fresh step was reported successful, but canonical raw, all compiled contracts, and the finished checkpoint were not yet available when this plan was saved.

For PR #297 on the same geometry head branch, first use its ordinary normal/fresh integration run with the accepted push cache available. That is the shortest candidate route because it avoids a separate warming run. If a main-scoped seed is needed for reuse across branches or as fallback, the explicit manual-main resume path below is already implemented.

GitHub documents current-branch cache searches before default-branch searches; pull requests may restore head, base, and default-branch caches. Sibling caches are unavailable, while PR-created merge-ref caches have narrower reuse. A workflow_dispatch on main can create a main-scoped cache. These are eligibility rules, not a promise of a cache hit; the actual restore log, ABI, cache version, retention and source identity still matter. Primary source: https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching (cache matching, search priority, scope restrictions, trusted default-branch triggers; retrieved as `turn682819690view0`).

## Exact source basis

| Item | Exact binding |
| --- | --- |
| Current main | `a88794d87db6301991840def3ad15b0447ce6d82`, tree `56159ad51ef81816fced6e245e625daf2dcefa61` |
| Shared workflow | `.github/workflows/lean-ci.yml`, blob `60c789b9c3dde0053065488d2d59df02d05c7b83` |
| Reviewed-resume helper | `tools/lean/resume_reviewed_checkpoint.py`, blob `f9b6de1027e8ce45786725bbb8bd9cc2c4222f2a` |
| Common driver at both main and producer | `tools/lean/ci.py`, blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`; complete bytes equal |
| Gate | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |
| Repository cache documentation | `ca7bd6b9060de9c419fdb75442a04227f7c10b06` |
| Publication checklist | `6a15182e32d032840fa633a0dac45a2f07d7a513` |
| Candidate checkpoint producer | source `fe59918d3a4805eccba235f39e45abbe04c4febf`, run `48797488994`, job `150026416261`, attempt `1` |

The full shared workflow and helper, the relevant complete driver pack/restore/build/strict paths, and the publication checklist were read. The two main files were fetched at the exact current-main commit; the common driver was fetched at both main and producer. No archive bytes were downloaded.

## Route A — ordinary PR integration on the same head branch

After the independent geometry compiled-type/body/origin review passes, construct the publication candidate preserving fresh main and all 35 accepted implementation sources, manifest, audit and controls, while removing the owned temporary launcher. The historical producer remains addressable.

Use the existing shared workflow on the actual PR integration checkout. The planner discovers a contribution manifest only when exactly one added/modified manifest is present; inspect the actual plan and `fresh=true`. It must contain all 35 implementation roots and the audit, together with any genuinely changed additional Lean sources required by the planner. A cache hit does not remove any root or fresh check.

The normal shared restore uses the compatible ABI prefix. An eligible accepted cache from the same head branch can therefore supply the dependency progress. Record the actual restored key and source provenance; do not infer which cache won merely from the intended producer. If no suitable cache is available, stop treating this as the fast route and use the existing main seed mechanism where authorized, rather than changing gates.

The actual integration run must pass normal build and strict/fresh checks. Bind its checkout and PR parents, source identities, actual commands and audit records. The accepted prior semantic reviews carry only where source/type/body identity is established.

## Route B — explicit main-scoped seed, if needed

The helper is restricted to `workflow_dispatch` on `refs/heads/main` using the shared workflow. An initial warming run can use one existing, small main root so the planner is nonempty; it must not name unmerged geometry source files.

| Existing dispatch input | Proposed value |
| --- | --- |
| modules | `JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows` |
| contribution | empty |
| checkpoint_run | `48797488994` |
| checkpoint_attempt | `1` |
| checkpoint_source | `fe59918d3a4805eccba235f39e45abbe04c4febf` |
| checkpoint_workflow | `.github/workflows/continuation-class-compact-geometry-b88d.yml` |
| checkpoint_sha256 | **Pending: exact original `checkpoint.tar.gz` SHA256 from the completed producer** |

The proposed module was fetched from exact main at blob `559c8167febbe7e7098a20576b9ba539b8c72e41`. No timing claim is made. An empty contribution means this warming run is not geometry fresh acceptance. It still performs the real normal common-driver build for its requested main root, and retains the full restored cache; the driver does not prune the cache to that root.

The helper authenticates the exact producer attempt, workflow, source and repository through the API; it requires the unique unexpired named artifact and its actual producer metadata. It then checks the downloaded two-file package, the explicitly pinned original inner-tar digest, and the marker's exact source/ABI/producer/cache-only fields before invoking the unchanged common restorer. The common restorer verifies its complete inventory and member digests, rejects unsafe paths and conflicting existing files. The workflow suppresses normal native-cache restoration when explicit checkpoint pins are supplied, so this path does not overlay a potentially conflicting prefix cache.

The original producer already uses the same driver format that emits source/producer fields in `checkpoint.json`. Its actual tar digest and finished artifact still require terminal evidence; this note supplies neither a guessed digest nor a dispatch-ready request. The helper accepts some failed-progress producers by design, but this plan waits for the required accepted geometry producer.

Following a successful reviewed restore, the shared workflow saves the compatible cache under the actual main checkout and attempt. That main-scoped cache is eligible for subsequent PR restoration. It cannot force the PR to select main instead of an eligible current-branch match. Existing immutable caches, eviction and version matching remain runtime constraints.

Then perform Route A's full publication integration run. A successful warming run is cache preparation only.

## Boundaries

No workflow dispatch, ref update, source edit, cache deletion, archive download, new fixture, or stage/action status mutation was performed. No ZIP-byte rehash is claimed: the helper authenticates API artifact metadata and explicitly verifies the original inner tar. Final publication retains the actual normal/fresh gate and removes the temporary launcher. The original conservation action remains Open until all required stages and final integration are accepted.

Machine companion: `1098a0cda1eeab6404d0a6ef7c3c7a4de46b8b81`.
