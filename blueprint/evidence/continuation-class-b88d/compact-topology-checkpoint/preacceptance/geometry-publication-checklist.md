# Geometry35 publication and merge checklist for PR #297

Status: **prepared plan only**. No successful geometry-stage acceptance, merge, ref update or blueprint closure is asserted or performed here.

## Observed PR, run and main

PR #297 is the draft “Construct compact original root and parent junctions on a common clock”, branch `codex/continuation-level-compact-geometry-b88d`, targeting main. The bounded PR read showed head `58d9dd9983e7d26b893c20f12d30f7d631b7780e`, tree `b59cc4e06ca8a44d5093f6570039187cff5bb9fc`; its then-current body still described that now-failed run as in progress.

The subsequent audit-only retry is reported and source-bound separately as `fe59918d3a4805eccba235f39e45abbe04c4febf`, tree `1ac97747d1df6dcd9432363e5206cf88afa4a0ab`, run **48797488994 / job 150026416261 / attempt 1**, early receipt `1f63df87befe1aee24c95dba26c9dea5168d16d8`. It is not accepted by this plan. Use the eventual actually accepted source/run, denoted S below, rather than a stale PR-body value.

A single fresh main-ref read returned `a88794d87db6301991840def3ad15b0447ce6d82`, tree `56159ad51ef81816fced6e245e625daf2dcefa61`. The complete 17 root entries were compared to prior main95b9/tree `df34d80cfc324717c454bcba4b2971a46c1db136`. Only .github, blueprint, docs and tools changed. The other 13 root entries are exact, including the entire JainFirst tree, JainFirst.lean, ci, paper, AGENTS and all toolchain/Lake pins. Root independently confirmed that comparison. **There is no new reachable Lean dependency change**, so the prior source-compatibility work carries forward without a new import-graph inventory.

The actual milestone, atomic subtree and complete-source-audit blobs also remain exact to95b9. Receipt `9241dbb75ee6195559d41bbc811f04f5045c7a36` therefore carries forward: **609 Proved / 24 Open / 0 Conditional; 633 nodes / 1,558 edges; unchanged Open conservation action and its complete 219-node closure**. No peer reduction is attributed to this contribution.

## 1. Finish actual stage acceptance before publication

- Obtain the complete terminal job log for S, not an incremental success fragment. Bind source commit/tree, workflow event, run, job, attempt, normal-build conclusion, final job conclusion, actual source plan, compiler/driver pins and checkpoint provenance.
- Require successful normal warning-failing compilation and the actual unique strict-driver invocation. Bind all **36 actual fresh compiler commands and outputs** to the **35 implementation modules plus the audit**, including the accepted auditor blob. Do not infer this from the requested manifest or a cache hit.
- Run the unchanged primary validator `ff3c2e2db8963f503160d68a20da65370f3e6818` and independent checker `84508d010312cb45817d4ff9e0f87df5666edd67` on the same complete raw. Resolve the source inventory from the existing bounded chain in memory only: I5 digest `525281317dc8b6a406505152ab2c8d4bc60c5268463e86bf869de4aadfd3b871`, plus the separately bound current audit source. If any later source repair occurs, require its exact bounded layer first.
- Require **46 full PUBLIC records, two complete CONTRACT bodies, 35 ORIGIN records and one TOTAL**, plus the complete discovered AXIOMS inventory. The exact actual declaration count must come from the run. Preserve the mandatory authored private theorem, all generated/private origins, closed types/bodies, exact names/kinds/owners, visibility, full rendering and lossless fingerprints. Recursive axiom sets must be subsets of the existing Std3 allowance.
- Obtain the independent compiled semantic review of all 46 public types, both definition bodies and the actual private/generated declarations. Preserve original maps, forests, frozen payloads, full cuts, clocks and nearest-family quantifiers; retain all material hypotheses and source-provenance conclusions.
- Preserve every canonical raw part and its reconstruction manifest, execution/source/cache receipt, both parser receipts and semantic acceptance. Existing paired source/control reviews remain evidence; they do not replace this actual execution gate.

The current auditor replacement is `4c9083b5401672a09772ca4980fc8cd058285344`, with owner `57e2d8cf5f1d20cfceccaf60a46cd8c575a87066` and independent review `d5fc5efe8d723ba80af0e56a630e9a5ae6b31c2e`. It changes only the reserved local identifier. The historical control bundle still describes its original112017 baseline; the acceptance receipt must explicitly bind the actual compiled replacement rather than silently relabel the old bundle.

## 2. Retain the exact owned publication surface

The existing manifest is:

`ci/lean/contributions/continuation-level-class-compact-geometry-b88d.json`

Its blob `0d05e105be820b267385d775ea399515935c138c` names exactly 35 roots and the auditor:

`JainFirst/Unconditional/ContinuationLevelClass/ConservationCompactGeometryB88dAudit.lean`

Keep the exact accepted 35 implementation blobs, accepted audit blob, manifest, material selectors and validators. The material selector file is:

`blueprint/evidence/continuation-class-b88d/compact-geometry-material-selectors.json`
(blob `0ac44867c176a93c5b99a6f0c3bf73f12ff8570b`).

Existing durable evidence is under `blueprint/evidence/continuation-class-b88d/`, including:

- `compact-geometry35-source-inventory.json` — historical base; retain its identity.
- `compact-geometry35-{second,third,fourth,fifth}-source-delta.json` and matching `resolve-compact-geometry35-*-inventory.js`.
- `validate-compact-geometry-fresh.js` and `independently-check-compact-geometry-fresh.js`.
- `compact-geometry35-control-bundle.json`, control reviews, exact source-repair reviews and launch/source bindings.
- `compact-geometry35-<source-prefix>-complete-run.manifest.json`, its ordered log parts, primary diagnostics and execution/source/cache receipts for each completed run.

Add the successful S evidence using that existing source-prefix convention. Suggested new bounded publication leaves, to be created only when their facts exist, are `compact-geometry35-acceptance.md`, `compact-geometry35-accepted-source-binding.json`, `compact-geometry35-publication-tree-review.json` and `compact-geometry35-integration-source-binding.json`. Preserve failed-run history and uncompiled text-draft labels. Do not publish an expanded source/import inventory.

The complete bounded comparison at observed head58d9 against its original5540 baseline contained **190 changed paths: 186 additions and four legacy uncompiled-draft modifications**: 36 Lean sources, one manifest, one temporary launcher and 152 evidence/text-draft files. This is a historical path count, not the future publication count; derive the final bounded owned overlay from S after its extra evidence is committed. Text drafts for later compact topology stay evidence-only and do not expand this production scope.

## 3. Remove only the owned temporary launcher

Remove from the publication tree:

`.github/workflows/continuation-class-compact-geometry-b88d.yml`

The observed58d9 blob was `afcd2090030b59460096cf1ce66bdab4d9fdb4e8`; its first line explicitly requires removal before merge. The later retry version may differ, so identify the exact S leaf when constructing the deletion.

Do not remove any peer workflow. The accepted S commit and its historical launcher remain reachable as the source of the recorded run. Deleting the temporary launcher from the publication tree must not alter the 36 accepted Lean blobs or their gates.

## 4. Assemble from current main and preserve all peer changes

Immediately before publication, bind a fresh main M and the expected PR head. Construct the candidate from M's complete tree plus only the bounded owned overlay from S, omitting the temporary launcher and adding only the completed acceptance/publication evidence. A merge commit or equivalent reviewed assembly must preserve M; do not replace main's tree with the older topic tree.

Check the complete actual candidate delta: all non-owned leaves retain M's mode/type/blob; all owned Lean leaves equal S; the manifest and controls retain their accepted identities; no unexpected deletion or colliding peer path is overwritten. A changed shared dependency or pin is a concrete integration gate requiring evaluation, not permission to reuse stale source bindings.

In particular, a887 contains new shared infrastructure that must remain intact:

| Path | Current main blob |
| --- | --- |
| .github/workflows/lean-ci.yml | 60c789b9c3dde0053065488d2d59df02d05c7b83 |
| tools/lean/resume_reviewed_checkpoint.py | f9b6de1027e8ce45786725bbb8bd9cc2c4222f2a |
| tools/lean/test_resume_reviewed_checkpoint.py | 4e1347f92cd9dd043e57f5692c3059e2eab0f0c6 |
| docs/build-cache.md | ca7bd6b9060de9c419fdb75442a04227f7c10b06 |
| tools/lean/ci.py | e54aab6a61d786c96d0ea94301f92240e4296ae5 |
| tools/lean/lean_gate.py | 6ca3bf0ddf9629f721a4c1c494534d33da641d4b |

The shared workflow adds an explicitly pinned manual-main checkpoint option and a graceful timeout wrapper. Its existing manifest selection, normal common-driver build and fresh flag remain present. This plan preserves that peer infrastructure; it is not a new independent audit of the helper.

Also preserve every current blueprint view/builder asset:

| Path under blueprint/ | Current main blob |
| --- | --- |
| README.md | c1a63723ee9679a3c4c4ae982085dd075a5af8d1 |
| build.py | 6abecfc97b95d5ebc8bc51d49217ae35834ae9d7 |
| geometry.py | 309f9f006aede24bac49bd7e4c0e5d3058376d96 |
| template.html | 710acf5d62e72cf88c684c9c1e080a5f2ed48f25 |
| index.html | bd023d977b1f56c75cd0b54fae43fd760bce4286 |
| layout-audit.json | 3e97519b8541770aea367fa2e04f77e5d8ce5139 |
| dependency-tree.html | db6624b5a75f0d85cc66b3a82c610893f90ace6d |
| dependency_tree.lock.json | b9946a190e906bff4af7fedc5df1d8734f0ac285 |
| dependency_tree.svg | e7e3ceac9c13c51504a29f54d3b1082c5669d3c0 |
| dependency_tree_layout.json | 5c4748bcb7d5d45eea4969f3fa3706b8ced35337 |
| global_tree.py | b095913bede82d260491f360dbe6f1a8c2de9d6b |
| test_tree_layout.py | b4a5b723ae11dce0f4fe9d62f6d0c7411901a801 |
| tree-layout-audit.json | 69e5eba18125420c729442693b4fa88e87c0d580 |
| evidence/view-toggle-20261211/ (whole subtree) | 81d7715ab6b76750fe52972413aab96823097bc5 |

The existing layout-area and frozen-position inputs are not changed by this stage. Main's milestone blob `be2dbf70a2fd3701b6d5fa9511ea452d69590f51`, catalogue `cafcd66c1d0cb0ea5729b476512d071c5cff6c7f` and complete-source-audit `1458e5508fa9d01bff7f1aa47eccb232cd25e831` stay exact unless later independent peer work changes them. Do not restore old1bc256 build.py. The eventual full-action closure worker must rebind the fresh builder and both visual views separately; that is not part of this geometry merge.

## 5. Verify the actual integration build and source binding

Use the current shared Lean CI workflow on the concrete candidate/PR integration commit. Its planner must see the single owned contribution manifest and retain fresh checking. Check the executed plan, not only workflow intent: it must include the 35 implementation roots and the audit, plus any genuinely changed additional Lean source required by the planner. An unexplained broader scope or a missing fresh root is a blocker to investigate.

Record the actual checkout SHA and, for a PR merge checkout, both authenticated parents. Verify all 36 Lean source blobs against the accepted S and the integration tree, and bind the unchanged pins, manifest, audit, validators and full stage inventory digest. Preserve current-main dependencies and the new shared workflow.

Use a compatible reviewed checkpoint rather than starting an accidental cold build. If a main-scoped seed is needed, the new helper's manual-main pin fields require the exact reviewed producer/run/attempt/workflow/source and original checkpoint.tar.gz hash. A cache restore or failed-progress checkpoint grants no proof acceptance. No new shared-workflow bypass or controller edit is part of this plan.

Require the actual integration build's normal/fresh gate success. Retain its complete source/build binding and check the audit results against the accepted stage contracts. Reuse existing semantic/source reviews where exact identity applies; only a real changed dependency or discrepancy warrants a new proof review. Stop optional duplicate fixtures and source scans once this gate is satisfied.

## 6. Merge and verify the result

Only after the preceding evidence and integration gates pass: refresh PR #297's body to the accepted source/run/evidence, remove draft status, verify the expected publication head and current base, and merge using the authorized exact head. If either moves unexpectedly, rebind the concrete candidate before merging.

Read back the merge commit and compare its complete tree with the reviewed publication candidate plus any explicitly reviewed final evidence-only additions. Confirm the 35 implementation blobs, audit and manifest, absence of the owned temporary launcher, preservation of all peer source/control/blueprint leaves, and durable links to the accepted execution.

Update the claim's progress to distinguish geometry-stage acceptance from full-action acceptance. **The original conservation action remains Open** while moving forest and final compact topology obligations remain unaccepted. Do not alter active milestones, catalogue, complete-source-audit action status, rendered blueprint or source-contract scope in this stage publication.

## Bounded path-count correction

The original prepared checklist is blob `6a15182e32d032840fa633a0dac45a2f07d7a513`. Root's complete actual tree comparison at source fe599 found 207 changed leaves: 203 additions and four legacy uncompiled-draft modifications. All four draft leaves on main a887 still equal their historical 5540 blobs; no peer collision was found. The author acknowledged that the old 190-path count was a total, not an additions-only count. This correction changes no publication, proof or integration gate.
