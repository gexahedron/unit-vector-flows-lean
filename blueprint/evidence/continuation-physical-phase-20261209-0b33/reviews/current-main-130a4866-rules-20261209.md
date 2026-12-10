# Current-main preservation and landing-rules review — 9 December 2026

## Result and exact scope

This is a bounded read-only review by the claims_review agent. It compares current main `130a48663209262d4d44dec1590ba1e3719b1b23` against the integration's pinned main `0909d32dacf62934dedf0df23351a2467ad19062`, and records the readable GitHub branch/rules settings. Current main's parent is `670a632339b34bcb1924757adf8be406fc711fb1`; its final commit updates the phase progress paragraph.

The parent supplied working primary `0c070b3b27c54d20a9cc7100c03f48070f520959`, integration `36152f9966cc77f7e13be7c58d9f74af4312dcac`, and later evidence checkpoint `56525fc59a0e62215aa0789e0e61740715ce7e86`. These identifiers are distinct from a claim of compiler acceptance.

**Two pre-existing Lean files changed; their membership in the current complete integration import closure is unresolved.** Existing common gates/configuration and the manuscript are unchanged. The original phase action remains Open and solely claimed by 0b33. Readable GitHub settings advertise no named required status check, subject to the administrative-read limits below.

Only this review file is added to the reviewer's helper branch. No source, settings, workflow, status, claim, main ref, primary ref or integration ref is changed. No compiler or diagnostic workflow is run.

## Source comparison

The reviewer followed only changed shallow Git/Merkle subtrees, pruning identical tree hashes. Seventeen changed subtree pairs were inspected. Two newly added evidence subtrees were retained as exact tree objects without expanding their binary content. The independent Git compare agrees: **137 changed paths, comprising 129 additions and 8 modifications, with no deletions**.

[Exact current-main comparison](https://github.com/gexahedron/unit-vector-flows-lean/compare/0909d32dacf62934dedf0df23351a2467ad19062...130a48663209262d4d44dec1590ba1e3719b1b23).

### Modified pre-existing Lean sources

| Path | Old blob | Current blob |
|---|---|---|
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/RadialFromCapture.lean` | `6f2a16adb6f2a0069a9382f6cb4e8e7c130cc99d` | `7ad498a5494ec8851db8b71c78e58841fbd6b97e` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/Shell.lean` | `67f7ddedb2848baee04b8903127769c715449bbd` | `12dd1d7c97517d60921a71c8c2b616fd27a9125f` |

RadialFromCapture replaces the import of `TrineHeightCriticalClassMeanValue` with `NativeSelectedStageFirstDiscNeckCoordinates` and qualifies the small-energy bound through the original physical-coordinate namespace. Shell replaces the import of `TrineHeightCriticalClassShell` with the newly supplied `DiscCollarPreglueCloseness.HalfAnnulus` and opens that namespace. These are actual import changes, not merely whitespace changes.

They belong to the separately accepted disc preglue closeness contribution and must be preserved in a new main-based candidate.

### Added Lean sources

| Path | Current blob |
|---|---|
| `JainFirst/Native/NativeDiscFacePreglueCutoffClass.lean` | `6412b264349aed5441123cdc63ce872737817892` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/Audit4b50.lean` | `87cb39f002cd72d1637ca1ad69d7fe1e72c42a07` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/HalfAnnulus.lean` | `9631e92e3527d8126823c046d3428821ee8b359d` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/OriginalConvergence.lean` | `5113357c01abbd4d35f0c7ab99e445b3aa92ca7e` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean` | `65cc3a00acfa26fd2b07c4abfa58bd1545a7b167` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperGeometry.lean` | `d8b6228964af0cf3ac937646564bcd6a03f45eb3` |
| `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckActualMarkedDiscHalfTarget.lean` | `838dcbd8d6b24545b37c55746076ae303bf80364` |
| `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOldStripBackwardAmbientVariation.lean` | `c064689821b20255645dd0d8f61632525b2db82d` |
| `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckStationaryBackwardFrameTransfer.lean` | `f0f530b4d0a6bd7c9511c10fe077d24b4df27522` |

The current main also adds two 4b50 workflows, four 4b50 helpers under `tools/lean`, the 4b50 contribution manifest, and its evidence. The exact added evidence subtree objects are:

- `blueprint/evidence/disc-preglue-closeness-4b50`: `17fe9a37952f95441df3c18959b993e8a0df7cec`.
- `docs/validation/disc-preglue-closeness-4b50`: `841de7ef446405214268d802d81b4cd02a4a59fb`.

The other modified existing files are `blueprint/coordination.md`, `dependency_graph.svg`, `index.html`, `milestones.json`, `atomic/catalogue.json`, and `evidence/complete-source-audit.json`. Preserve their peer publication updates; do not replace them with the older integration copies.

### Unchanged shared inputs

Every pre-existing file under `.github`, `tools`, `ci` and `docs` is unchanged; only the owned additions above occur there. In particular, the common compiler/checking gates are unchanged. Entire `paper` and `archive` trees, `AGENTS.md`, `JainFirst.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are also byte-identical. No shared acceptance-rule or manuscript edit was found in this delta.

## Explicit unresolved dependency condition

The complete current 3,193-row import inventory was retained at a now-unavailable local path. Its durable inventory index binds a digest, but does not include the full graph bytes. The build-cache reviewer confirms that the original artifact's `plan.json` names only the 35 selected roots; inherited build-artifact records may contain a superset. Neither is the complete transitive source graph.

Therefore this review **does not claim that RadialFromCapture or Shell is absent from the current integration/primary closure**. It does not infer absence from the remaining-build list, the older 3,191-module graph, or a partial artifact inventory. No current full-graph membership claim is made for the additions either.

The isolated artifact verifier is being extended separately to reconstruct static import closure from the pinned producer checkout, using comment/string-aware import analysis and Git-blob matching. Until that produces an exact membership result, current-main dependency compatibility remains a landing condition. If either modified module belongs to the closure, reconcile its changed source/imports and any affected exact-source validation. If neither belongs, the observed main delta needs preservation but does not induce a phase dependency repair.

## Action status and ownership

The complete catalogue record for `continuation-maps--breaking-phase-slice` is identical to the record at pinned main `0909d32d`: statement, assumptions, prerequisite, evidence and `status: "open"` are unchanged. Current catalogue blob: `d89b138f7ec6aab8b005bc60864d078801bb2605`.

Current coordination blob `3d4ef8aa00b2b4b2012c00144f80f034b8192fe8` has exactly one active claim to this action: session `0b330a20fc20`, PR #143, namespace `ContinuationPhysicalPhase/`. The earlier 6c82 investigation remains released. The open issue list and relevant current continuation comments disclosed no new competing phase claim. The new cylindrical index claim #167 explicitly excludes phase #143 and equation continuity #134.

This is a bounded coordination check, not an exhaustive mathematical review of every peer branch.

## Equation predecessor and publication boundary

PR #134 remains **open, draft and unmerged**, with exact head `ce64be11f681e2d7f4a14d503af8c8fc723df174`. The final read reports `mergeable: true` and `mergeable_state: "unstable"`. Its normalized base metadata is not used as a current-main source pin.

The latest relevant comments retain the same-family handoff. The old request for an extra `hFeatures` interface was expressly withdrawn in favor of the native-C0 finite-probe argument. No newer peer comment changes the required predecessor interface.

The current PR body still records automatic approval review's block on publishing the original raw archive, pending explicit approval of that disclosure. The reviewer did not download, republish or otherwise bypass that block. Technical mergeability does not establish final evidence acceptance or resolve the publication boundary.

## Readable branch protection and rulesets

The following supported GitHub GET reads were made without changing settings:

| Read | Observed result |
|---|---|
| `GET /repos/gexahedron/unit-vector-flows-lean/branches/main` | Head `130a4866…`; `protected: false`; `protection.enabled: false`; required checks `enforcement_level: "off"`, `contexts: []`, `checks: []`. |
| `GET /repos/gexahedron/unit-vector-flows-lean/rulesets?includes_parents=true&per_page=100` | Empty list `[]`, including requested parent rulesets. |
| `GET /repos/gexahedron/unit-vector-flows-lean/branches/main/protection` | GitHub HTTP 403: `Resource not accessible by integration`. |
| `GET /repos/gexahedron/unit-vector-flows-lean/rules/branches/main` | The connector rejects this endpoint under its allowlist; no applied-rules response was obtained. |

**No specifically named required check is advertised by the readable current branch/ruleset metadata.** The full administrative protection endpoint and branch-applied-rules view were not available, so this is not a claim to a complete administrative settings audit. No bypass, escalation or settings change was attempted.

## Consequence for eventual landing

A successful complete integration can support the primary mathematical review only with the already required exact source/type/body/origin/axiom and artifact reconciliation, including the primary-owner restriction and final main compatibility. It remains evidence of its actual integration run; it must not be relabelled as a separate primary workflow success.

The readable GitHub settings expose no additional named-check requirement, but they do not replace the repository's mathematical/evidence acceptance conditions. Build the eventual candidate from then-current main, preserve the peer changes above, retain the exact predecessor payload and its separate acceptance boundary, and resolve the complete import-closure condition before declaring that candidate compatible. This report neither accepts the full phase action nor authorizes a source/status promotion.

The reviewer authored some phase support modules and earlier integration tooling. This preservation/settings check is not an independent non-author review of the complete mathematics.
