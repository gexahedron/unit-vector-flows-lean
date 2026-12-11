# Independent review of the main local-cache update

Date: 2026-12-09. Reviewer: `/root/final_contract_review`, non-author of the main update.

**Bounded result: no mathematical-source or primary-landing footprint conflict introduced by this main delta.** This is a Git source/provenance and instruction review, not acceptance of the new local controllers' runtime behavior, a fresh proof result or a new landing candidate.

## Exact comparison

- Previous reviewed main: `f733b04cb5f19babacbc90228efbb5179a9dc8e4`, tree `c87612e10ebc57e03f19aa581952ad0a89b80649`.
- New main: `8025fe6e529d1dec536e9371a38b9303426f6a53`, tree `66265d4d4234749eba0172641d364a9683fca54c`.
- The comparison is ahead by exactly two commits: controller contribution `cbe62c1e247ac9747f734caf58bedc0bc8e40ba5`, followed by merge 8025. The merge's ordered parents are f733 and cbe62c1e.

I independently read the Git comparison and walked every changed existing subtree. Only root, docs, tools and tools/lean required descent. There are exactly six changed paths, no deletion and no other existing-file/mode change:

| Path | Change | New mode | New Git blob |
| --- | --- | --- | --- |
| `AGENTS.md` | modified | `100644` | `e3eea0585ed8d7980872d63438d6e1a58bc98fac` |
| `docs/build-cache.md` | modified | `100644` | `062e929ef638f7601ca8d41121fd274e5a747a66` |
| `tools/lean/local_ci.py` | added | `100755` | `528600442d775a845dffb9cb97cd7526f4c868c1` |
| `tools/lean/provision.py` | added | `100755` | `10981b415fd93e2512b8221e09d4df87b18de099` |
| `tools/lean/test_local_ci.py` | added | `100644` | `cf9d28229732a1f63afaa03ec005ce66095494e9` |
| `tools/lean/test_provision.py` | added | `100644` | `613f478e8002e68814613d2217a83acaae202d4d` |

## Preserved source and control objects

The following complete trees or blobs are identical between the two mains:

| Path | Unchanged Git object |
| --- | --- |
| `.github` | `392ca15a9ee084f0f459cc305523d70b2cf99085` |
| `JainFirst.lean` | `d9698a334082fdb1a8f05445b4f116aae9bb6c95` |
| `JainFirst` | `6c54e05373715975ee89a8a4e2fc691eb997f10b` |
| `blueprint` | `92f954482e1c20d299ea139b743d231a6c68270f` |
| `ci` | `348f8f7afc38504ed1a18c2d7691838daa7f3260` |
| `lake-manifest.json` | `91cb985e775b02a98ea5f72c4c696893702c6e03` |
| `lakefile.toml` | `8ca984471b85e5b56644f7aa12d55f988beb7f58` |
| `lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `paper` | `85edb565b6aaf3b0ab24785e317ec7f807007a30` |
| `tools/lean/ci.py` | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| `tools/lean/lean_gate.py` | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |

Identical JainFirst and umbrella objects preserve all mathematical sources. Identical paper and blueprint trees preserve the manuscript, mathematical records/statuses, frozen layout, evidence and coordination. The exact coordination blob remains `98b5e39e8cefc062200a1d7bac01990fe308f8ad`; the merge does not lose the intervening f733 coordination update.

The original common `ci.py` and `lean_gate.py` are unchanged. Existing workflows, CI manifests and package/compiler/configuration pins are unchanged. The newly added local-controller tests are source additions; this review does not report that they were run.

## New local instructions and the hosted route

I read new AGENTS.md first and compared its full content to old blob `e33ee367a5dbb13ec8ec204b929b24eaa7781808`. Removing the four newly added local-cache instruction lines reproduces the old text exactly. Every existing mathematical acceptance, cache qualification, source ownership and blueprint rule is retained.

The new instructions require `tools/lean/local_ci.py` for future local builds/checkpoints; preserve private plans/logs/strict outputs and unchanged pinned common drivers. Fresh Mac worktree seeding must use the coordinated provisioner, not an ad hoc .lake copy or shared mutable build directory. A packages-only seed supplies no project outputs; a compatible project baseline must be identified before building. APFS cleanup must use actual private/shared allocation evidence rather than apparent folder totals.

Updated docs/build-cache.md explicitly keeps **hosted CI and archived replay controllers on unchanged ci.py with their existing explicit state/cache environment**. It also calls every seed unqualified diagnostic progress and retains fresh owned-root/audit checks, imported-artifact provenance and independent original-contract/evidence review. This main update therefore does not require altering our pinned hosted driver or replaying a local build.

No local build, checkpoint, provisioning, cache cleanup or other local mutation was performed for this review. I did not audit or execute the new provisioner/controller implementations and do not grant operational approval for a future local action merely from their presence on main.

## Ten planned destinations remain free

I freshly resolved all ten destinations against main 8025; all are absent, with no path conflict:

- `JainFirst/Unconditional/ContinuationPhysicalPhase`
- `.github/workflows/continuation-native-core-check-0b33.yml`
- `.github/workflows/continuation-physical-phase-check-0b33.yml`
- `tools/lean/continuation_native_core_evidence_0b33.py`
- `tools/lean/continuation_phase_evidence_0b33.py`
- `ci/lean/diagnostics/continuation-physical-phase-native-core-0b33.json`
- `blueprint/evidence/continuation-physical-phase-0b33`
- `blueprint/evidence/continuation-physical-phase-20261209-0b33`
- `docs/validation/continuation-phase-slice-20261209-0b33`
- `ci/lean/contributions/continuation-physical-phase-20261209-0b33.json`

In particular, the four new tools are siblings of the two intended phase evidence helpers, and the new documentation does not occupy the owned validation directory. The diagnostics parent remains absent, so its future additive insertion still preserves all existing CI siblings.

The [d462685a composition review](https://github.com/gexahedron/unit-vector-flows-lean/blob/08c3fdee8ca2d5830ddc28e370636eaebf9b5fc0/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/non-author-primary-only-preview-d462685a.md) remains a historical review of exact f733/main and 7811/primary objects. This report does not create or certify a revised candidate, rebind the forthcoming PaperPhaseContract repair, or copy any primary/integration/peer ancestry.

## Remaining boundary

This delta introduces no new mathematical dependency-source difference from f733 and changes no pinned common Lean gate. Complete proof, actual type/body/origin/axiom, original archive and mathematical acceptance remain pending. Both action-status and peer-predecessor boundaries remain unchanged.

Any eventual landing must preserve the then-current main, bind the final reviewed proof sources and retain the primary-only exclusions and ancestry discipline. No main, proof, workflow, shared gate or active ref was edited here; only this additive report is saved on the reviewer's private branch.
