# Independent hosted control source review

- Action: `continuation-homotopies--end-breaking-preglue`.
- Reviewed proof reference: `a463ca9cc653f9ae813a5419e4720fe1513f848f`.
- Review date: 2026-12-10.
- Reviewer: coordination and original-contract subagent, independent of the mathematical adapter and hosted controller authors.
- Result: **PASS for launching the scoped validation workflow, by source inspection only.**

## Reviewed candidate bytes

| File | Git blob | SHA256 |
| --- | --- | --- |
| `tools/lean/homotopy_end_preglue_evidence_158e49.py` | `cbd9f2db2d34501e5330deeda15d1a17c461ae49` | `f5fc17ba51a70c22acdcb815d3b4e89d5ef1b7ba5875bae3cd4b76d25f641002` |
| `.github/workflows/homotopy-end-preglue-check-158e49.yml` | `edfbb553589db5ec0d547cb34b4c320a7c22d02e` | `7fe7ff9c568b6fc24c8ca6cab0f82a489e4558ba583755231daf89db52915c55` |

Both candidate blobs were independently fetched through GitHub. Final deltas against the previously reviewed candidates were checked explicitly. They change the proof reference and Audit hash to the reviewed revision, add a 20 GiB pre-restore disk guard, bound swap to at most 4 GiB while retaining 8 GiB for build outputs, and include the resource receipts in the diagnostic packet.

## Scope, identity, and immutable inputs

The controller requires the intended repository, branch, push event, and actual checkout commit. It verifies that the proof reference is an ancestor, that all three owned source byte hashes match the proof reference, and that the owned source, control, configuration, and contribution-manifest working-tree bytes match their committed blobs. It records the actual workflow producer commit separately from the proof reference.

The common controller, gate, and donor bootstrap are pinned to these existing Git blobs:

- `tools/lean/ci.py`: `e54aab6a61d786c96d0ea94301f92240e4296ae5`.
- `tools/lean/lean_gate.py`: `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`.
- `tools/lean/continuation_class_constancy_577a_bootstrap.py`: `492d86785840247bb4f86c2d68754046f03de27d`.

The contribution manifest must contain exactly the original action, the Generic and Main implementation roots, and the Audit root. The common planner must report the same exact three-root set, expected audit, action, and actual source commit, without whole-project selection.

## Build and donor path

The workflow uses read-only repository and Actions permissions. The official Lean runtime archive has fixed size and SHA256 checks before extraction. The existing pinned donor bootstrap authenticates its producer run, commit, artifact identity and digest, inner archive identity, and ABI before using the unchanged common restore path. Reused compiled modules remain subject to the current Lake recipe and the existing provenance gate.

The first Generic build is explicitly an early diagnostic stage. The decisive subsequent invocation uses the recorded original three-root plan and the unchanged common controller's `--fresh` mode. Review of the common APIs confirmed the plan, run directory, strict-results, output-facet, and log paths used by the exporter.

## Evidence preservation and acceptance boundary

The packet records the actual producer commit and run identifiers, the reviewed proof reference, owned and project source hashes, control sources, original scoped plan, matching run records and raw logs, all six owned output facets when produced, and donor provenance. Each copied file is hashed in the packet manifest. The resource receipts are also included.

The exporter intentionally permits a diagnostic packet after a failed or incomplete build. Missing optional copy candidates are skipped; a packet's existence is therefore **not** evidence that the action has been discharged. Acceptance requires a separate receiver to check successful strict receipts for all three required roots, every required output facet and its hash, raw exhaustive audit output, declaration and inherited-contract coverage, exact original theorem types and definition bodies, and the standard-axiom condition.

No control source promotes the blueprint status or interprets a diagnostic artifact as mathematical acceptance.

## Limitations

This review did not execute Python, YAML, Lean, or the GitHub workflow; the shared executor was offline. The authored proof sources, exhaustive audit design, and hosted control sources have independent source reviews, but compiler success, actual resource sufficiency, complete artifact production, and mathematical acceptance remain pending execution evidence.
