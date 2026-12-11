# Finite weighted boundary identities on distinct carriers

11 December 2026. Generic source checkpoint: `df10b372642e28193d5f7fc3a905cbc499e6d057`.

The implementation `JainFirst/Pairwise/FiniteWeightedBoundary.lean` defines the actual finite count between possibly distinct full generator carriers and proves its two-tag intertwining and four-tag homotopy identities. It includes identity-fibre normalization, coherent reversal of all endpoint conventions, and transport through the same specified endpoint equivalences. No square-zero statement is an input.

The supporting-code contribution changes no active blueprint statement or status. Its manifest action is an ownership label, not a claim that the original geometric continuation construction has been formalized. The native applications are reviewed separately in the proof-reduction contribution.

## Compiler and mathematical acceptance

Both owned roots were freshly compiled through the unchanged `tools/lean/local_ci.py` controller with warnings treated as errors, using Lean4.36.0 and the repository's exact dependency lock. The implementation uses only the three pinned mathlib imports listed in its source. The official mathlib cache was fetched for those imports; no project artifact seed was admitted.

The final fresh run is `1796953917483035425`; its plan records the published source checkpoint above. The implementation and exhaustive audit have exit code0, stable inputs and no borrowed owned roots. These are local compiler results, not a claim of whole-project compilation or of a hosted run.

The independent reviewer checked every source, compiler, direct-import, strict-output and log hash. The exhaustive audit uses actual module ownership, public export visibility, full elaborated types and complete definition bodies. It records38 actual-origin declarations, including two private declarations;29 public heads, comprising20 theorems and nine definitions; and no recursive axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

`independent-review.md` records mathematical acceptance of the generic theorem interfaces and the exact published-checkpoint reconciliation. It separately checks full distinct carriers, pair order, all four tags, original identity-fibre normalization, transposition of every operator and conjugation through the same equivalences. Its acceptance does not stand in for the native geometric bindings.

## Evidence

- `plan.json`, `summary.json`, `strict-results.json`, and `strict-inherited.json` are copied verbatim from the final controller run.
- `JainFirst.Pairwise.FiniteWeightedBoundary.log` is the empty successful implementation log.
- `JainFirst.Pairwise.FiniteWeightedBoundaryAudit.log.gz` is the complete, untruncated audit transcript.
- `audit-index.json.gz` is a parsed copy of all29 public types, nine definition bodies,38 axiom records and the origin summary.
- `evidence-sha256.json` hashes every published evidence file.

Replay from the exact published source with the unchanged controller:

```sh
python tools/lean/local_ci.py plan --base bb4df67c3a8c4d4aa726b09c281c45eec1db7e19 --contribution ci/lean/contributions/finite-weighted-boundary-980c.json
python tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh
```

The source hashes in the receipt are the authoritative tie to the compiled declarations. A later modification of either owned source requires fresh checks and independent review.
