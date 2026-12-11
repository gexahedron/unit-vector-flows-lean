# Independent review: repaired frozen validation source union

Result: source/control PASS for the exact retry-4 head and prospective integration below. This review does not establish compilation, fresh-check success, audit acceptance, action closure, or readiness to merge.

## Exact identities and complete tree comparison

- Frozen base: d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231, tree 8ce8403ec581255d161734e697c204a2353dc63b.
- Reviewed parent head: 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356, tree efaef8a99c9a47ff27894cef0909f297b9940754.
- New validation head: b6d14410d7c1b601eba98ba5bebc4c6dae8472a1, sole parent 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356.
- New head tree: e36942e776a06c7f5494e7a032100b2eb501df64.
- Actual GitHub prospective integration: 8eed42c99f219df4981ade7c905cb6526b330f9c. Its parents, in order, are the frozen base and the new validation head. Its tree is exactly e36942e776a06c7f5494e7a032100b2eb501df64.

A complete Merkle comparison, using nine bounded, nonrecursive changed-tree pairs with no truncated response or unexplored changed subtree, found exactly five leaf changes relative to the reviewed parent. All have regular-file mode 100644; there are no deletions.

| Path | Old Git blob | New Git blob |
| --- | --- | --- |
| .github/workflows/lean-ci.yml | e85e3fe7eceae7b5ba2bb0d2465fb1986126de0b | 376b099d444a2f1beb703ad346ab1785713a246c |
| JainFirst/Unconditional/ContinuationCoherentCorrections/Finite.lean | c4450b8d7ca716af9ab0fb55f716e75b7e127373 | d5ff5df3722545d3060c189d78cbbf9d38b7a4e5 |
| JainFirst/Unconditional/ContinuationCoherentCorrections/Framed.lean | 70911ec318f66e93fb253d45d21a9e6b8f279a08 | 01cf8e4546471777d0b74395fd38296f738c4e85 |
| JainFirst/Unconditional/ContinuationCoherentCorrections/RegionalContinuity.lean | a455a9cd67d422776e7fdf132c936819572a075b | a6855d7dec344de4173ef8fcc90b229ccf9d398d |
| docs/validation/continuation-native-continuity-440d/frozen-validation-static-inputs-v3.json | absent | 03ba57969f908f615ee725115c18c50255456f56 |

The parent source/control review is immutable blob c0add6c32579761fbedf2fb05e6da272cfb9ad73. Together with this complete delta, it binds the full new source union, rather than relying on GitHub's capped compare-file list. The resulting tree has 115 changed leaves relative to the frozen baseline: the same 110 added Lean sources, the same contribution manifest, one validation workflow, and three validation documentation files.

## Source map and dependency identity

The static-v3 file is 57,913 UTF-8 bytes, SHA-256 55c9e4f32223f17d403b58940e9f3ede35ea7000d818070d0a5a926820f87bf2. It remains explicitly static and marks compiler acceptance pending.

I independently rehashed every one of the 110 actual source byte strings and compared both source maps. All match. Exactly three Git-blob and SHA-256 source identities change; the other 107 remain byte-identical to the previously reviewed union. The expected root names, 110-root count, nine owned modules, single owned Audit, frozen base, action, and compiler/configuration identity are unchanged. All nine owned mathematical files and their audit/manifest are unchanged.

The new coherent source-commit pin is 312d7d46d8cacfd190314d77814ac96a5ba1549e, whose sole parent is the original peer pin fad1dfdc9ab55bcd47ef39905b62b969df99fc2f. Four bounded tree reads independently verified all eleven coherent entries against that commit: the three repaired blobs and eight unchanged blobs all match. Static-v3 retains the original coherent pin and lists the three explicit source overrides.

The three repaired files have exactly the same imports. The parent review's 69 external JainFirst import bindings therefore remain applicable. The complete tree delta also proves that tools/lean/ci.py, tools/lean/lean_gate.py, AGENTS.md, the toolchain, Lake files, locks, manifests and all remaining source bodies are unchanged. No dependency qualification or fresh-gate rule is waived.

## Mathematical effect of the three repairs

Finite and Framed were independently reviewed in blob dfda9f37a9459a72587203595b8a26e794fb0e64; I also compared their complete before/after source strings.

Finite adds one scoped omission of an unused automatically included completeness instance from the reflexive later_correction lemma. This intentionally strengthens that lemma's public telescope, so it is not described as literally type-identical. Its equality and rfl proof are unchanged. Three unused hypothesis labels acquire leading underscores; their types, positions and construction hypotheses are unchanged. The prior independent review checked relevant callers and found the actual constructor call positional.

Framed makes the already intended Newton instantiation explicit: parameter type Ici A.neck, source/target families, the subtype value neck function, and start = max A.neck N0. Its pre-existing residual bound already uses that start. The local letI-to-let spelling keeps the same completeness witness. No correction family, region, radius, phase, inverse, common threshold conclusion, or estimate is reselected.

RegionalContinuity is reviewed separately in blob 1141ce20b9f446bd82e3c71ca6f7ab68ba094a03. The original Banach theorem already supplies joint parameter/state continuity. The repair explicitly supplies the inner map and product base point to ContinuousAt.comp, avoiding inference of a fixed-parameter fibre map. It preserves the full joint Q x B conclusion and the original regional eventual equality. It adds no hypothesis and changes no domain or compiler budget.

These remain source-reviewed repairs, not compiler-confirmed declarations. The original same-C, original-threshold, supplied-gauge contract and all nine paper cases are not weakened.

## Donor-only workflow delta

The workflow is 9,679 bytes, SHA-256 0dd21ccd4aefeb0e75e15a04864e67eecfffe830e1b4f0c282b75013f579467b. A complete line comparison found exactly seven replacements: three owned cache-prefix occurrences; one donor run/integration provenance comment; artifact ID, outer SHA-256 and outer size. Every other byte is unchanged.

The donor is this task's failed-progress run 48466934332/1 at integration b195c5433b12b057ee4b87d827afe6875f69314c. I independently read its provider artifact listing:
- artifact 16364624066, lean-checkpoint-1;
- 3,659,887,345 bytes;
- SHA-256 36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7;
- unexpired at observation, associated with head 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356.

The already retained complete donor log binds the printed frozen base, integration and workflow SHA, owned contribution input, and FRESH: true. Its incremental build failed; no accepted fresh success is inferred. Static-v3 distinguishes the printed fresh flag from fresh checks not having started. The workflow continues to call the artifact failed-build progress and explicitly denies cache-based proof acceptance.

Automatic changed-root union, explicit owned contribution selection, provenance output, read-only permissions, cache qualification, outer ZIP checks, two-entry inventory, authenticated inner checksum, safe restoration and common fresh-gate flags are unchanged. No donor archive was downloaded for this review.

## Remaining acceptance work

The next producer must establish its actual checkout/workflow/base identity and actual full 110-root fresh plan; complete the strict checks; preserve all real receipts; and expose the full owned audit, including all 26 public heads, 13 definition bodies and recursive actual-origin Std3 results. Source hashes and imported cache facets must join to those actual receipts.

Validation PR #197 remains an isolated draft against the frozen baseline. This review does not authorize merging it, changing the primary action status, replacing any peer's publication approval, or treating failed progress as completed proof.
