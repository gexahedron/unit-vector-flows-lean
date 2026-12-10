# Tenth validation candidate: bounded integration and control review

Status: PASS for source/tree/control identity only. Actual checkout, compilation, fresh-gate receipts and full audit/evidence acceptance remain pending.

## Exact commit identities

| Role | Commit | Tree | Stored parent(s) |
| --- | --- | --- | --- |
| Owned source | `d1f2f34a1bda808ded2f31bf1017f7e442c1800c` | `9d4eb77d793057b7460ea00d845bafce59babdb6` | `e6b739301de945b77a4890fe36990022ec993818` |
| Owned parent | `e6b739301de945b77a4890fe36990022ec993818` | `f10354b74227a31c0ec234baed6d6920583288df` | `463e5c55cdd734b151fee2939de610fc7743cc86` |
| Tenth validation head | `206143bd1b3f29489196de7ed6fd1befb40ff8f9` | `525a3a97965761fee93531b9a2c432d69aa2f69b` | `12be51bde217f412e10c831249555a2580cc072b` |
| Actual prospective integration for draft PR #197 | `c41f1b3bddb5087bc5145c50afadb8eab9560af4` | `525a3a97965761fee93531b9a2c432d69aa2f69b` | `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`, then `206143bd1b3f29489196de7ed6fd1befb40ff8f9` |

I fetched these commit objects and PR metadata. The integration tree is exactly the head tree; the frozen base remains d053. Current main's unrelated 5248247e blueprint update is not silently substituted into this producer. This review is not a claim about a future primary-PR merge into a different main tree.

## Complete changed-tree comparison

Against the reviewed ninth tree `aad361d020f63bedf32829205931e3dfae9bf69a`, seven changed nonrecursive tree pairs, all complete and nontruncated, expose exactly two leaves:

- `JainFirst/Unconditional/ContinuationNativeContinuity/CoherentAdapter.lean`: `e6dd19e5776002679ee74f99c03f7a091799276a` becomes `10bbef4402130f792475cb6dfcd572984fad136f`.
- Added `docs/validation/continuation-native-continuity-440d/frozen-validation-static-inputs-v9.json`: `26452983efd3d475c43ca2f9964cf03dc2d2c648`.

Four changed tree pairs for the owned commit against its actual parent expose exactly the same one source replacement. The old native namespace tree is the previously reviewed `a0ebe392b1846d37d679eb40388df1fc8a952e76`; the new namespace tree `276c6734a97699e737f483e1bd6fd8959b38b95f` is equal in owned source and validation. Previous static manifests remain untouched.

This complete changed-tree walk is independent of capped compare output. No unchanged 109 source bodies were downloaded or rehashed. Their immutable Git identities, and all 109 static source hashes, are unchanged through the exact reviewed parent delta.

## Source repair

Candidate `10bbef4402130f792475cb6dfcd572984fad136f` is 11,895 UTF-8 bytes, SHA-256 `5bf0f8c573ab5b35e267bdf0ef19f7d752ff2127099899c240bcf24b975edfe1`. It inserts exactly the 19 ASCII bytes `Function.comp_def, ` in one existing proof simplification list. Whole-file replacement equality and all three public statement texts were independently verified.

The independent source/actual-diagnostic review is `338d20da87b039afbc8533fa9ad82f84fa6015a5`, 2,918 bytes, SHA-256 `9da4a7b2846552eb054ade2fe447700bc6a69b1b0d478d8e287e45a71b68ed13`. It explains the exact residual composition, its same-gauge/same-state reduction, and the unchanged public contract. There is no new declaration, assumption, frame, state, gauge, phase, threshold, regional set, import, option or audit head.

## Static v9 reconciliation

Static v9 is `26452983efd3d475c43ca2f9964cf03dc2d2c648`, 64,029 UTF-8 bytes, SHA-256 `e3d5ed7081894ce87ddc66fd14fc1a2de764949d23f024acd7cccc08592c9247`.

The recursive v8-to-v9 JSON comparison shows only the tenth-candidate status, owned source commit, the nine owned source-commit labels, the single CoherentAdapter Git/SHA binding in both source maps, and the consolidated repair history. The earlier 040 and 463 source versions remain explicitly recorded.

All nine source-commit labels now name d1f2f34a and were checked against the actual owned namespace entries. Every source binding agrees with the parallel SHA map. The 110 source-key set, ordered expected roots, nine owned roots, singleton NativeContinuity.Audit, all peer sources/overrides, original owned source 1045, frozen baseline, compiler/configuration identity, workflow and donor fields compare unchanged.

## Controls and acceptance boundary

Because no other tree leaf changed, the active workflow, contribution manifest, common controller/gate, locks, toolchain, policy, blueprint, paper and imported project-source bytes remain unchanged in this validation tree. The relevant existing pins remain:

- Workflow `376b099d444a2f1beb703ad346ab1785713a246c`, SHA-256 `0dd21ccd4aefeb0e75e15a04864e67eecfffe830e1b4f0c282b75013f579467b`.
- Controller `e54aab6a61d786c96d0ea94301f92240e4296ae5`; gate `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`.
- Manifest `c477bcac1ae4345dc10b6b3d759b1860c91b0a91`; owned Audit `966e32d2a22a747ec5b4f4ecb50114cbb088b780`.
- Peer coherent source `534daa4cb0c2d53408b2973c7d3ee602b949f187`.
- Failed-progress donor run `48466934332/1`, artifact `16364624066`, size 3,659,887,345 bytes, SHA-256 `36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7`. Its failure/progress status remains explicit.

The earlier complete source/import-union review and ninth bounded review `8aecaf306ec06e1f647518a30e70d2f18208e14f` remain applicable through this exact proof-only delta. No check scope was reduced and no heartbeat, common gate, dependency-source acceptance or publication rule changed. The original action remains unpromoted; pending blueprint preparation is separate.

No actual runtime count, audit fingerprint, successful compiler result, imported-facet qualification or accepted evidence is inferred from these source identities.
