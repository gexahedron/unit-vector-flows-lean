# PR #151 selected-packet interface review

## Verdict and exact source scope

The current selector and the native interior theorem have compatible supplied-data interfaces. They can use one original local packet, one positive weight and the same retained base products. No mathematical mismatch requiring a new parameter or a weight shrink was found. This is a source review: no end-to-end adapter was compiled and neither action is accepted by this record.

The reviewed peer head is [`009b187588277aebeb3321600e0ffb45f894e48b`](https://github.com/gexahedron/unit-vector-flows-lean/pull/151), still Open, draft and unmerged at the observation. Its implementation is `JainFirst/Pairwise/NativeTrineCompactnessSelection.lean`, SHA256 `a46def462682c9a36fc2ffe187aabfe8ae2cdedea194d2136f9a3a4600cfcbc7`. The new commit after `d568ee04` adds failed-run evidence only.

Our reviewed checkout is `951b8b282af885eef7bdf82bb34a468e23ed4c75`. `Selected.lean` has SHA256 `5766ef495460f1cc867d6d3ff1b7b6d9780abf505a051e829a3069c0c055c16b`. The shared conservation, retained-product and all-strip-regularity sources were read at the peer head and are byte-identical to our versions; their exact hashes are in the companion JSON.

## One local selection, then one ordinary member

`selectedWeightOrder_with_originalPacket_and_trineCompactness` does **not** choose an ordinary member `P`. It chooses `F`, `aL`, `rate`, the positive original weight `δ`, the local index system `S`, and the packet's `gap`, `hAcc` and `hOff` once. The proof intersects the three datum-independent caps before its sole original-packet selector call.

Its compactness consumers concern `(F.data aL, δ)`. Its ordinary-stage weight, base nondegeneracy, realized base regularity and exact shared-product index attachment are universal in `P : OrdinaryStageFamily G φ axes F aL`. They are therefore available for the very member subsequently supplied by existing `mixedRegularityAll`, which fixes `F`, `aL` and `δ`, uses the returned universal weight field and chooses a regular member of that same family.

The valid order is: retain the joint local packet; choose the ordinary member once in that fixed family; instantiate the universal fields at that member; bind its named base products; then retain those choices throughout the downstream argument. No compactness conclusion or base chart in the selector was first attached to another `P`. This does not authorize rerunning ordinary-member selection after downstream charts have been retained, nor does it identify strips or charts belonging to a different earlier member. The `mixedRegularityAllOrder` wrapper must not be invoked afresh here, because it runs its own weight selector.

## Exact fields consumed by Selected

| Interior input | Matching selected data |
| --- | --- |
| `hPacket` | The full returned `OriginalLocalPacket`, at the same `F`, `aL`, `rate` and `δ`. Different proof terms for local positivity and the upper bound by π are proof-irrelevant. |
| `hw` | The selector's universal `StageWeight` field evaluated at the retained `P`. |
| `hRegular` | `mixedRegularityAll` at those fixed data, evaluated at that same retained member and `hw`. This is the existing ordinary regularity step. |
| `hCap`, `hδcap` | The **inner** existential `baseCap`, its `BaseModelWeightCap` and `δ < baseCap`. The outer `cap` has type `HeightWeightCap` and is not this input. |
| `Qbase` | `fun i o u => retainedBaseProductChoice G φ F aL P hAcc hOff i o u`, using the peer-returned witnesses. |
| Sibling index laws | Retain the same returned `S`. `Selected` uses the actual full derivative indices and requests no replacement local index system. |

The peer's final base-index equality names exactly that application of `retainedBaseProductChoice`, including its own chart and center. `Selected` accepts `Qbase` as an input and does not choose new products. Reusing the identical named application retains the same `Classical.choice` value; using a fresh witness from the weaker bare chart-existence clause would not establish this identification.

The reviewed sources do not contain a compiled adapter that destructs the new joint selector, applies fixed-family regularity and instantiates `Selected`. That composition remains explicit integration work after the peer theorem is available. This review identifies no new analytic premise for it and does not treat the source-level substitution as executed evidence.

## Proposed full retained-selection conditional premise

One common initial ordinary packet is supplied at the fixed graph, generic axes and local parameter: the same F, aL, rate and original positive delta meet the original height/base bounds and all three datum-independent local-S compactness caps, retain the full OriginalLocalPacket, local index system S, selected-chain, critical concentration-alternative and relative-chain conclusions, and retain the universal ordinary-stage/base conclusions with the same gap, hAcc and hOff. Choose the ordinary member P once within that fixed F/aL/delta family using the existing all-strip regularity result; retain its StageWeight and AllStripsRegular witnesses and the exact products Qbase i o u = retainedBaseProductChoice G phi F aL P hAcc hOff i o u. All downstream consumers use this same P, S, F, aL, delta, retained products and original source charts. No later datum/weight/member reselection or new base-chart choice is included in this premise.

This wording records the original selected-family application. It does not add a new unproved analytic assumption to the universal supplied-data interior theorem. Once our own full fresh compiler evidence and exhaustive audit are independently accepted, the action can be Conditional while `ordinary-low-dimensional-compactification--trine-compactness-selection` remains Open. All seven original dependency arrows stay in order. Both actions remain Open at this review; no status or mathematical source was edited.

## Latest-main compatibility

The change `670a6323` → `130a4866` touches only `blueprint/coordination.md`. Main then advanced to `14389c1bebb71335e2ad8bbecb51409c475c9fc8` by merging PR #157's continuation physical-jets work: 268 further changed paths, including 25 newly added `ContinuationJets` Lean sources and its peer catalogue/evidence/rendered-blueprint changes.

All 25 Lean paths are disjoint from the pinned 3,446-module implementation-plus-audit source membership map (`qualification.json` SHA256 `00a3c63cbf1214b18772705fd6f386a8df453e11f45b4079bd197436cfa5ae83`). No reviewed interface source, common layout policy, frozen layout source or mathematical-reference file changed. In both milestones and the atomic catalogue, our target and each of its seven prerequisite whole records are identical between `670a6323` and `14389c1b`; the selector remains Open.

This membership check does not relabel the pending proof producer as a build of the latest main. Publication must retain the peer's complete new catalogue/evidence/HTML/SVG changes and run the existing preservation gate against the current integration baseline. Independent review of the final actual receipt remains pending.
