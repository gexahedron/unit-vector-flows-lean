# The state index of the selected continuation members

[Source da76f01b5](https://github.com/gexahedron/unit-vector-flows-lean/commit/da76f01b5bf526513a2cb30f84a4c4002ed7f407) in [PR #345](https://github.com/gexahedron/unit-vector-flows-lean/pull/345) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#continuation-maps--actual-index-attachment) `continuation-maps--actual-index-attachment`.

## What the proof uses

Section 3, equation `eq:relative-index-area`, compares the indices of two strips with the same full ordered ends. The geometric integer is the Maslov index on the closed difference of their classes. An individual open square has no chosen absolute Maslov number. The state derivative holds the family parameter fixed. The variation of this parameter contributes no dimension to that derivative.

[PaperIndexed](../../../JainFirst/Unconditional/ContinuationActualIndex/PaperIndexed.lean) treats every constructor of the original [paper list](../../../JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean). Fix the graph, all brane and chord data, the admissible families and the common positive weight before the countable intersection. The theorem `exists_oneParameter_for_paperContinuations_indexed_mem_ball` yields both original regularity and the retained index certificate in the same prescribed open ball at a single parameter. Its proof projects the original conclusion from this stronger selection. The coefficient field and characters are unchanged throughout, since the state and Maslov calculations precede coefficient evaluation.

## Fixed boundary

The eight cases are the ordinary stages, the compact physical and final trace ends, the two directions of the ordinary and incoming comparison, the selected compact pair and both selected incoming directions. The original ends may be nonconstant. The two sides may come from different Lagrangian embeddings. Validity, the tangent images and the support identifications are those of these branes, including the actual final-time image. The ambient dart set is nonempty because the packet retains its distinguished edge.

[CompactChartIndex](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactChartIndex.lean) starts at the completed native chart. At each end its transported gauge reads the differential of the original chord flow at every time. Basing this gauge at time zero allows a smooth interpolation over the square. The proof transfers the signed spectral tests on the whole weight interval and the asymptotic projector bounds for the transformed planes. The resulting zero-weight index equals the original completed state index. The end flow identities make a single unitary comparison work at both sides of each common chord.

[CompactAligned](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactAligned.lean) relates the two measured indices to a degree with a common reading of both end faces. First align the symplectic frames. The pulled-back complex structures agree on each full end, so the two deformations to complex frames agree there as well. This preserves the comparison degree. [CompactWinding](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactWinding.lean) evaluates that degree with the determinant rays of the original branes on the given signed square difference.

In [CompactActualStates](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactActualStates.lean), `state_index` produces a witness whose index is that of the actual partial derivative at the represented zero. The retained chart keeps the Fredholm index constant on its domain. The radial path in the same chart preserves its full sides and signed square class. Thus `state_index_difference` applies to any two such witnesses with the same ordered chord paths, even at separate parameters. Both sides of the resulting equation refer to the represented maps themselves.

## Moving boundary

[RetainedKNativeRegularIndex](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKNativeRegularIndex.lean) uses the original weight, selected spectra and frame data of each retained moving chart. The physical comparison uses the lower graph collar and the upper trace product. Its radial homotopy keeps the clock and original paths. The index comparison therefore evaluates the actual collared difference.

[RetainedKCapped](../../../JainFirst/Unconditional/ContinuationActualIndex/RetainedKCapped.lean) chooses the end charts before varying the two parameters. For the two given strips it retains their sewn caps and a common threshold before taking any represented states in the retained charts. For every two independent cuts above that threshold, `selectedContinuation_stateIndex_cappedMaslov` identifies the same derivative index difference with the original geometric evaluation. This uses the geometric certificate retained by the moving case of the paper selector. The separate comparison homotopy action is independent of this selection.

## Provenance and scope

The moving proof continues [the earlier work in #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) from `62078c2465040950d86876bb9da27bb90f6c407e`, with the original selected end jets, explicit endpoints and the common selection checked together here. Its [earlier replay](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48435623968/attempts/1) stopped in the moving index implementation and left a [dependency checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48435623968/artifacts/16370686998). The first three compact interpolation helpers build on the end gauge work at `9d30435353379c10e87940f4271bcb37b4083947`. All owned modules have been checked again in this contribution. Fixed-index energy bounds, matched chains and compactness remain separate applications.

## Verification

Native run `1797096571068480000` checked 60 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKIndexAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 2732 declarations, including 2076 private ones, and checks 186 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49004061188, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49004061188/attempts/1) was queued at the time of review. The evidence here uses the completed native checks of this exact source.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/continuation-k-index-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
