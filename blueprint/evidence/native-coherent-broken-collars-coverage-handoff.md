# Read-only handoff: coverage of the retained coherent broken-strip collars

**Scope and evidence.** This is a source-based handoff for a possible future `collar-coverage` lane. It introduces no theorem, action claim, metadata change, or compiler-acceptance claim. The inspected pins are main **`8c0d7307eceeec9cc56f1397a111a7062981c35d`** and proof **`e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f`**. The principal source interfaces described below are identical at those pins. The existing collar contribution remains a separate action with its own acceptance gates.

## Recommended analytic route

For an arbitrary sequence approaching a designated broken pair, construct coordinates in the **original spliced weighted source**, after adjusting translation and neck with the **retained physical phases**, and prove that their continuous coordinate values are small. An existing a priori estimate can then place those coordinates inside the original correction's uniqueness ball.

This separates weighted-source **membership** from weighted-norm **smallness**. Direct smallness in the growing weighted Sobolev norm need not be an additional input. All steps must retain the selected ordinary/trine correction families, original datum, positive weight, full chords, representatives, tubes, frames, phase tests, offsets and caps. Only neck thresholds may be increased.

## Five exact declaration anchors

1. **`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.unique_in_range`.** For the supplied original trine family, broken member and permitted neck, this accepts a state in its original radius ball, the range of its actual inverse, and a zero of its original completed offset section. It concludes equality with that family's exact correction. The same record identifies inverse range with the retained two-phase slice. [Source](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Unconditional/TrineCoherentCorrections/Interfaces.lean).

2. **`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_unique`.** This is the ordinary counterpart on the complete original carrier, including the base stage. A state in the original weighted source, correction ball and actual inverse range, solving the original restored equation, equals `K.family.correction`. The general-family projection used by the collars is literal, so this identifies the same selected ordinary recovery. [Source](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Unconditional/StageCoherentCorrections/Interfaces.lean).

3. **`JainFirst.Unconditional.Polygon.Close.exists_spatialOffsetSection_zero_unique_of_value_le`.** For the same tube, coefficients, offset and right inverse, a zero `y` already in the weighted source, tube region and inverse range satisfies `‖y‖ ≤ 2 A ‖e‖` when `4 A K ‖fullBoundedValue y‖ ≤ 1`. The theorem also gives uniqueness. Its hypotheses include the actual inverse bound, value-map bound, fibre coefficient Lipschitz bounds, ball containment, Newton smallness and offset-defect bound. These require uniform specialization to the retained family; that attachment is not automatic. [Source](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean).

4. **`JainFirst.Native.StripAnalysis.exists_stripW1p_of_coordinateJet_bound`.** Given an actual smooth coordinate field, its original moving boundary traces, weighted ambient-jet integrability and a pointwise jet estimate, this constructs a state in precisely `StripW1p δ planes p`, with its literal a.e. jet representative and quantitative norm bound. It is reusable for ordinary and trine sources. It does not construct the inverse coordinate field, prove its trace conditions, or establish convergence. [Source](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Native/StripAnalysis/CoordinateJetControl.lean).

5. **`JainFirst.Unconditional.Gluing.SliceCloseness`.** This formulates the missing strip-level input. Every broken-convergent sequence, positive value tolerance and neck lower bound must eventually admit a larger neck, translation and original weighted state: in the tube region and both phase kernels, with small continuous values, solving the exact section and reproducing the original strip map after translation. It is a definition, not an established original-family realization theorem. [Source](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean).

## Actual slice and tube compatibility

The retained trine phase interface supplies both physical-phase pullback identities for every state in the original packet's tube region. The ordinary all-stage interface supplies the corresponding identities in each member's restored original chart, including the empty stage. After both physical phases vanish, these identities place the recovered state in the retained common kernel. The coherent inverse-range equalities then put it in the **same inverse's range**, using the existing tests, charts, alignments and source planes. See the [trine pullbacks](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlices.lean) and [ordinary pullbacks](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesAllStages.lean).

The specialized trine spatial-tube reconstruction result assumes a canonical tube around one compact map. The retained gluing packet instead carries the literal **chord-flow-spliced tube**. Do not silently identify them. The generic completion theorem above avoids this identification, but still requires coordinates and trace estimates in the actual retained spliced tube. [Original packet](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Pairwise/TrineHeightGluingNonlinearTube.lean).

## Same-inverse absorption into the original ball

Keep `Q` exactly equal to the selected family's inverse. Use the original coefficients and offset, and choose an auxiliary radius `0 < r ≤ r_C`, where `r_C` is the retained family's uniqueness radius. Establish ball containment and uniform inverse, coefficient and value bounds, then choose `r` to satisfy the theorem's Newton smallness inequality. Increase only the common lower neck threshold until `A ‖e_R‖ ≤ r/2`.

For an arbitrary reconstructed state `y`, original tube membership, phase normalization, the original equation and `4 A K ‖fullBoundedValue y‖ ≤ 1` then imply

```text
‖y‖ ≤ 2 A ‖e_R‖ ≤ r ≤ r_C.
```

Apply the original family's ball-and-range uniqueness directly to `y`. This yields `y = C_R`. The auxiliary witness from the a priori theorem need not become a new selected correction family. Independently selected zeros are not identified without the actual uniqueness hypotheses.

## Two missing bridges

**Native convergence to strip coordinates.** `FullConverges` uses full building representatives and holomorphic rescalings. The existing unary assembly still takes the native-to-strip convergence dictionary as an input. It does not supply that implication for these collars. [Assembly boundary](https://github.com/gexahedron/unit-vector-flows-lean/blob/e3dd7d3dbfd24f679984d359c2e74bfb7c885b6f/JainFirst/Unconditional/Gluing/M1Reduction.lean).

**Sliced physical closeness for the retained family.** After fixing translation and neck with the original phases, construct coordinates in the actual weighted completion, retain both boundary traces, prove the exact section equation, and control continuous values over the whole neck and tails. Componentwise convergence on compact sets does not itself supply this conclusion. The inverse-ball bound should follow from the absorption estimate above.

The source explicitly records withdrawal of an earlier unsliced weighted-smallness target: the factor `exp (δ |s|)` amplifies component error near `s = ±R`. This supports the value-and-membership route; it is not permission to assume a stronger consequence of qualitative convergence. The new bridge remains work to prove.

## Ownership and scope checks

A literal occurrence search of the named `SliceCloseness` API in all `JainFirst` Lean sources at both inspected pins found only its definition/documentation and the generic coverage file, where it is an explicit premise. That search found no producer of this named predicate for original/spliced families. It does **not** establish that no equivalent result exists under another API.

Historical source comments assign this estimate to **`gate2-close`**. Current coordination at the inspected main pin has no exact mention of that historical owner or predicate. The cited `research/agents/gate4/INTERFACE.md` is not tracked at either pin. A new chat should recover that historical interface/owner context and refresh current claims before starting.

This handoff concerns broken-strip `collar-coverage`. Disc coverage, collar-parameter equivalence with full native convergence, polygon Sobolev/frame realizations, overlap coherence and complete `NativeEndGluingAcceptance` remain separate. No compiler acceptance or completion of those actions is asserted.
