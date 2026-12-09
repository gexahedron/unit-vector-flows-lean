# Draft interface note for the moving H section owner

This is the detailed local interface analysis. The parent published a concise summary in [issue #170, comment 7564566455](https://github.com/gexahedron/unit-vector-flows-lean/issues/170#issuecomment-7564566455). The detailed text below was not posted verbatim, and no new claim was made. Both lanes still require their own compiler and evidence acceptance.

## Current owner and scope

The live claim is [issue #170](https://github.com/gexahedron/unit-vector-flows-lean/issues/170), session `0d075`, branch `codex/paper-gap-20261209-0d075`, with source checkpoint [PR #173](https://github.com/gexahedron/unit-vector-flows-lean/pull/173) at `7bc586aa128560a5dcd8460be26239c3a97d07fb`. Its two comments retain the original moving relative family and identify completed-zero smooth recovery and native local-atlas coverage as remaining parameter-section obligations. The older releases of PRs #77 and #92 in main's coordination file do not supersede this live claim. This was checked on 9 December 2026.

Our [issue #167](https://github.com/gexahedron/unit-vector-flows-lean/issues/167) / [PR #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) owns the identical fixed-state derivative's geometric index. We have not claimed the section producer, zero recovery, or atlas coverage.

## Exact shared-tube interface

Our [FiniteHJointSection.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/codex/jain-1d3d-actual-index/JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHJointSection.lean) supplies:

- `finiteH_jointReference_eq_of_samePhysicalSection`: if the original joint section and the physical frozen section use the **same** completed tube `S`, their smooth-core residual readbacks imply equality throughout `S.region`, hence equality of their literal state derivatives at zero.
- `finiteH_jointState_and_geometricIndex_of_samePacket`: that equality transfers the frozen normalized analytic packet and Fredholmness to the original joint state derivative. The actual state-plus-real-neck derivative of this same section has index equal to the frozen state index plus one, with the Hilbert pair held fixed for this last statement.

The interface retains the original `translatedData Kplus Kminus bplus bminus T c`, `u`, weight `δ`, full chord paths, trace planes, tube, state source, Lp target, and original radius. It takes joint `G/F` smoothness on the full parameter product, background-domain membership, and the actual principal/zeroth readbacks on `movingNeckNeighborhood T`. It also takes the frozen section's smoothness on `S.region` and actual framed weighted residual on `S.core`, both retained by [FiniteHSelectedLocalChart.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/codex/jain-1d3d-actual-index/JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHSelectedLocalChart.lean). The original-packet frozen result covers every individual `T ≥ 0`, including zero.

The new peer theorem [`moving_coefficients_of_retained_readout`](https://github.com/gexahedron/unit-vector-flows-lean/blob/7bc586aa128560a5dcd8460be26239c3a97d07fb/JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean) already returns exactly the required joint `G/F` interface for a supplied `S`, preserving its whole radius. Choosing `S` once and retaining these witnesses permits direct composition with our adapter. The peer's separately constructed existential reference chart is not automatically definitionally equal to our separately constructed chart; neither a zero-set homeomorphism nor existence of both charts establishes such equality.

## Clock feature to preserve

The frozen physical readout uses the bounded source clock at `T + 1`. The maintained full unit neck-neighborhood readout uses `|T| + 2`, while the joint section's spatial cutoff is `|T| + 3`. Even for `T ≥ 0`, the first two clock bounds differ. A shared-tube assembly should retain or add the larger finite source-clock feature and its first jet, with a valid background domain and native readback on the **same** `S` and full radius. Merely rewriting `T + 1` as `|T| + 2` would be false. This is a readout interface requirement for the peer's section construction, not an asserted obstruction or an additional index hypothesis.

The maintained reference is [`relativePhysicalReadout_eq_tube`](https://github.com/gexahedron/unit-vector-flows-lean/blob/670a6323/JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReadout.lean); the original joint-section derivative is [`moving_section_realizes` / `moving_stateDerivative_native`](https://github.com/gexahedron/unit-vector-flows-lean/blob/670a6323/JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean).

No separate H Sard–Smale selector is needed to apply this fixed-state index implication at an already supplied original parameter. Constructing the genuine joint section and completed-zero/native-atlas correspondence remains in #170; original relative-family and global regularity actions retain their separate owners and prerequisites. The sources cited here are not a claim that either current draft PR has passed its required fresh-root audit.
