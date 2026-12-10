# Same-witness component index and kernel-rank integration

Source-only review of the existing production interfaces at `823065e09d10b0251c770b0f399ce9424fd15f50`. The ordinary directional, base-rank, retained moving index, chart coefficient, local index-zero regularity, and continuation-class consumer files inspected here are byte-identical at `d9f78364c73ef0cad30deb0d00dab165621400d4`. No new Lean statement, compiler run, or mathematical acceptance is supplied by this review.

## The full preglue index is not an input

`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts` works with the actual supplied operator, local operators, cuts, patches, inverses, phase, and column. Its kernel hypotheses are finite dimensionality of each component kernel, rank at most one for the distinguished ordinary component, and rank zero for every other component. The full operator's Fredholmness, index, kernel rank, and slice injectivity are not assumptions.

The reverse source-cut estimate constructs a linear injection from the actual full kernel into the product of component kernels. In the proof, each cut is corrected by subtracting the local right inverse applied to its local derivative. The exact source partition and weighted reverse-commutator budget below one prove injectivity. The finite product then yields the full kernel-rank bound. The separate forward defect budget supplies a right inverse, and the approximate physical column/phase argument proves the exact original phase-slice inverse and rank one.

The application must retain both the numeric rank bound and finite-dimensional kernel evidence. In Lean, a small `finrank` alone does not exclude an infinite-dimensional kernel. The component Fredholm results supply `.finite_ker`.

## Continuation component: exact index-zero attachment

For the original regularity witness, set
`D_x := fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x`.
`NativeRegularAt` retains the very same `C,x,c,δ`, the complete represented map, core/state-domain membership, the equation, Fredholmness and surjectivity of `D_x`, and
`D_x.index = C.stateLinearization.index`.
It does not assert that either index is zero.

If the genuine index-zero component supplies `D_x.index = 0`, or the same retained centre supplies `C.stateLinearization.index = 0`, the remaining kernel step is already generic. Install the finite-dimensional kernel from `D_x.IsFredholm.finite_ker`; use `ContinuousLinearMap.finrank_ker_eq_iff_index_eq` with the retained surjectivity to obtain kernel rank zero. `Submodule.finrank_eq_zero`, `LinearMap.ker_eq_bot`, and `ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective` then give invertibility of that same operator. The existing `HamiltonianImageContinuationLocalRegularity` proof demonstrates the equivalent `index_of_surjective` calculation on its own fixed-parameter derivative.

This is a same-witness algebraic consequence, not a reason to rerun parameter selection or select a new chart. A numerical index assigned to some independently chosen model does not supply the required equality without actual derivative/index transport.

The existing moving geometric index API `retainedMovingK_stateIndex_of_originalPacketWeight` already keeps the given tube, coefficient record and literal operator `L` at the original packet weight. It derives end spectra/jets and compares `L.index` with the corresponding normalized constant-principal model. Its remaining physical tube, frame, trace, and Lagrangian identifications are explicit premises, and its conclusion is an index equality, not a universal value zero. Specializing its coefficient record to `C.coefficients` still requires the hypotheses for that very `C.tube`, plus the actual grading/index-zero argument for that model.

The existing `HasRetainedIndexOneWitness` in the continuation-class consumer is a useful retention pattern: it places the numerical index equation in the same existential tuple as the original `C,x` and every regularity clause. It does not prove index zero and should not be relabelled as such.

## Ordinary component: the exact weight and symbol already have an index transport

`JainFirst.Native.StripAnalysis.directional_index_eq_growing_of_full_slope_interval` uses one original trace field `P`, one symbol `M`, and the original nonnegative `δ`. Its hypotheses are the longitudinal identity `M z (0,v,0)=v` almost everywhere and, for every signed slope `|a|≤δ`, Fredholmness and an actual continuous right inverse of
`stripJetOperator 0 P 4 (stripDirectionalSymbol M a)`.
It concludes equality with the index of `stripJetOperator δ P 4 M`. The zero-weight model is internal to the proved gauge/index comparison. The retained physical weight is not replaced.

`JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.sectionDirectional_finrank_ker_le_of_growing` takes a specific original `CompletedPhysicalSection C`, surjectivity and kernel rank at most one of `C.linearization`, and the complete signed-slope hypothesis for `C.planes` and `sectionCoefficient C`. It proves the literal identity between `C.linearization` and its growing weighted jet operator, derives the longitudinal identity, and transports rank to the signed model. It neither reselects `C` nor assumes a translation preserves the growing norm.

Several production wrappers already derive these hypotheses for the canonical retained exterior data:

- `baseExterior_ker_finrank_le_one` accepts any supplied original `CompletedPhysicalSection C` at the packet weight. From the original packet, original Hamiltonian equality, and nonstationary isolated native quotient point, it constructs an injection into the single moving factor's kernel. The conclusion is for the supplied `C`.
- `proper_exterior_directional_ker_finrank_le_one` supplies onto/index-one data and full signed-slope Fredholm/right-inverse evidence for the exact `Mo.left` and `Mo.right` in `ExteriorModels (retainedFrames ... u v)`.
- `base_exterior_directional_ker_finrank_le_one` supplies the base analogues from the original packet and base weight cap.
- `exterior_directional_ker_finrank_le_one` combines the base and proper cases, retaining slopes `-δ` and `+δ`, the original component strips, frames, and isolated quotient points.

The common transport alone does not supply its full-interval Fredholm/right-inverse premise, onto/rank data, or a relation to an arbitrary weak selected chart. The concrete exterior wrappers provide those inputs in their stated retained-frame setting. Reusing them for another supplied ordinary chart requires the actual same-chart/frame/tail identification or a proved continuous-linear conjugacy.

## Minimal remaining integration data

The component-cut consumer needs an actual index-zero continuation derivative in the retained witness, the actual rank-at-most-one ordinary directional derivative at the original weight, their finite kernels and right inverses, and actual source/target cut and patch maps with both partitions and small commutators. The geometric data for those maps must refer to those same component operators. Existing coefficient bounds on a different selected chart are not a substitute.

For a weak already-selected `NativeRegularAt` witness, the missing finite readout geometry cannot be attached merely by choosing another chart of the same physical map. Prospective property-preserving selection can retain the needed geometry together with its original `C,x`; an existing fixed witness instead needs an equality or genuine analytic transport. Geometry retention alone also does not manufacture a numerical index-zero assertion.

The independently reviewed growing-overlap and residual-aware coefficient candidates address parts of the analytic cut/commutator attachment. They do not by themselves provide the complete trace-preserving cut maps, a same-witness numerical component index, or an accepted full inverse. No off-centre preglue residual-zero hypothesis is required or justified by this index argument.

## Exact inspected production sources

These are source-inspection pins, not new compiler receipts.

| Repository path | SHA256 |
| --- | --- |
| [JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Splice.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Splice.lean) | `fd4d1c3301fa0464927ddbbb532e131e3530f64cb39cbd04177bfef0c4ae23ef` |
| [JainFirst/Unconditional/ContinuationBreakingSlicedInverse/TwoPatch.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/TwoPatch.lean) | `c7881fe27ec739ad4e6747abb76f535e2daaf5dbb2f02b82623be54dc1ec2b2a` |
| [JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean) | `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507` |
| [JainFirst/Native/StripAnalysis/StripDirectionalRetainedIndex.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Native/StripAnalysis/StripDirectionalRetainedIndex.lean) | `eda1d108ce5a7cf1883dda14ab7039627e0269ae053517b88616e0a8700e6f9c` |
| [JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon.lean) | `5f553585edd644fd4c07bcbbb371b538068567c2372f6ca93580974ebfdbbcc8` |
| [JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseBaseRank.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseBaseRank.lean) | `e615a12573df9b408b548f1bb68e9fa531837f158b49a35adb8b20ee82fffb08` |
| [JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankProper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankProper.lean) | `1fe908c0d89e9d6862af59fa24b73fdbd60b9a5ac4f4be580b0491d8e14dac1a` |
| [JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankEmpty.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankEmpty.lean) | `63b2508513a495f5ed047075f8c34125d2420638579a06f18b56fc098ed6178a` |
| [JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRank.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRank.lean) | `bfe5ac1144d4d3e9b6a2ff7ab10e27bc526a2735d0ec5e22f1889b70ce14e101` |
| [JainFirst/Unconditional/ContinuationActualIndex/RetainedMovingKOriginalPacketIndex.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationActualIndex/RetainedMovingKOriginalPacketIndex.lean) | `eef4159b47a44b0dc7b7b62c5c2945863b6745261b5d8f84a68196f0c8001fdd` |
| [JainFirst/Pairwise/HamiltonianImageContinuationLocalRegularity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/HamiltonianImageContinuationLocalRegularity.lean) | `b025e0ab45b7ac0961dd00d2c633a9a6b3e54717e26856ce8b864816db67ce52` |
| [JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean) | `50bb5ac4ccb4570918a81152b3410f99643ab5996b754db99f3db44e218652e2` |
