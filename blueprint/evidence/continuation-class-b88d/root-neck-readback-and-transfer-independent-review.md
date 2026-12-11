# Independent source review: original-root neck readback and continuous complement transfer

Reviewer: build_environment. This is a source and API review, not compiler acceptance.

## Exact reviewed candidates

- OriginalRootCutNeckReadback: 998146a5b1c52bab753523490034371071af478e.
- ContinuousComplementCutReadings: 33cba87af508688fa9336fa7b0ca6f9259bd0629.

Both were fetched in full by immutable Git blob. Neither belongs to the currently executing 24-origin parent-junction manifest.

## Primary sources inspected

- OriginalRootCutLevelWindows: 9591f3a62a7d750eafa9e95cdc4a94caace88ede, fetched from the committed uncompiled draft at ac48a799019a28e56f4202bd615d7323a16beb6c.
- OriginalCoefficientCutStateGeometry: 6438421d7c30a04fc27c23ede896a7ab9f55c412, same checkpoint.
- OriginalCoefficientCutState: b90be5eec8878408a1147674c8a132bc7b6806da, same checkpoint.
- BubbleFreeClassReadout: 412cb04ffa02752e15da814a94a4f6431cd57697, fetched at executing source 08339cc922c79bb503d6c7310766b3c4ee02b303.
- SignedStripPhysicalMiddle: a81887e6499b7b37b9b1e0f01a3eefe34daa5795, same executing source.
- The existing pinned mathlib source at the restored donor was read only to check ContinuousMap.dist_le; its statement agrees with the already accepted use in BubbleFreeClassReadout.

## RootCutNeckReadback assessment

PASS for the stated conditional mathematical contract and the inspected API relationships.

The input is an existing CoefficientForestCutState with done = Finset.univ. It is not an assumption-free construction of that state. The proof uses its actual square, error, nonnegativity and exterior estimate. It never consumes the state class_eq field.

An exposed node of the full processed set must have no recorded parent: in the some(parent, point) case, the stored IsParent witness contradicts exclusion of that parent from Finset.univ. The resulting parent-none node is exactly within the scope of root_cuts_inside_original_level_windows.

If a physical point of a full transverse slice belonged to one of those root cuts, that primary theorem would give a strict distance below Rwin from the corresponding original selected level center. The hypothesis on the same x gives the opposing weak lower bound. Thus every point of the slice is outside every exposed original root cut.

The proof then applies the state's exterior inequality with z = (x, t), including t = 0 and t = 1. The target is the sup metric on C(ChordInterval, M); ContinuousMap.dist_le is used with the stored nonnegative error. originalCompactifiedSlice is literally curry at stripParameter x. signedStripPhysicalMap is literally the ContinuousMap wrapper of stripMap, and the only transverse change is the exact chordParameter projection identity on ChordInterval. The source clock remains P.subsequence (sigma n), and the level center remains a (level (Q.root j)) (R.select (sigma n)).

No new cut, endpoint, node label, map or subsequence is selected. The result is a full transverse bound outside fixed original windows, not a punctured pointwise bound. The theorem does not establish convergence on filled bodies or recover a relative class before coefficient pushforward.

## ContinuousComplementCutReadings assessment

PASS for the stated conditional mathematical contract, with one small strict-lint risk described below.

The three private lemmas use only monotonicity of the same finite ordered center list. On the left, every center lies to the right of the first; on the right, every center lies to the left of the last. In a middle gap, every finite index lies on one side of the adjacent pair. The absolute-value inequalities therefore put each indicated neck point outside every R-window. This covers the degenerate N = 0 case: there are no middle gaps but both outer estimates still have a first/last center.

For a requested positive epsilon, the proof uses the original neck estimate at epsilon/2, the error limit to get error < epsilon/2, and the exterior comparison at a common radius at least max Rext Rneck. The triangle inequality transfers each original neck estimate to the continuous complement. Body convergence is used separately at epsilon and is not inferred across a bubble puncture.

The output constructor has exactly the five fields of OriginalLongitudinalCutReading: ordered gap, body, left, right, between. The same center functions, original maps, complement maps, outer full chords and middle chords are retained. The proof introduces no class identity and no modified-map neck premise. Monotonicity and filled-body convergence remain explicit inputs to be discharged by the later actual construction.

The positivity proof named hRneck, destructured from hNeck, is unused; positivity of max Rext Rneck is obtained from hRext alone. Renaming that local proof to _hRneck is a minimal potential warning-as-error cleanup. This is a source-level lint observation, not a compiler diagnostic from the active run. No other definite unused local proof was found in these two candidates.

## Limits and next acceptance gates

These candidates and several of their root-state dependencies remain uncompiled drafts. Their source statements are consistent with the inspected primary definitions, but this review does not claim that Lean has accepted their elaboration or that the strict warning gate has passed.

The first candidate has one required public theorem. The second has one required public theorem and three private proof helpers; a future exhaustive actual-origin audit must cover those helpers as well as generated declarations.

The larger original/collared relative-class action remains Open. A final coefficient state, the relevant body convergence, exact collar/index compatibility and the final forest/class assembly must be supplied by their own constructions. No injectivity of a coefficient inclusion is inferred here.
