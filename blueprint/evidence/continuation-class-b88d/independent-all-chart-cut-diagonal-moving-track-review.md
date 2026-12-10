# Independent review: all-chart slow cuts and moving-track support shrinking

## Exact source bindings

- OriginalCutDiagonalAllCharts.lean: a079246c50c5e80bd49be2811db2744e15b8855f.
- ActualParentCutShrinking.lean: original 9f037cc94c839f863e839e463517fcb821e96e40; generalized 4df86ca81bf0fed74d2bb00b1572cd5c8506e811.
- Supporting original path geometry: OriginalForestAntichainFootprintSeparation.lean 9210f03b08baa0ae31e3a31013da58ff6da29c42.
- Supporting strict diagonal: ActualForestSlowRadiusDiagonal.lean e4133b662cfabf8a168e236d95b39e6bdef6870e.

This is an independent source and mathematical contract review, not compiler acceptance. These isolated drafts do not alter the frozen fifteen-module scope.

## All-chart diagonal

The single public result retains the same original forest, its node, signed scales, centres, and original moving boundary tracks. The finite tag set includes one absolute physical scale, every possible actual parent ratio, and every original path-incomparable chart ratio. The supplied cut certificate at each fixed accuracy is retained exactly on the returned strict selector.

The absolute scale tends to zero by the actual node-anchor premise. The parent ratio comes from the same forest.parent_site record, with absolute values applied to its signed scale-ratio limit. For each path-incomparable chart, the exact nearest-row theorem supplies distance / max(abs scales) tending to infinity. Composing with inversion gives max(abs scales) / distance tending to zero. The expression is valid also at exceptional zero denominators; the limit at infinity supplies the eventual nondegeneracy needed by subsequent geometric consumers, and no division inference is used pointwise here.

The accepted generic finite weighted diagonal then supplies all three quantitative conclusions simultaneously. Its radii may be arbitrary and unbounded as functions of requested accuracy; no monotonicity or positivity is required for this weighted-limit theorem. Positivity or growth requirements of a chosen surgery radius belong in the retained certificate or its chosen radius profile. All old schedule limits persist under later strict refinement. The output controls every original incomparable chart, not only the current frontier. There is no separation, modified-map PDE, image-control, or class-conservation premise.

This is precisely the stronger schedule needed because a finite-frontier patched map differs from the original map on incomparable frontier cuts as well as direct-child cuts. It does not by itself prove local parent readback; that consumer must still show compact parent tests avoid both kinds of supports.

## Moving-track shrinking generalization

A mechanical line comparison found exactly two changed lines, at source lines 72 and 73: the constant original labels lo, hi are replaced by arbitrary original lower, upper : CI → Set M in the original ContinuationStrip variable. Every theorem declaration after the section header, proof body, and axiom guard is byte-identical. Both source files have the same line count.

The purely geometric first theorem has no original-strip dependency. The second uses only the unchanged matched forest's actual parent_site normalized-centre limit, the original scale_nonzero field, and the explicit support-width limit. It does not use constant original boundary labels. Thus the generalized header is faithful and enables the intended moving-original-track application. Frozen payload labels or later fixed-pair class data are not changed or inferred by this geometric generalization.

## Verdict

Both source changes pass this bounded mathematical and exact-contract review. Compilation and actual-origin axiom verification remain separate gates. Neither result closes the full continuation level-class action.
