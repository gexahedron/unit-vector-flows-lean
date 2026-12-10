# Independent review: ready-parent cut separation

Source: JainFirst/Unconditional/ContinuationLevelClass/OriginalReadyParentCutSeparation.lean.
Reviewed blob:4e9232af4af1bfb51bf017845ec15f7fd3c2ee15.
Public heads: distant_fixed_growing_closed_balls_disjoint and original_ready_parent_cut_disjoint_from_other_frontier_cuts.

I read the complete candidate and the exact original-frontier producer97edf15444029f5fcfbb996dd58054d8ba176df2 and original-path separation source9210f03b08baa0ae31e3a31013da58ff6da29c42.

For the generic estimate, m=max(|r|,|s|) and d is the original centre distance. The distant-chart hypothesis gives m/d→0. Taking absolute values of the supplied weighted-width limit gives |S|m/d→0, since m and d are nonnegative. Thus (|R|m+|S|m)/d→0. On a common tail, the nonzero first scale gives m>0 and positive d/m gives d>0; consequently |R|m+|S|m<d. Both actual ball radii are bounded above by these terms. A point in both closed balls would contradict the triangle inequality. Seams are included. Positivity of R or S is unnecessary because negative-radius balls are empty and the absolute-value upper bounds remain valid.

For the actual frontier application, the original downward-closed processed set and ready-node hypotheses classify each exposed processed frontier node as a direct child or path-incomparable in both directions. The stated non-child condition removes the first case. The exact nearest-row separation theorem supplies the distant-chart ratio with original centres/scales. The source correctly exchanges the two orders with dist_comm/max_comm and composes the existing strict clock. A finite eventually_all intersection gives one common tail; the final subset argument applies the full physical support bounds to the two closed balls.

There is no disjointness premise, pruned forest, changed parent relation, additional selector, modified-map PDE, image estimate or class identity. The weighted width is an explicit already scheduled geometric rate, not an assertion about arbitrary growing supports. Actual boundary support constants, including any larger rectangle factor, must be supplied by their true support estimates.

Result: mathematical and source contract review passes. This isolated candidate is outside the active parent24 and proposed root26 scopes. Strict compilation and exhaustive fresh evidence remain required.
