# Independent source review: finite-H independent source cap

Reviewer: `/root/ownership_and_target`; new helper authored by `/root/paper_gap_review`.

**PASS for the source contract; compiler acceptance remains pending.** The reviewed helper is `exists_physicalFeature_firstJetBound_of_actualBudgets_atCap` in `FiniteHNonnegativeBudget.lean`.

The source cap is an independent real `cap ≥ 0`, while the original finite neck remains `T ≥ 0`. Only the bounded longitudinal source-coordinate slot and its derivative bound use the new cap. The actual gauge clock, inverse centre, physical map, supplied frame and the three original bounds remain evaluated at the unchanged T. The native equality on the closed strip transfers the original inverse-map and clock derivatives; it does not replace those maps by values at the bounded source coordinate.

The generalized length proof uses the existing smooth bounded-length function and its literal constant tails at `−(cap+1)` and `cap+1`. The hypotheses of the left and right constant-tail lemmas are discharged directly by cap nonnegativity and the corresponding tail inequality. The remaining product and composition bounds are the maintained physical-feature argument. This includes both actual neck zero and source cap zero, and asserts no uniform bound as either parameter varies.

The existing nonnegative inverse-graph theorem, its proof and its axiom guard are byte-identical to the preceding committed version. The new helper neither modifies the small-clock index theorem nor identifies `T+1` with `|T|+2`. It supplies the large-clock bound used before the one common dual-readout radius is selected. No compiler was started for this review.
