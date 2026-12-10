# Independent second growing-cut compiler repair

Reviewed OriginalGrowingCutProbeGeometry.lean replacement 625704825cd0d1d40eeb56ac02ffae18a94525b7 against cc535621df6505d80fe138ab27227afa5938656a.

The exact bounded delta passes. It addresses the parent's live compiler diagnostics for source07ff7ebe3b0318dd1498ac86267acfbbee06a585, run48616290822/job149401978279, at the lower/upper center equalities and the difference-of-relative-coordinates identity.

At the lower branch, adding Bool.false_eq_true and ite_false to the existing simp normalizes the original literal-edge hypothesis to imaginary coordinate zero. At the upper branch, adding ite_true normalizes the same literal-edge hypothesis to imaginary coordinate one. These remain exactly the centers used by the original lower/upper exterior-radius inequalities; no sign or edge is changed.

The added dsimp only [Function.comp_apply] before the existing rw [← sub_div] unfolds the composed original parent-center limit at the supplied index. The subsequent unchanged subtraction identity and abel proof compare the same probe and actual child center on the same clock.

Mechanical deletion of precisely these two simp additions and the one dsimp line reproduces the complete prior file byte for byte. All three public statements and guards remain identical. No source geometry, scale, positivity, strictness, error bound or target conclusion was weakened.

This is independent source review, pending the next compiler result. A complete terminal log binding for this iteration remains to be attached separately.
