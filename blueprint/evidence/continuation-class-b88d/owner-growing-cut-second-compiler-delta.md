# Growing-cut geometry: second compiler-directed owner delta

Path: JainFirst/Unconditional/ContinuationLevelClass/OriginalGrowingCutProbeGeometry.lean.

Before: cc535621df6505d80fe138ab27227afa5938656a.
After: 625704825cd0d1d40eeb56ac02ffae18a94525b7.

Diagnostic source: 07ff7ebe3b0318dd1498ac86267acfbbee06a585, hosted run48616290822/job149401978279. This receipt currently binds the parent's live compiler diagnostics; it does not claim that a complete terminal log or a successful build has been reviewed.

Exactly three proof-only changes:
1. Lower literal-center equality: add Bool.false_eq_true and ite_false to the existing restricted simplification of he.symm.
2. Upper literal-center equality: add ite_true to that existing restricted simplification.
3. Before combining the normalized probe and original parent-site fractions with sub_div, explicitly reduce Function.comp_apply. This exposes the same center difference at the supplied original selector.

All three public theorem statement bytes and every axiom guard are mechanically unchanged. No hypotheses, maps, signs, radii, exterior sets, clock, endpoints, or conclusions changed. The new steps only expose the boolean and composition representations appearing in the three reported goals. Fresh compiler and exhaustive audit acceptance remain pending.
