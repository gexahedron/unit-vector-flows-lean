# Independent vacant disc norm compiler repair

Reviewed OriginalInternalDiscVacantLimit.lean35da004e6ccfe7963e02013f5e25e3aa2f4ce3a3 against279e8800588acee551eeaaeb7b57b78a7551d6b1.

The exact one-block repair passes independent review. Parent-read live compiler output at source363abe77dbab5470c2a46b3a32410ab9a5f1eb93 reported the remaining signed-offset norm goal and an unused ite_false simp entry at old lines196/200. The replacement explicitly splits the same Boolean sign.

For false, compactBoundaryPhysicalOffset is definitionally the identity, so the resulting norm equals the original probe distance by dist_eq_norm.symm. For true, it is definitionally complex negation, whose norm is unchanged by norm_neg. Both cases therefore prove the same norm equality using the literal original center, probe and clock.

Mechanical replacement of the new five-line case block by the old cases/simp line reproduces the complete prior file byte for byte. The public proposition and axiom guard are unchanged. There is no change to lower/upper orientation, physical coordinates, mass/localization hypotheses, mark, radius or convergence conclusion.

This is independent source review, pending the next compiler result. No linter was disabled and no guard was weakened. Complete terminal-log binding remains separate.
