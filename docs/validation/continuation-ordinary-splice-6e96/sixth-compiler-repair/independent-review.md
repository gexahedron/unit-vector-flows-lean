# Independent review of the sixth ordinary-splice compiler repair

**Result: PASS for the exact source-only repair. No new compiler or fresh-audit acceptance is claimed.**

## Immutable source and actual diagnostic

The research checkpoint is `fc8b33435fe279cf81b229877f66ebbf1b89aca6`, a direct child of the actual failed proof source `9b8af9a39eb3d20359573ffb1cba3d1c86d5a17d`. Its three additions are confined to `docs/research/continuation-readout-retention-6e96/ordinary-sixth-compiler-repair-candidate/`.

The candidate `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceCoefficients.lean` is 15,163 UTF-8 bytes, 263 LF-terminated lines, SHA256 `3c0308b6d1331eacf770c864c52b0295e224657bf6d5a1499963e90e5698857d`, Git blob `4a56a483632573df19f08569a66a86f6e6ce3581`. The preceding source is SHA256 `5910d28a21a534e10a919d3e158e282779fa5b8c0dc57920109ab0c99015315e`.

I independently read the original incremental log from run `48608078933`, attempt `1`: 3,980 bytes, SHA256 `9e6c67201a1018140cff8b87d0d7ddc7002b31be496505be9abe962667fcb7d1`. It records a clean build of the Recovery owner and one Coefficients error at line 89. The simplified equality supplied by `(hz j).symm` has the literal `C.tube.spatialCentreJetCoefficient` on its right side; the goal still has the wrapper `sectionCoefficient C`. No fresh replay or audit acceptance occurred.

## Exact change and API justification

The only source change inserts `sectionCoefficient` into the existing `simpa only` list in `ordinaryFiniteFirstJet_center_ae`. Replacing that single new list with the old list reproduces every byte of the preceding source. All theorem headers, hypotheses, definitions, other proofs, imports and options are therefore unchanged.

I checked the production definition in `JainFirst/Unconditional/StageGluing/RightInverse/Interfaces.lean` at `823065e09d10b0251c770b0f399ce9424fd15f50`, Git blob `7c8fa51e64e4f1599c1610fa2483720c28131ba4`. It is in the exposed public section. Its body is precisely the same tube coefficient with the original `C.background`, `C.domain`, domain proof, principal and residual coefficient functions, and smoothness certificates already supplied to `spatialCentreJetCoefficient_ae`.

Unfolding this outer wrapper aligns the displayed right sides and preserves the equality's orientation. It does not request an exposed body for `spatialCentreJetCoefficient`, the mixed principal or residual, or `fderiv`; those opaque-body notices in the original diagnostic do not justify broader changes.

The proposed repair addresses the observed wrapper mismatch without changing the original section, weight, radius, frame, coefficient, or quantifier order. Actual success still requires the unchanged seven-root fresh gate and the full actual-origin contract audit. The overall continuation action remains Open.
