# Independent review: three c14b unused-simp repairs

PASS for the exact source changes below. The first two are active 24-module compiler fixes; the third is a copied correction in an isolated, uncompiled root draft.

| Module under JainFirst/Unconditional/ContinuationLevelClass | Before | After |
|---|---|---|
| OriginalMixedWideOccupiedLimit.lean | 906e10043aabe8e384bc2f5ce6a9972d37d01421 | 1036c62ee9b329c3d718d5e399cda5dc70a0ed76 |
| OriginalMixedClearanceProbeLimit.lean | 8a9e2049f7ab5ba69deb2ba883a68498696e3c77 | be42616d50046ed3bd314f547e6eb2fae4fe0ab0 |
| OriginalMixedRootClearanceProbeLimit.lean | 69c4daac6e0a1670356a06323d57ff129a41e19d | 8ff410b9926fc31fe3fad1987551682ff7c7ad2e |

I independently fetched all three final blobs and compared their complete text to their previously reviewed sources. In each file, precisely one occurrence of `Complex.neg_im,` is removed from the upper-edge `simp only` list beginning with `Complex.div_ofReal_im`. A complete-file transformation check is exact. Every public theorem statement and every guard is byte-identical.

The complete terminal diagnostic packet 1175c33e24dbd0ca8ebf46e0391a39e07c17dac1 binds source c14b5cb88e66a8e716a5aa59026f47dcf411003c, run 48645043693/job149504702842, attempt1. Its two corresponding module blocks explicitly report only this unused simp argument at source270:17 and150:17 and recommend its removal. The root copy was not compiled in that run; its change is the same demonstrated correction in the same signed-coordinate calculation.

No simplifier guard or warning gate is suppressed. The proof expressions, source maps, signed half-plane coordinates, actual clocks, assumptions and limits are otherwise unchanged. Owner receipt ff4534b181fd0de5ec2a60a866195508b4167543 is consistent with these checks.

This is source/delta review only. It does not assert that the next build or the full contribution audit has passed.
