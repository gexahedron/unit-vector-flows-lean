# Independent full-log source review: interior repairs at 501164

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean`.
Old source: `d495bb507bed81e27296bf7d495f288c93ff12ed`.
Intermediate repair: `e06ef990dd512636708f6546f42f7268f064d9c4`.
Final replacement: `38344e088cd5d1a6c71658cb6d505bf91ff257fd`.

Observed source checkpoint: `5011644525f14ad218cbef34bb10669500c19b29`.
Hosted run 48567191944 / job 149225103840.
Complete raw job log `08703e90bb4bc25e673d602f8b0e908e346c9ff5` (224,756 characters) was fetched and inspected. This review supersedes live/source-bound review `b7fc3f5e675c2c38ca5eef4a5b2fefdbc47d2cc4` by binding the complete diagnostic and the final one-expression follow-up.

## Exact changes reviewed

The intermediate source consists of exactly the previously reviewed three edits:

1. Replace `mul_le_mul_left hD` by `mul_le_mul_iff_right₀ hD`. The pinned mathlib source `Mathlib/Algebra/Order/GroupWithZero/Defs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` was fetched. Its exact signature cancels a common positive LEFT factor:
   `(a0 : 0 < a) : a * b ≤ a * c ↔ b ≤ c`.
   This is exactly the required cancellation of `|d|` in the signed affine ball distance inequality.
2. Rename the unused private radius binder `hr` to `_hr`, retaining the same positivity premise and caller argument.
3. Prove the existing original-map coordinate identity by the explicit equality `L (shift n : ℂ) = (shift n,0)`, the linear-equivalence addition law, and additive cancellation. The exact source center, signed scale, shift, and original map remain unchanged.

The final source differs from the intermediate source at exactly one expression: the original `hz.1` is annotated as
`show z.2 ∈ Ioo (0 : ℝ) 1 from hz.1`
before the inverse-equivalence simplification. This addresses the further body error at old line 342 in the complete log. The actual defining source `JainFirst/Floer/StripDomain.lean`, blob `62cb92abf9466078052440dff701bfe872ce5452`, was fetched and inspected: `openStrip` is the exposed abbreviation `{z | z.2 ∈ Ioo 0 1}`. The annotated term is therefore the literal existing membership proof, not a stronger assumption.

The complete public theorem statement is byte-identical across old, intermediate, and final sources. The only private proposition-text change is alpha-renaming `hr` to `_hr`. No original hypothesis, clock, signed map, native density, target value, or conclusion changes.

## Section-instance diagnostics

The complete failed log also prints nine unused-section-instance warnings. The final source deliberately retains all those instances. Because the old proof failed and the native oscillation helper uses geometric instances including `I.Boundaryless`, the failed proof's unused-instance messages are not used to justify premature assumption removal. Whether any warning survives successful proof elaboration must be assessed from the next compiler pass.

No linter is disabled and no artificial reference to an otherwise unused instance is added. This review does not certify that the current repair has already satisfied the strict warning gate.

## Result and acceptance limit

The exact four-location repair passes independent static review. It preserves the same original-map interior filling contract and addresses every observed primary body error in the complete diagnostic.

Fresh compilation and the exhaustive exact-origin/closed-type/body/Std3 audit remain pending. The failed old run is evidence of the diagnosed errors, not acceptance of the final replacement.
