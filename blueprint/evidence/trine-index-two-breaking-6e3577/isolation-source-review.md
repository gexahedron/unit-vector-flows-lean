# Independent source review: retained native index-one isolation

Reviewer: `/root/selection_review`  
Date: 2026-12-07  
Verdict: **PASS for mathematical source correspondence and original-witness scope.**

This is not a Lean compiler or recursive-axiom execution receipt. Acceptance remains contingent on strict compilation of the exact final source, the exhaustive origin audit and the expanded original-contract check.

## Reviewed source identity

- `JainFirst/Unconditional/NativeTrineIndexTwoBreaking/Isolation.lean`
- SHA256: `0fdb92d46f56a4f363e4de63606b2ca3edeb4c3f00569b9b3ee580b4036ccb13`
- Public head: `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.isolated_of_actualIndex_one`

## Original mathematical contract

For an arbitrary supplied `RetainedSelection K`, the theorem takes an original nonstationary strip `u`, its supplied certified transport `T`, and `TrineSpatialSectionHasIndex u T K.weight 1`. It concludes that the singleton of that strip's point in the original `Floer.StripModuli` is open. It adds no cap, selector, generic regularity hypothesis, quotient-isolation hypothesis or replacement index witness.

## Proof correspondence checked

1. The proof unpacks the actual `TrineSpatialSectionHasIndex` definition in `TrineSpatialSectionHeightFredholm.lean`. The background, spatial tube `S`, coefficient domain, section realization, derivative and index-one equation all come from the supplied witness.
2. The retained `K.offCenter` supplies surjectivity of the centered derivative on that same tube. Rewriting with the supplied `HasFDerivAt.fderiv` identifies it with precisely the full linearization whose index is one.
3. `K.acceptance` supplies an endpoint decay rate strictly larger than the already retained weight. The proof uses that rate for ambient end jets and native tube coverage. It never shrinks the weight or invokes a new uniform-cap existential.
4. The open embedding and realized-chart APIs are applied to that same tube and background. The returned chart has an explicit `toStripSectionChart = c.restrict N` identity. The proof substitutes that identity before applying the existing index-one quotient-isolation theorem.
5. The final index equation is the supplied full derivative's equation transported through `HasFDerivAt.fderiv`; no index comparison between independently selected sections is assumed.
6. The output uses the literal supplied strip `u`, nonstationarity proof `hu`, original endpoints and original translation quotient.

The exact native recovery, realized-chart and at-zero isolation theorem types were read and compared with the call sites. No mathematical mismatch or hidden change of selected witness was found. No paper correction is indicated by this source review.
