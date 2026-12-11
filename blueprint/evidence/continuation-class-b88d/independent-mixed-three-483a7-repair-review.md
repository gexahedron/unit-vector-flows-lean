# Independent review of the three mixed-probe compiler repairs

Reviewer: claims_audit, independently from paper_audit. Result: exact source-delta and mathematical-contract review passes; new compilation remains pending.

## Source and diagnostic binding

The complete diagnostic packet 3fd72d6ae94271a5521442b4879e68a5e52baf88 binds exact source483a7aae3751bad7677478d25c27ea33727b5776, run48634779642/job149468075060/attempt1. I read the full relevant primary goal contexts from that packet.

| Source | Before | After |
| --- | --- | --- |
| OriginalMixedWideOccupiedLimit.lean | 387153061df0378fdc2751d4dd3d84eee79010ad | 906e10043aabe8e384bc2f5ce6a9972d37d01421 |
| OriginalMixedWideVacantLimit.lean | ed39775892d8b9465d7b41c9df3e79d93cef779a | 009307923e0e6cf74e974bb4bbe3d04584e2a52e |
| OriginalMixedClearanceProbeLimit.lean | 147eb6b9117d98b4f33d98b1feefa79dcc52d58f | 8a9e2049f7ab5ba69deb2ba883a68498696e3c77 |

Paths are under JainFirst/Unconditional/ContinuationLevelClass. All six full blobs were fetched independently. A line-level comparison found only the changes described below. Mechanical extraction confirms the three public theorem statements and their complete axiom-guard tails are byte-identical before and after.

## Occupied repair

Opening ContinuationCentralSmallEnergy resolves the two observed continuationPhysicalGraphACS references to the existing definition in ContinuationCentralSmallEnergy/PhysicalGraphEquation.lean. It does not introduce a new parameter or definition.

The two signed half-plane calculations explicitly simplify the lower false Boolean condition and the upper true condition. This matches the failed goal containing “if false=true then1else0” and keeps the same lower/upper signs, positive width and physical strip bounds.

## Vacant repair

The same namespace and Boolean reductions fix the corresponding observed primary errors.

The distance denominator r is kept as a local alias while an explicit equality abs(r n)=r n is proved from distance nonnegativity. This removes exactly the extra absolute value shown in the failed normalized-drift goal. At the two division steps, change makes the existing positive-distance hypothesis use that same alias before the unchanged arithmetic.

The lower and upper endpoint-limit applications now explicitly unfold r, sel and function composition. The constants, inequalities, original selectors, actual projection drift and whole-annulus argument are unchanged. No new positivity or convergence assumption appears.

## Clearance repair

Function.comp_def normalizes the composed projected-drift function to the lambda displayed in the expected type. It retains the same original selector.

The signed half-plane calculations use the same explicit Boolean reductions as the occupied repair.

The failed base-point rewrite is replaced by a typed equality obtained by congrArg on the existing hBase, followed by equality transitivity in the correct direction. It identifies the same physical centre inside the same affine map. The existing signed-affine involution and exact original strip-map recovery then run unchanged. This avoids matching incompatible displayed coercion forms without changing their mathematical identity.

## Acceptance boundary

These repairs are representation, namespace or parser-facing proof changes only. Original maps, source densities, mass hypotheses, all-root or all-child comparisons, same-readout marks, endpoint ratios and selected clocks are unchanged. No axiom guard was weakened. The failed run did not reach a fresh acceptance phase, and this review does not claim that the corrected sources compile. Strict compilation and the exhaustive actual-origin Std3 audit must still pass.
