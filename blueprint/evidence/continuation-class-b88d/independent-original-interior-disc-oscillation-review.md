# Independent source review: whole interior-disc oscillation

Reviewer: /root. Candidate: `ContinuationLevelClass/OriginalNativeInteriorDiscWholeMark.lean`, blob `1c8590470cc838135c0f895ec18db6715866dc09`. This is a source-contract review; the candidate is not yet in the 19-root compiler run and has not been compiled.

The mathematical construction is sound on the inspected interfaces. It supplies the missing whole-disc oscillation estimate from existing genuine gradient and graph-area bounds, rather than assuming a small image.

## Whole-disc gradient argument

The private helper applies `exists_interior_small_scaled_gradient` with tolerance eta/4 to every center in the concentric open disc of radius r/2. Every closed radius-r/2 disc around such a point lies in the original closed radius-r disc. The genuine holomorphic area density is nonnegative by tameness and the actual Cauchy–Riemann equation, and it is integrable on the original closed disc by smoothness and compactness. Its integral over each smaller open disc is therefore bounded by the same whole-disc mass.

This gives derivative norm at most (eta/4)/(r/2). The convex-disc mean-value theorem bounds oscillation between any two points in the smaller disc by that constant times their distance, which is at most r. The resulting eta/2 bound is strictly below eta. I inspected the pinned mathlib mean-value signature; the call with the endpoints in reversed order produces exactly the norm used in the proof. I also checked the pinned `ContinuousOn.integrableOn_compact` argument order.

## Actual continuation graph

The public theorem uses the fixed physical graph almost complex structure of D and its existing compact tame-open lift. The lifted map projects to the identical pair (source, v(source)); the original local continuation equation proves its graph holomorphicity. The embedding is the same supplied isometry e, composed only with subtype inclusion. It requires a normed target W, not an invented inner-product instance.

The graph-area comparison is applied with inner annular radius zero. Its domain is therefore literally the entire closed disc. The threshold is delta/C for the original source area plus the original local continuation density. The restricted two-form density is transported along the actual lift, and target distance is bounded by the graph product distance using the original isometry.

I inspected the complete candidate and the exact existing signatures:
- `InteriorNeckAttachmentSmallGradient.lean`, blob `a1a96dabd9d8ac9613e1090a2c48f5554da443af`;
- `InteriorNeckAttachmentNativeMass.lean`, blob `17676668497aee094bf0f3d6861c2aad72fb7ad9`.

The result assumes the original continuation equation on an open physical source and compact confinement. It assumes neither a boundary trace nor image smallness nor a class-conservation statement. The physical-disc containment and its mass threshold remain explicit inputs to be derived by the actual signed-chart consumer.

## Limits

This review approves the mathematical source contract and proof strategy, not elaboration, lint, or axiom acceptance. It is not yet the no-descendant attachment consumer and does not establish full forest class conservation. That consumer still must transfer the actual signed density, shrinking source area, physical source fence, and original-clock anchor.
