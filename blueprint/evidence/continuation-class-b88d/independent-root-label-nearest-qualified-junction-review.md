# Independent original-root label and qualification review

Source review passed; all sources below remain uncompiled follow-on drafts.

## Actual root labels and nearest families

Reviewed `OriginalRootLabelNearest.lean`, blob `ed4b1cbfeb617d959bf28f9ba17f9d994b12fa70` (157 lines, three public theorems), against the directly fetched `FrozenPayloadAnchoredMaximalOrder.lean`, blob `79073f8cfc6c2763f8e5484ea544ce9033da1d90`, and the already reviewed finite nearest-probe selector.

The first theorem uses the literal original anchored centres and ordered physical levels. A centre difference tending to zero contradicts either strict ordering of different levels; at the equal level, uniqueness of the two finite anchor limits gives the same point. Injectivity of the supplied original (level,point) indexing then proves equality of the exact Q.root labels. No relative-scale, parent, or root-finiteness premise replaces this argument.

The second theorem correctly proves eventual all-root comparisons from same-label comparisons. If an unlike-labelled root is infinitely closer, a strict extraction fixes those inequalities; the triangle inequality bounds its centre distance from the chosen centre by twice the probe-to-chosen-centre distance. That tends to zero, so the first theorem applied to the exact original refinement contradicts unlike labels. The original hOrder and hUnique remain valid on the refined retained packing; the equality orientation is correct.

The last theorem takes a represented original label, chooses a finite nearest root only within that exact labelled family, preserves its parent=none and Q.root equality, and then invokes the preceding all-root theorem. Its only selector is the finite minimum's strict refinement. All root, centre, level and source identities are unchanged; there is no invented bubble parent or replacement forest.

## Exact qualification deltas

Mechanically compared both entire old/new files:

- `OriginalRootInteriorJunction.lean`: `b505babff9dc110da8956c846418f4731421e2c6` to `8908e1265f9ca6fc0f20f0f78b9cc99cb0faf031`.
- `OriginalRootBoundaryJunction.lean`: `747776c3c062d3b99e8a4f2040cee79d74629844` to `094d68c70fad53e357de12f2393083af8b17d57e`.

Each complete file differs only by qualifying the public physical-probe condition from `L (probe n) ∈ closedStrip` to `L (probe n) ∈ Floer.closedStrip`. All other type, proof and guard bytes are identical. This binds the prior mathematical reviews `765b9dbac75bb0c79e9b59ec67cb16114e58013b` and `02864e9b26ecba4f6db1f550dfb5497e015f013b` to the final qualified sources and resolves the recorded namespace-readiness point. It does not claim compilation.
