# MovingCoefficientRetracts compiler repair

Original source: 654c92e53da01b741958b04a8f5957678007f44d.
Replacement source: ad0317d40c0cc909e19104dab16eaab87d555543.
Compiler evidence: completed full16 run 48535276590, job149117665559, raw log blob e8e391fa574b558cca4cfa0a91de7740749af92a, MovingCoefficientRetracts block at 11:59:13 UTC.
This is a repair proposal; successful compilation and source-origin/axiom acceptance remain pending.

## Exact changes

1. Replace the unspecified membership container in the first direction of coefficientLowerEmbedding_range with the complete existing set compactSupport edge (chordFinalLower P G.vertexConstraint). This resolves the compiler's stuck Membership (Compact edge) metavariable. The assertion is exactly the current goal after the embedding evaluation.

2. Add scoped include φ in to exists_movingCoefficientSquareNeighborhoodRetracts and nonempty_movingCoefficientSquareNeighborhoodRetracts. The graph incidence parametrization φ occurs in their proofs, while their displayed set-valued conclusions do not mention it. Lean therefore omitted it from the declaration context, causing all three Unknown identifier φ errors. This restores the intended graph parametrization argument. The existing actual consumer in MovingBubbleFreeClassReadout.lean already passes G φ edge in precisely this order. The included φ is the original combinatorial parametrization, not a new compactness, retraction, PDE, or class-conservation assumption.

3. Replace the three local letI declarations for Nonempty instances with let, as the compiler's strict style linter requests. Their types and witness values are identical.

4. Rewrite the goal's two coefficient labels backward through the proved range identities before applying hret, rather than asking simp to rewrite hret under the dependent existential. The constructed retraction and the equality identifying its ambient embedding are unchanged.

## Mathematical scope

The lower set remains the entire complex plane times the actual moved vertex support. The upper set remains the original completed trace times its stage. The ambient embedding is still cobordismFixedBoundary_fullAmbientInclusion. Nonemptiness still comes only from the supplied label witnesses. No compact target/brane assumption or new analytic input was added.

The original defective source had no accepted compiled theorem type for the two final declarations, because φ was absent from their proof contexts. The repair preserves their intended mathematical contract and restores the argument already used by the only inspected actual consumer.

No branch ref or local implementation file was modified during this repair; the root owns integration.
