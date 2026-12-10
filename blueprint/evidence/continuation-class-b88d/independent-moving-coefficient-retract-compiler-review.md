# Independent review: moving coefficient retract compiler correction

Date: 2026-12-10.

Module: `JainFirst/Unconditional/ContinuationLevelClass/MovingCoefficientRetracts.lean`.
Original blob: `654c92e53da01b741958b04a8f5957678007f44d`.
Corrected blob: `ad0317d40c0cc909e19104dab16eaab87d555543`.

**The correction preserves the intended mathematical contract. A successful compile remains pending.**

Both source blobs were fetched and read. The relevant failure block in full hosted log `e8e391fa574b558cca4cfa0a91de7740749af92a` was also inspected. The log reports unresolved membership, three uses of an unavailable section variable `φ`, three `letI` style warnings, and failed rewriting of the dependent retraction-label result.

## Checked delta

1. **Explicit lower support membership.** The range proof replaces the underdetermined membership placeholder by
   `compactSupport edge (chordFinalLower P G.vertexConstraint)`.
   This is exactly the set in the stated range theorem. The plane coordinate remains unrestricted, and the moved vertex support is unchanged.

2. **Retain the fixed incidence parametrization.** Scoped `include φ in` is added to the two final retraction declarations. Their construction already uses the given
   `φ : ∀ v, Fin 3 ≃ G.Incident v`
   to form the actual lower embedding. The correction exposes this required section parameter instead of leaving its proof occurrences unbound.

   This is an elaboration/binder repair to the intended fixed-`φ` interface, not a claim that the original unelaborated declaration already had that binder. The actual consumer in `MovingBubbleFreeClassReadout` was inspected and already calls
   `nonempty_movingCoefficientSquareNeighborhoodRetracts G φ edge ...`,
   so the corrected parameter order matches it.

3. **Local nonempty witnesses.** The three anonymous `letI` declarations become `let`, exactly as the compiler recommends in a proposition proof. They retain the same witnesses: a point of the actual lower label gives an ambient point, and the two literal range equalities give nonempty lower and upper source manifolds. No new nonemptiness or compactness hypothesis is introduced, and no linter is disabled.

4. **Rewrite the dependent target before applying the constructor.** The old `simpa only [hr₀, hr₁] using hret` is replaced by
   `rw [← hr₀, ← hr₁]` followed by `exact hret`.
   The two equalities identify the exact lower and upper labels with the ranges of the already constructed embeddings. Rewriting the target therefore makes it the precise result of
   `exists_squareNeighborhoodRetracts_of_ambientEmbedding`.

   The ambient embedding is unchanged. The retained equation for `ret.embedding` still names the original `cobordismFixedBoundary_fullAmbientInclusion RD`. This is transport along literal equality of label sets, not replacement of a decorated label or restriction to a smaller graph.

## Preserved mathematical result

The lower retract is still for the entire planar coordinate times the original moved vertex support. The upper retract is still for the original full upper trace with its remaining stage. The construction continues to use the existing noncompact tubular-retraction theorem with the exact two brane embeddings and ambient inclusion.

It adds no compact target, compact brane, continuation solution, neighborhood homotopy, or class-conservation premise. The full-plane coefficient-label distinction from the paper remains intact.

The axiom guard is unchanged. The original log's `sorryAx` result follows failed elaboration and is not acceptance evidence. This review checks the source-level correction; the corrected head still requires the standard compile, lint gate, and axiom audit.
