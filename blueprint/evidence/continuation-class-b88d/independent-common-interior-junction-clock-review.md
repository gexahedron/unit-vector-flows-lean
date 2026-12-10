# Independent common interior-junction clock review

Reviewed OriginalCylindricalCommonInteriorJunction.lean81eeb31f1fe2993502f34e3225215b461045b836 in full (244lines,1head). Result: mathematical contract and finite selection composition pass; no correction requested.

Primary source checks at07ff7ebe3b0318dd1498ac86267acfbbee06a585:
- All-site planar producer wiring229c7da0dd08da4b67b6877727308baba6170d7f.
- Physical edge classificatione90f78ab945ffa4743edab04af6ac6a437adadbc and existing four-neck use66609d39039c7dcc71fafaf4502d7c861ca41f7e.
- All-site geometry refinement64d215f2ba8c0e5ea18185a0bdba478f28eeae75.
- Existing finite strict-refinement induction82a7d50a780d920b8d955e4a7eb6d708a4af656a.
Previously reviewed consumers386a nearest refinement,367954 actual plane parent, and6a39 positive-height disc parent were also checked against their literal call sites.

The public inputs are the actual all-site packing, original energy bound and genuine nearest forest. No per-edge junction estimate is assumed. The output supplies one strict original clock for every plane-parent or positive-height disc-parent edge, and retains validity after every later strict refinement.

The four-way physical classification receives the stored original shapes, eventual nonzero parent scale, parent scale→0, true native parent relation, actual parent-domain membership and original relative-center limit. The two zero-height alternatives contradict the eligibility condition. Thus both retained cases really have a plane child, and the complete circular cut exterior including seam is appropriate.

At each finite stage, site_geometry supplies the original gauge, compact carrier, PDE/readback, branes, traces and closure data. refineOriginal composes only the original clock and keeps gauge/read/brane/frozen data definitionally. The same original maximality certificate is used at the same cardinality. It is not applied to modified maps or a pruned tree.

The nearest forest refinement preserves exact root, bubble and parent functions. Its parent equality correctly transfers the selected edge and nearest comparisons against ALL direct children at the fixed mark. The actual producer367954 or6a39 constructs that edge's packet internally. Option.some/product injectivity correctly identifies any other parent/mark witness for the same child.

The preservation rule composes a new strict ν into the universally quantified later τ. The existing finite induction therefore selects successively while preserving earlier estimates; it does not intersect independently chosen subsequences. Applying it over Finset.univ yields one selector for all finite children, and P.packing.strict composes it to the original strip sequence.

All centers, signed scales, parent coordinates, full exteriors, original strip values and literal filled parent values remain on the same packing. There is no scalar-mass-to-class inference or PDE assumption on a patched complement.

Scope: this declaration covers plane-parent and positive-height disc-parent junctions only. Same-edge boundary-child and zero-height mixed junctions remain outside its stated conclusion and are supplied separately. This isolated source is not yet compiler-accepted; full finite-forest class conservation remains open.
