# Endpoint arcs contained in original compact path images

Original action: `generic-topology--compact-path-arcs`.
Coordination: [#248](https://github.com/gexahedron/unit-vector-flows-lean/issues/248).
Original contract: main `61607d9d81dc6be81a988d753e797a2e6d5eaa59`.

## Exact theorem

Let Y have its original Hausdorff topology and local coordinates in the real line. For every continuous h:[a,b] -> Y with a<b and distinct endpoint values, there is a continuous injective alpha:[0,1] -> Y with alpha(0)=h(a), alpha(1)=h(b), and image(alpha) contained in image(h).

The public theorem `exists_continuous_injective_arc_Icc` in namespace `JainFirst.Topology.CompactPathArcs` states this directly. Local charts are needed only along the original image, which is weaker than a global locally-real hypothesis. The final adapter `exists_continuous_injective_arc_Icc_of_locallyReal` takes exactly the native format already used in `CollarGluing.lean` and `CollarAssembly.lean`: every point has an open neighbourhood carrying an open embedding into the real line. It constructs the corresponding open partial chart without any additional nonemptiness or selection premise. A separate `ContinuousOn` adapter covers an ambient real map.

## Proof construction

1. Restrict an injective path by affine reparametrization. The restriction stays injective when the new endpoints differ, and its image remains inside the original image.
2. Join two arcs. The visits of the second arc to the compact first arc form a nonempty closed subset of the unit interval. Take its last element, trim both arcs there, and concatenate. The trimmed arcs intersect only at their common endpoint, so concatenation is injective. The degenerate cases are handled separately.
3. In a real coordinate chart, the intermediate value theorem puts every point of the coordinate segment between the endpoints into the original path image. Pulling that segment back through the same chart gives an injective arc when the endpoints differ. Both possible coordinate orientations are covered.
4. Subdivide the original compact path into finitely many pieces lying in such charts, using pinned mathlib's unit-interval open-cover subdivision theorem. Repeated application of the preceding concatenation lemma gives an arc in the same original image.
5. Reparametrize the original interval [a,b] by its standard homeomorphism with the unit interval, preserving both ordered endpoint values.

The internal reflexive case `ArcJoinedIn` includes equal endpoints only as a degenerate point case. The final nondegenerate theorem requires distinct endpoints exactly as the original action does.

## Scope

This proof constructs an arc; it does not assume an injective extraction, classify one-manifolds, or assert equality with the full old image. It supplies neither a continuous old-time readback nor properness, exact cofinal tails, a physical gluing inverse, or a native collar. Those remain the separate existing actions.

Outside these three new implementation modules, all imported mathematical results come from pinned mathlib. No Floer implementation or one-manifold classification theorem is used. The actual native local-real format has a checked-source adapter in the same contribution, so no additional conversion action is introduced.

No manuscript correction is indicated for this action. Its original statement, assumptions and dependency list are preserved.

## Verification boundary

All three final implementation modules, including the native-format adapter, and the exhaustive actual-origin audit passed direct strict local diagnostics with Lean 4.36.0 and warnings treated as errors. These diagnostics are preserved separately. The same final sources must pass the unchanged standard Lean CI fresh-root gate before blueprint publication.

The audit checks three actual implementation origins, all private/generated declarations, 16 required exported heads (14 kernel theorems and two definitions), both expanded contract definitions, and recursive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`. Complete elaborated types are emitted for independent original-contract review. The one-action manifest includes every implementation and audit root.

The source review by the primary agent is independent of every implementation author; the additional review clearly distinguishes the second reviewer's authorship of the Local module. Source review and diagnostic compilation do not replace fresh executable evidence.
