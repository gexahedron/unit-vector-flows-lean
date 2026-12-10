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

## Accepted standard fresh-gate evidence

The canonical executable evidence is the repository's unchanged standard local fresh gate, run `1796901497855466864`, at frozen contribution head `da17d1ab922da4ea7aeef3fd003013a43df8fc7b`. The three implementation sources and audit are byte-identical to their final revision at `e726fc385c0c24426f346e257aae10098350458e`.

The one-action contribution manifest selects exactly those four roots. `tools/lean/local_ci.py ... build --fresh --jobs 1 --memory-mib 2048` exited 0 with Lean 4.36.0 and warnings treated as errors. All four fresh compiler records passed with stable source and import inputs, and the inherited-input receipt records no borrowed nonowned project output. Native Lake validated the current package recipes before compilation. Independent provenance review matched all 1,462 imported package-module recipes and all 10,234 imported output artifacts to the authenticated donor; a second native admission into the private cache preserved those exact bytes.

The exhaustive audit covers all 21 declarations from the three actual implementation origins, including private and generated declarations. It enforces 16 required public heads (14 kernel theorems and two definitions), emits their complete elaborated types, expands both contract definitions, and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`. The complete fresh audit log has SHA-256 `1698a8df7b0e6353b2d209294f453fdb36cc48a41ed2a58659390d39b7185f96`.

Independent review by `build_cache` verified the standard invocation, exact source/compiler/configuration identities, all four strict compiler records, all 24 fresh output artifacts, inherited-input receipt, and complete audit. Its verification receipt has SHA-256 `fe38f3d56003b69d461e2c0b230228393a4e0ce604b94ad9f73ead2cfccd16d9`. `claim_audit` independently reviewed the verifier and complete evidence packet. The accepted complete packet has SHA-256 `7fe830e6838363a90a201367594afbfc1e02a48a1cae7608e5ecfcda6fca9650`.

The compiler's status remains `strict-roots-passed-review-required`; the separate final original-contract acceptance supplies the mathematical decision after those reviews. The primary source reviewer is independent of every implementation author, and the additional source review identifies its author's contribution to the Local module. Earlier direct diagnostics remain supplementary evidence. The repository-authorized standard local fresh gate is the accepted executable route for this contribution. Hosted workflow results are recorded separately.
