# Independent review of local Hamiltonian first-jet intertwining

**Result: PASS for the localized mathematical proof and the inspected source/API changes. This source remains uncompiled and is not a fresh-audit acceptance.**

## Exact source and production comparison

Reviewed [48bbd002c8f9523388abb60e2183f42d83d2a363](https://github.com/gexahedron/unit-vector-flows-lean/commit/48bbd002c8f9523388abb60e2183f42d83d2a363), path `docs/research/continuation-readout-retention-6e96/central-local-intertwining-candidate/JainFirst/Floer/V4/PairExistence/SpatialTubeHamiltonianLocalIntertwining.lean`.

Its exact 162-line source is 8,518 UTF-8 bytes, SHA256 `dd413ec834eeb4046ad4dc22693d793a58538b16e158136ccadbf538c589aaf9`. I read the complete public theorem and both private helpers, and compared them with the complete production `SpatialTubeHamiltonianIntertwining.lean` at `823065e09d10b0251c770b0f399ce9424fd15f50`, SHA256 `ea76919bf3302d78700804210707e881d14010bbb9920e1b41cd8ec229f23447`.

The import header is identical. The two private helper blocks reproduce the production blocks exactly after undoing their local name prefixes and the explicit Floer open-strip qualification. The main proof retains the original partial-chart construction, two coordinate frames and their inverse formulas, local differentiability argument, Hamiltonian coefficient and final product-rule intertwining theorem.

## Precise change of hypotheses

The original production theorem assumes equality of the represented physical maps everywhere on the closed strip, and equality of the given field with the actual geometric frame composition there. The new theorem requires those two equalities as neighborhood germs at the evaluated interior source point.

It retains the same two original tubes and weight, the nondegenerate two-form, global closed-strip coordinate smoothness and ball containment, the differentiability of the actual frame field at the point, and the two actual shifted residual-zero hypotheses at that point. It does not weaken or silently remove these last hypotheses. In particular, this is a theorem at a common physical zero, not a residual-aware covariance theorem for an arbitrary splice point.

The source domains are spelled explicitly as Floer.openStrip and Floer.closedStrip. The frame-germ hypothesis quantifies over each closed-strip membership proof where needed to form the existing tube-frame equivalences. It uses the same original radius witnesses.

## Why the local proof is sufficient

The partial chart is based at the original first physical point. The physical-map germ supplies equality at the center, so the second point belongs to that same partial chart. Smoothness of the first represented map gives a neighborhood on which its values remain in the partial-chart source.

For a nearby point in the open strip, the proof combines that chart membership, the physical equality at that point, and the actual frame equality at that point. The two partial-chart frames coincide because their physical points coincide. The unchanged finite equivalence calculation then gives U-prime composed with F equals U, and the inverse-reader identity R-prime equals F composed with R.

Filtering by the open-strip neighborhood, chart-source neighborhood and the two supplied germs gives the first identity as a neighborhood equality. The second identity is used only at the center. These are exactly the scopes demanded by the existing `framedFirstJet_change` argument. No global extension of the physical equality or of the frame identity is made.

The coordinate-map germ for the second shifted tube is likewise derived by applying the same partial chart to the supplied physical equality. The original pointwise residual-zero assumptions then allow both shifted Hamiltonian first jets to be rewritten using the same base coordinate map and the same Hamiltonian coefficient.

Finally, the existing raw first-jet formula explicitly retains the longitudinal and transverse derivatives of F. The two addition-order rewrites match the existing framed product-rule theorem. The conclusion therefore transports the complete three-slot first jet, not only its value slot or a constant-frame approximation.

## Scope of reuse

The resulting theorem is appropriate for an exact central collar once an actual caller supplies the local physical/frame identities and proves both pointwise residual zeros for the chosen original data. This source alone does not supply those zeros, freeze the continuation data, identify the actual retained continuation state derivative, or prove that the preglue satisfies an equation globally.

No new chart, coordinate recovery, parameter, radius, weight, operator bound or inverse estimate is chosen. The two original global coordinate smoothness/ball-containment hypotheses are still present; the theorem does not claim a complete localization of every input.

I found no additional concrete mathematical or direct API problem in this bounded localization of the existing proof. All unchanged production helper applications retain their argument order and exact geometric objects. Actual compilation, the exact caller adapter and subsequent native/completed operator attachment remain separate obligations. The full breaking sliced-inverse action remains Open.
