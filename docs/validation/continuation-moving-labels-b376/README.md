# Original moving-track coefficient labels

Claim: [#181](https://github.com/gexahedron/unit-vector-flows-lean/issues/181).
Baseline: `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.
Action: `capped-weights--continuation-moving-track-labels`.

## Scope

Reuse the released implementation by the previous coefficient-label lane in
`JainFirst/Unconditional/ContinuationMovingCoefficientLabels/`. The lower
coefficient label is the literal edge-first pullback of the cylinder over the
retained Hamiltonian image. Every original lower planar track lies in that
single label. The actual compactified maps, full chord paths, equation, energy,
analytic moving boundary and original upper support are retained.

The additive original-contract consumer exposes both retained comparison
directions, all supplied finite-neck relative parameters, unchanged energy and
signed-square classes, and two-sided label preservation under supplied limits.
It does not construct the relative family or prove a class-addition identity.

## Acceptance state

Open. The existing Geometry and NativeView implementations and the additive
OriginalContract consumer have passed independent source-level contract review.
The existing Paper wrappers are preserved unchanged as reference-only sources.
Direct NativeView constructions instantiate the exact same K/H data and class
without importing the separate puncture-removal construction. Both fixed labels
persist under the original-filter limits by a theorem in OriginalContract.

Fresh qualified compilation, the exhaustive audit (34 required public heads and
nine complete definition bodies), complete elaborated-type review and independent
executable evidence review remain pending. The contribution manifest requests
Geometry, NativeView, OriginalContract and Audit. No blueprint status or mathematical prerequisite has been changed.

The original record is preserved verbatim in `original-action.json`. All peer
claims and the frozen blueprint geometry are retained.

## Environment

Sources are in an isolated checkout. The shared official Lean 4.36 runtime and
locked package sources are reused read-only. Compiled dependencies are eligible
only after compiler, source, configuration and transitive-import verification.
Owned roots will be freshly checked with warnings treated as errors.
