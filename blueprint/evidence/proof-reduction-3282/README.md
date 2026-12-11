# Recover the reviewed reduction and derive the composition preglue

## Published recovery

The interrupted session had uploaded the complete reviewed tree but had not
opened a pull request. Recovery verified all 74 changed paths against its
publication manifest, all source bindings, the proper-ray archive and the
final manuscript/graph fingerprints. The package was merged in
[PR #310](https://github.com/gexahedron/unit-vector-flows-lean/pull/310), at
`955a0083379ff33fa7b0405ab27ae731784b13f3`, with the exact tree
`410c79f105206a9c41233402c4ca5ee73324db5e`.

That contribution took the active graph from 52 to 43 Open actions: eight
reviewed homotopy deductions and acceptance of Quadradot's existing proper-ray
implementation. Its complete evidence remains unchanged in
`blueprint/evidence/proof-reduction-6309/`. The additional recovery review is
[recovery-review.md](recovery-review.md).

## Further reduction against the merged parent

This follow-up removes exactly one further independent construction task,
`continuation-homotopies--composition-preglue`.

| Status | Parent `955a0083` | This contribution |
| --- | ---: | ---: |
| Active actions | 652 | 651 |
| Proved | 609 | 609 |
| Open | 43 | 42 |
| Conditional | 0 | 0 |
| Dependency arrows | 1583 | 1580 |

There are no new action identifiers, status promotions or new hypotheses.
Together with the recovered package, the active Open count moves from
52 to 42. The earlier reduction from 57 to 52 belongs to PR #308 and is not
counted again.

## Mathematical reason

The selected intermediate datum has zero Hamiltonian, so the complete
matched chord is proved constant. The existing actual transverse-brane
construction supplies a smooth chart centered at that point and taking
both boundary conditions to linear subspaces. Use its explicit zero-H
witness; no identity-flow formula is inferred from an opaque choice.

In that chart, the existing `chartPreglue` is exactly the representative
specified by the original action: the first component at `s + tau` for
`s <= -1`, the second at `s - tau` for `s >= 1`, and the fixed cutoff
splice only on the middle band. The generic buffered-neck theorem gives
chart membership and smoothness across both seams. The original
`lowerTrack_left`, `lowerTrack_middle` and `lowerTrack_right` identities
give the actual moving lower boundary in each region; the upper boundary
is fixed. The same compactification construction retains the full outer
chord paths, including both infinite faces.

Choose a threshold for each pair and take their maximum, enlarged to at
least 3, over the original finite composition carrier. This produces the
one threshold required before the choice of a pair. It introduces no
phase or new component representative. The fixed relative parameter
changes the Hamiltonian residual and does not change the boundary track.

The complete argument and independently checked hypotheses are in
[composition-preglue-review.md](composition-preglue-review.md) and
[composition-preglue-independent-review.md](composition-preglue-independent-review.md).
The full original action and 14 bound source files are recorded in
[composition-preglue-source-bindings.json](composition-preglue-source-bindings.json).

## Preserved scope and prior implementation

The active weighted residual, uniform-frame, sliced-inverse, nonlinear,
equation-continuity, physical-limit, class/index and uniqueness obligations
retain their original statements, assumptions, statuses and selected data.
Every surviving transitive prerequisite set must equal its parent's set
minus the one retired construction. The original full action is archived
in `blueprint/atomic/history/proof-reduction-3282-before.json`.

[PR #246](https://github.com/gexahedron/unit-vector-flows-lean/pull/246),
coordinated in issue #243, already contains a separate specialized
implementation of this construction and a later native-finiteness
application. Its sources and ownership are preserved and credited. The
latest inspected complete run, 48587374105 at source `d07d5c89`, reports
failure. This contribution does not claim that pending implementation has
passed fresh compilation or exhaustive audit, and does not depend on its
unmerged sources. It records a mathematical proof-plan deduction from
the accepted generic results already on the integration parent.

## Manuscript, external search and validation

The manuscript now gives the actual cutoff formula, seam argument, both
boundary conditions, complete compactified faces and uniform finite-family
threshold. It uses standard pregluing terminology with the existing
Salamon reference. The abstract's existing local finite-count argument,
all earlier reductions, labels and bibliography are retained.

The audit also made an initial weight choice explicit. The relative scale
is `exp(-tau)`, so its product with `exp(delta |s|)` on a translated window
decays at rate `1 - delta`. The manuscript now chooses `delta < 1` at the
initial common-cap selection, before selecting members or parameters,
and retains that weight thereafter. The existing cap and local-selection
theorems allow this restriction without a new analytic premise. This does
not assert the bound for an arbitrary already supplied formal witness;
the actual residual action remains Open with its full original scope.

The external search and additional candidates are recorded in
[external-pregluing-review.md](external-pregluing-review.md). In particular,
unweighted Euclidean residual estimates do not supply the actual weighted
moving-boundary residual without their coordinate and weight attachments.
No external theorem with an unmatched hypothesis is counted as a removal.

The migration uses the existing checked migration pattern, preserves all
surviving node/panel/area positions, and routes only the revised dependency
graph with the existing router. Shared Lean gates and blueprint validators
are unchanged. The final evidence includes the migration report, independent
integration review, unchanged standard blueprint build, and the manuscript
build with all 88 reading-location checks and rendered changed-page review.
