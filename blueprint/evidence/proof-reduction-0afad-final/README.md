# Five further reductions: 57 Open obligations become 52

This contribution removes the **five remaining Open applications** from the
original ten-action review. The first five were adopted from the published
checkpoint while this work continued: PR #303 integrated the checkpoint and
manuscript, and PR #306 removed those five applications. Their existing
`proof-reduction-0afad` evidence package and provenance are preserved unchanged.
No action is counted twice.

## Actual before and after

The final integration parent is
[`87902d293203e075fdf8d377aa7db3c0acc51da7`](https://github.com/gexahedron/unit-vector-flows-lean/commit/87902d293203e075fdf8d377aa7db3c0acc51da7).

| Quantity | Current main parent | This final step |
|---|---:|---:|
| Active actions | 665 | 660 |
| Proved | 608 | 608 |
| Open | 57 | 52 |
| Conditional | 0 | 0 |
| Unfinished | **57** | **52** |
| Dependency arrows | 1618 | 1600 |

Across the two stages, the reviewed ten deductions reduce the earlier
`b5cb5914` state from **61 Open + 1 Conditional to 52 Open + 0 Conditional**.
The independently merged parameter-Fredholm proof in PR #256 is credited
separately. The newer supporting endpoint proofs in PRs #302, #304 and #307
are also preserved; their source additions do not themselves promote an
active blueprint action.

No new action is added, and this contribution promotes no action to Proved.
These are unfinished-task counts, not a percentage of the proof formalized.
The full theorem still has **52 Open obligations**.

## The five deductions now removed

K denotes the original fixed continuation problem and H the original
parameterized continuation homotopy. The complete archived action contracts
determine their scope.

| Retired Open action | Replacement using existing results |
|---|---|
| `continuation-homotopies--composition-native-continuity` | One initially chosen smooth physical readout, original source-coordinate continuity and full-square value control give continuity of the same corrected maps. |
| `continuation-homotopies--end-breaking-native-continuity` | The same argument uses the prescribed relative moving tube, exact boundary shear and actual sigma coordinate. |
| `continuation-homotopies--composition-coverage` | Original closeness, original weighted coordinates, full residual readback and small-value uniqueness recover the identical correction; the original topology supplies every-tail neighbourhood coverage. |
| `continuation-homotopies--end-breaking-coverage` | The original eventual phase condition and actual parameter give the same reconstruction, with the original inverse shear and cofinal tails. |
| `continuation-maps--breaking-coverage` | Accepted all-nine-family closeness, original coordinates and uniqueness give the original every-tail biconditional; the prescribed proper ray transfers strict tails. |

### Continuity follows from an initial common coordinate choice

At each existing Open uniform-frame construction,
`exists_uniformCompactNativeTube_natural` chooses one positive radius and one
smooth physical readout before the centres, frames and correction C. The
original boundary conditions, complete residual including its centre value,
domains, norms and uniform estimates remain requirements of that same
construction. No previously selected C or tube is replaced.

The existing source-coordinate continuity and full-square value estimate
then give continuity in the uniform topology on map space. The end-breaking
case retains the previously prescribed relative moving tube. Its exact clock
has common tails near every finite parameter, controlling both compactified
end faces. Projection of the same product-source correction gives the actual
sigma. This does not assert global uniform continuity over an unbounded ray,
and the fixed-K packaged theorem is not applied verbatim to varying H.

[native-continuity-review.md](native-continuity-review.md) gives the exact
application. [native-continuity-source-bindings.json](native-continuity-source-bindings.json)
binds its donor modules to previously accepted source and build evidence.

### Coverage follows from the original quantitative recovery inputs

Uniform closeness and weighted-coordinate recovery put a nearby physical
solution into the original source with small continuous coordinate values.
The full residual at the actual parameter is zero. Small-value uniqueness
therefore identifies the same C; small Sobolev norm is not assumed. At end
breaking the original phase is fixed and its kernel condition is retained,
while joint uniqueness identifies the actual sigma. The inverse shear gives
smooth coordinates without requiring the physical solution to solve the
sigma-zero equation.

For H, failure of coverage for a prescribed physical tail gives a bad sequence
in the original first-countable topology. Reconstruction at diverging original
necks contradicts that sequence. Original full convergence supplies the reverse
neighbourhood implication. K retains its original every-tail biconditional.
The exact proper-ray strict-tail properties transfer the conclusions to every
new collar tail. No compactified manifold or boundary atlas is assumed in
order to prove itself.

See [homotopy-coverage-review.md](homotopy-coverage-review.md) and
[fixed-k-coverage-review.md](fixed-k-coverage-review.md). Both retain the full
physical-jet, total-energy, class, index and topology inputs. The deduction does
not solve their still-open geometric suppliers.

## Nothing is lost between the two migrations

The adopted first stage placed both complete former K phase hypotheses in
the evidence of `continuation-maps--breaking-coverage`. Those hypotheses do
not appear in a current `conditionalOn` array. Before removing coverage, this
migration transfers **both whole existing prefixed text blocks verbatim** to
`cylindrical-comparison--identify-end-complexes`.

It also transfers the complete original assumptions of K coverage and both H
coverage actions. These five literal text transfers retain the original
families, parameters, weights, full chord paths, corrections and topology.
Their producers remain in the dependency closure. The first-stage local
physical-jet and signed-class premise at the target, and its H eventual-phase
scope at preglue closeness, remain untouched.

Every survivor keeps its original statement, assumptions, status, witnesses
and source-file list. Its ancestor set is exactly its current-parent ancestor
set with only these five applications removed. Every surviving node position,
panel, area and viewport is preserved. The existing router handles the changed
arrows. The archive contains the full original retired and changed records,
not just their short descriptions.

The [specification](spec.json), [migration](migrate.py),
[root review](root-review.md), [independent integration review](integration-review.md)
and [peer review](final-peer-review.md) make these checks reproducible. The new
`proofReduction0afadFinal` provenance key preserves the earlier reduction's
metadata. All 11,248 pre-existing project Lean files are unchanged from the
earlier integration parent to the final parent; all ten newly added endpoint
source files and their acceptance records remain present.

## Paper, notation and external reuse

The final manuscript retains the adopted first-stage deductions and adds the
common-readout continuity and quantitative converse-gluing arguments. It
states the eventual phase normalization and full finite boundary counts more
explicitly. It distinguishes the source isomorphisms G_R from the physical
maps g_R and replaces implementation-specific wording with defined
mathematical terms.

The audit also corrects the pre-existing relative-shear sign. With the paper's
`d = sigma_1 - sigma_0`, the added lower-boundary displacement is
`(rho_new - rho_old) d`: substitution sends the old lower graph to the new
one, while the upper edge and common end regions stay fixed. This is a
manuscript correction, not an additional retired action. The Hamiltonian
sign convention itself is unchanged.

[manuscript-review.md](manuscript-review.md) records the complete mathematical
and terminology review of this exact TeX source. Current main's manuscript
is byte-identical to the originally published checkpoint, so no independent
paper change is overwritten. [build_paper.py](build_paper.py) rechecks all 88
manuscript searches against the actual parent's PDF and the final edition.

[external-review.md](external-review.md) records the version-pinned audit of
`google-deepmind/formal-papers` and the primary Floer references. Matching Lean
and mathlib versions do not make those modules drop-in replacements: the
TauCeti pin differs, and exact operator, boundary and axiom requirements must
also match. The external unit-vector-flow declaration assumes Jain's
conjecture. The Arnold, local Lagrangian-neighbourhood, Rabinowitz,
Fredholm–Maslov and interior-regularity results do not discharge the remaining
original weighted moving-boundary contracts. No untested import is credited.

Further internal candidates were rejected where they still need a genuine
adapter: the compact nonconstant-end area comparison, varying-equation closed-
boundary jets, source-identification derivative control and actual recovered
index remain unfinished. No-neck energy, H phase construction, proper-ray
uses and the end-complex comparison also retain their own obligations.

## Validation scope

The [applied migration review](post-migration-review.md) passed, including all
660 surviving contracts, all 1,585 active source-path hashes and preservation
of the previous package and peer evidence. The unchanged
`python blueprint/build.py` passes at 660 nodes and 1,600 arrows; its full
output is [blueprint-build.txt](blueprint-build.txt).

The final PDF has 71 pages and 78 labels with unchanged numbering. All 88
manuscript searches match, and each reading range that previously included
its labelled statement or equation still includes that label in the new
edition. Six ranges were conservatively extended to preserve this property;
the semilinear-swap search was made specific to the coefficient paragraph.
The [build receipt](paper/build-provenance.json) records these adjustments.
There are no overfull boxes, missing-character or font warnings, or text
outside the pages. [The independent PDF review](pdf-review.md) checks the
exact text and rendered-page identity against the previously inspected final
edition and the two additional semilinear pages. [validation.json](validation.json)
binds the resulting files and unchanged protected validators.

The applied migration and unchanged blueprint builder check mathematical
references, exact source hashes, prerequisite reachability, the DAG and frozen
geometry. The manuscript is compiled with the original fonts, all labels and
all 88 reference searches are checked, and its changed pages are independently
reviewed. Exact resulting hashes and outcomes are recorded with the final
validation receipt.

No Lean source, existing validator or acceptance gate is changed. This is a
reviewed reduction of the proof using accepted results; it makes **no new
Lean compilation claim** and does not declare the remaining 52 obligations
complete.
