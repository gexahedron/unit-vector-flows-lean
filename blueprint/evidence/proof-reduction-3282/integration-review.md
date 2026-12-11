# Independent final integration review

Reviewer: `recover_audit`. Date: 11 December 2026.

Baseline: `955a0083379ff33fa7b0405ab27ae731784b13f3`.
Decision: **PASS**.

This review compares the current files directly with the pinned Git baseline.
It independently traverses the old and new prerequisite graphs and checks
the source anchors, archive, manuscript changes and validation fingerprints.
It does not rely on the migration script's success flags for those checks.

## The reduction is exactly one action

| State | Active actions | Proved | Open | Conditional | Arrows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | 652 | 609 | 43 | 0 | 1,583 |
| Reviewed result | 651 | 609 | 42 | 0 | 1,580 |

The only removed action is
`continuation-homotopies--composition-preglue`. No action is added, and no
surviving action changes status. In particular, this is a reviewed
construction deduction, not an acceptance claim for the still separately
validated specialized implementation in PR #246.

Only two surviving action records change, and their changed fields are
exactly `needs` and `evidence`:

- `continuation-homotopies--composition-preglue-error`;
- `continuation-homotopies--composition-nonlinear-remainder`.

Every surviving statement, assumption, title, source-file list, witness,
conditional premise, group and status is identical to the baseline.
The appended evidence specifies the same literal preglue and explicitly
leaves the later estimates open.

## All prerequisites and the finite-carrier premise survive

For every one of the 651 surviving actions, the complete new ancestor set
is **exactly** its old ancestor set with the retired action removed.
There are no added ancestors, lost suppliers, missing names or cycles.
All surviving nodes remain in the final proof root's dependency closure.

All five original direct suppliers of the retired action remain ancestors
of both affected consumers:

- `continuation-analysis--endpoint-compactness`;
- `continuation-maps--level-class-conservation`;
- `continuation-maps--chain-index-identity`;
- `continuation-maps--fixed-index-energy`;
- `continuation-homotopies--bubble-negative-index`.

They are direct prerequisites of `composition-preglue-error`. For the
nonlinear-remainder consumer, they remain through its existing
`composition-uniform-frames` → `composition-preglue-error` path. Removing
redundant direct arrows therefore loses no mathematical input.

The original finite composition-carrier assumption remains verbatim in
both consumer assumptions, together with the original selected components,
common chord, complete outer chords, parameter and weight. Their complete
old prerequisite closures are retained. The common threshold uses this
same finite carrier; no stronger finiteness hypothesis has been introduced.

## Original records are preserved exactly

`blueprint/atomic/history/proof-reduction-3282-before.json` contains the
complete original retired action and the complete original versions of the
two changed consumers. All three compare equal to their baseline records.
Its original metadata, source-audit contracts, reference binding and
decision records are preserved. The old metadata hashes reproduce the
pinned baseline bytes, and the atomic manifest correctly pins the archive.

The atomic catalogue retains the retired action byte-for-byte as a JSON
record. Its decision is `preserve-only`. It is removed only from active
milestones, active source-audit contracts and the active reference-binding
map; the formalized source files are untouched.

## Source checks and status scope

The 29 unique source-check entries were checked against their actual
declaration lines and kinds. Each is present identically in the migration
specification, migration report and the newly appended source-audit entries
of both consumers. The five initially off-by-one anchors were corrected
before this acceptance; all 29 now identify their exact declaration lines.

The source checks substantiate the original selected zero-Hamiltonian
datum, constant full matched chord, simultaneous transverse chart,
native component smoothness and faces, buffered chart splice, actual
moving boundary and compactified exterior identities. The accompanying
mathematical reviews discharge their application hypotheses. These checks
do not purport to prove a weighted residual or nonlinear estimate: both
consumer statuses remain Open, and their exact contracts are unchanged.

All review hashes in the migration report match the current reviews. All
migration output hashes also match, except the deliberately subsequent
manuscript-reference reindex described below. No fresh specialized Lean
compilation or status promotion is claimed.

## Manuscript and references

The manuscript replaces the former short preglue introduction with an
explicit construction and makes the initial weight choice precise as
reviewed below. I checked the actual final TeX source:

- the left and right placements are exactly `s+τ` and `s−τ`;
- the decreasing cutoff multiplies the first component and the reflected
  cutoff the second;
- the middle formula is the original chart splice, with no assumed
  partition-of-unity identity;
- uniform convergence controls the larger band `|s|≤2` and both seams;
- `τ≥3` places that band in the original autonomous middle;
- both boundary conditions, complete outer chord paths and continuous
  compactification are stated;
- a maximum over the same finite composition carrier fixes one threshold;
- the subsequent estimates use these same maps.

The old square-integrable-longitudinal-derivative paragraph and all later
correction arguments are retained. The new paragraph does not identify a
preglue with a solution of the relative homotopy equation.

### Initial weight choice and the relative scale

The final manuscript also requires `0 < δ < 1` at the initial common-weight
selection, in both the main argument and the appendix. This refinement is
valid before selecting the regular members, solution charts or auxiliary
parameters. It is not a reduction of a weight after those choices.

I checked the full quantified interfaces in
`ContinuationWeight/Interfaces.lean` and the proofs of
`continuationCommonWeightCap` and `continuationCommonWeightOrder` in
`ContinuationWeight/Main.lean`. The cap theorem provides one positive `β`
for which every `0 < δ < β` has the endpoint package. The local selector
works at every positive cap and retains its entire acceptance predicate.
Apply it at `min β 1`, or put `δ < 1` in its acceptance predicate and use
the same minimum when proving the selector's premise. This preserves all
local acceptance conclusions and makes the original endpoint cap apply.

`NativeCylindricalJointCapAssembly.exists_jointRetainedCap` and
`exists_jointRetainedWeight` also accept an arbitrary positive external
continuation cap, with all caps chosen before the weight and both
perturbation parameters. Their output retains the full `Acceptance δ`.
Using `min β 1` as the external cap therefore preserves their original
joint endpoint/window conclusions. These statements justify an initial
intersection of positive caps without a spectral- or regularity-transfer
argument for a previously selected witness.

For `T ≥ 1`, the retained relative scale is `α(T)=exp(-T)`. On a translated
window of fixed width, `|s|≤T+C`, so positivity of `δ` gives

`exp(δ|s|) α(T) ≤ exp(δC) exp(-(1-δ)T)`.

The displayed inequality is algebraically correct and the exponent
`1-δ` is positive for the initial choice. Its scope is the relative-scale
factor on these windows. It does not by itself prove the full native
weighted residual estimate, chart/frame comparison, or nonlinear bound.

No active action, hypothesis, witness or status was changed by this paper
refinement. In particular, it does not prove `δ < 1` for an arbitrary
previously supplied formal witness, and the unchanged original weighted
error action remains Open. The construction-only retirement is independent
of this numerical bound. The exact source files supporting the refinement
are additionally fingerprinted in `integration-review.json`.

The final source contains the same 79 labels and 26 bibliography keys in
the same order. The validated build receipt matches the actual TeX and PDF
hashes: 76 pages, all 88 manuscript reading locations resolved, 651 active
bindings, no overfull boxes and no text spans outside page bounds. This
review validates the receipt and source; rendered-page inspection is
recorded separately by the parent reviewer.

The reference reindex changes only the manuscript source's edition,
length and file hashes, and the page bounds of 62 manuscript references.
All reference IDs, search phrases, labels, descriptions, external sources
and external references are unchanged. The only removed active node
binding is the retired action's binding; every survivor's binding is
identical to baseline.

The migration's `math-references.json` hash records the intermediate state
before recompilation. I reproduced that hash by taking the baseline file
and removing only the retired action's binding. The later reindex is
separately bound by `paper/build-provenance.json` and the standard blueprint
build receipt; their final reference hashes match the current file.

## Geometry and validation controls

Every surviving frozen node element is unchanged. Every panel and area
element and the root viewport geometry are unchanged. Only the retired
node and revised dependency arrows differ; the existing shared router is
used. The standard blueprint build reports 651 nodes and 1,580 arrows and
passes its reference, source-preservation, final-root reachability, DAG and
structure/layout-lock checks. Its file hashes match the reviewed files.

The shared blueprint validator, template, layout/router/geometry code and
Lean acceptance tooling all match the baseline exactly. No Lean source
file or proof-acceptance gate is modified by this package.

Exact fingerprints and machine-readable check results are in
`integration-review.json`. The mathematical construction review remains
`composition-preglue-independent-review.md`; this integration review does
not replace it.
