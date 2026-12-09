# Target-only moving-label publication plan

## State and ownership

This document prepares the publication of exactly
`capped-weights--continuation-moving-track-labels`, claim
[#181](https://github.com/gexahedron/unit-vector-flows-lean/issues/181),
[PR #182](https://github.com/gexahedron/unit-vector-flows-lean/pull/182).
It is a publication plan, not compiler or mathematical acceptance. No blueprint
status, prerequisite, source-audit record, or frozen layout is changed by this
document. Root applies the final metadata after accepted fresh kernel evidence
and independent source/type/artifact review.

The immutable original record is `original-action.json`, captured from main
`14389c1bebb71335e2ad8bbecb51409c475c9fc8`. At planning checkout
`bbbf2576088cfd9465eaf883f1befc0f3d1b017c`, the target record in both
`blueprint/milestones.json` and `blueprint/atomic/catalogue.json` still equals
that entire original record. Its source-review digest, using the existing
`reviewed_action_digest` algorithm, is
`55ae0052dc6f4d3ac6ecc6fd12f738481df5185d069663f10dd35d4506afdde9`.
Read latest main again before generating and integrating the actual publication;
this planning checkout is not a lease on a future branch head.

## Honest proposed status

The complete same-map fixed-label implication is the contribution. The original
required relative-homotopy producer remains a separate input. With the current
four unchanged prerequisites, the target should move from **Open** to
**Conditional**, after acceptance:

| Original prerequisite, in preserved order | Current status |
| --- | --- |
| `continuation-data` | Formalized |
| `continuation-analysis--parameter-data` | Open |
| `lower-cylinder-weight` | Formalized |
| `cylindrical-test-curves--selected-comparison-endpoints` | Formalized |

Use exactly one `conditionalOn` entry:

```json
[
  {
    "node": "continuation-analysis--parameter-data",
    "hypothesis": "The original required relative continuation homotopies are supplied with the same retained comparison families Kfirst and Ksecond, their selected base parameters, original positive weight, complete ordered endpoints and moving tracks. The coefficient attachment uses the literal selectedData hQ W Kfirst Ksecond bfirst bsecond T c and its original lowerTrack at each supplied T and c; it does not construct or replace that relative family."
  }
]
```

The other three prerequisites remain incoming arrows and retain their existing
roles. No prerequisite is dropped merely because an intermediate theorem is
universal. If a peer completes the relative-family input before publication,
reassess this status against latest main and independently review the full
selected-data application; do not retain a Conditional record with only
Formalized inputs. Likewise, preserve any new peer amendment to the original
contract rather than replacing it with this older snapshot.

At the planning checkout, the counts are 791 actions, 2340 arrows, 608
Formalized, 172 Open and 11 Conditional. The isolated proposed transition would
give 608 Formalized, 171 Open and 12 Conditional. These are comparison values,
not future publication counts; compute final counts from the actual integration
base and candidate. One accepted conditional deduction is not one newly
constructed relative homotopy or a complete proof of Jain's conjecture.

## Exact permitted record changes

In both the active milestones and atomic catalogue, change only this target's:

1. `status` to `conditional`, after the acceptance gates pass.
2. `conditionalOn`, to the single explicit original prerequisite above.
3. `files`, preserving the original four entries in their order and appending
   the four freshly checked contribution roots:
   - `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Geometry.lean`
   - `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean`
   - `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/OriginalContract.lean`
   - `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Audit.lean`
4. `evidence`, replacing the historical Open description with the accepted
   scope and the exact durable evidence/reference paths.

Preserve `id`, `legacyId`, `title`, `statement`, `assumptions`, `needs`, `group`,
`paper`, `paperLabel`, and any other existing field verbatim. Keep every
non-target node, every prerequisite order, every selected witness and all
metadata belonging to peers unchanged. `Paper.lean` remains an untouched
optional filled-outcome adapter; it is not part of this contribution's accepted
four-root compilation scope and must not be described as freshly verified here.

Suggested evidence prose, to be finalized only with the actual acceptance:

> Conditional only on the unchanged original relative-homotopy data input.
> The literal edge-first assembly identifies one fixed lower coefficient label
> over the retained Hamiltonian image, containing every planar lower track.
> The same supplied selected K members and literal relative H data in both
> directions retain their compactified maps, complete ordered chord paths,
> original analytic moving boundary, unchanged upper support, continuation
> density and exact energy. Their integral classes are the original signed
> physical squares in the already installed common PolygonClass. Both fixed
> labels persist under the caller's original-filter limits; autonomous end
> profiles retain their original maps and energies. Geometry and NativeView are
> reused and credited unchanged. Fresh scoped compilation, complete actual-type
> and definition review, exhaustive origin/recursive-axiom audit and independent
> evidence acceptance are bound by the linked receipt. The relative-family
> construction and downstream class conservation, gluing and counts remain
> separate.

Append exact source commit, actual compiler/run identity, owned-root and
origin/declaration counts only after extracting them from the accepted packet.
Do not substitute expected audit counts or successful dependency restoration
for observed compiler evidence.

## Source-audit synchronization

The normal builder requires exact equality of each active node and its atomic
catalogue entry, and the complete source-audit receipt must bind the changed
record. In `blueprint/evidence/complete-source-audit.json`:

- Change only `activeContracts[target]` for the node itself. Preserve its
  historical `reviewBasis` and `sourceChecks`, and append this contribution's
  accepted review basis and current declaration checks.
- Recompute its `nodeSha256` with the existing
  `blueprint.build.reviewed_action_digest` implementation. It hashes the whole
  record except the four generated presentation fields `sources`,
  `mathReferences`, `mathContext`, and `mathReferenceNote`.
- Add or confirm the exact current hashes of the four contribution roots in
  `sourceSha256`; any already recorded hash must match rather than being
  silently replaced. Preserve every unrelated source hash and active contract.
- Add one scoped `continuationMovingLabelsB376` receipt entry recording the
  original record, accepted proof commit, checked source hashes, actual
  execution/qualified-dependency boundary, independent review paths, original
  four prerequisites, and unchanged statement/layout scope. Do not edit the
  historical evidence entries of any peer.
- Recompute aggregate `statusCounts` from the actual candidate if that field
  is updated. `activeNodeCount` and `activeEdgeCount` remain unchanged. No
  `addedActions`, `retiredActions`, or arrow-count change is justified.

The declaration checks should cover the literal assembly and fixed-label
containment in Geometry, installed class/readback in NativeView, and the
all-profile, two-sided limit, full K/H readbacks and installed class theorems
in OriginalContract. The exhaustive audit receipt supplies the full inventory,
all 34 expected public heads and nine expected definition bodies; observed
counts and complete types are accepted separately. The source-audit entry is
metadata documenting those reviews, not a replacement for them.

The target entry of `blueprint/math-references.json` already cites the correct
single moving lower label and common evaluation passages. It remains unchanged;
no manuscript correction, reference replacement or source-PDF change is needed
for this contribution.

## Normal build and sparse-checkout preparation

The unchanged builder is `python blueprint/build.py`, with neither `--freeze`
nor `--relayout`. It regenerates the actual `blueprint/index.html`,
`blueprint/dependency_graph.svg`, `blueprint/archived.html` and
`blueprint/bundled.html`; no preview directory replaces those outputs.

The current source-oriented sparse checkout omits
`blueprint/evidence/complete-source-audit.json` and many files required by
`blueprint/atomic/manifest.json` under `preserved`. Their exact tracked bytes
are available in Git objects. Before the final build, materialize those exact
files from the actual integration base, along with any other missing recorded
source/hash input required by the unchanged builder. Do not bypass preservation
assertions, rewrite historical hashes or import another branch's newer history.
Do not restore over pending peer files. All reference paths named in the final
target evidence must also exist in the candidate.

The builder checks preserved ancestry, source fingerprints, exact active and
catalogue agreement, complete final-proof reachability, the dependency DAG,
conditional-input semantics, source-review digests, manuscript/reference
fingerprints, and the frozen structure/layout. Record the successful normal
build transcript and exit status; it is a metadata/layout check and is not
Lean proof validation.

## Final preservation review

Before integration, compare the candidate against the latest main used to
construct it:

- Only the one target record changes in milestones and catalogue; every other
  complete record and the global mathematical structure remain equal.
- Only its active-contract review and narrowly scoped source/evidence additions
  change in the complete source-audit receipt; all peer checks and hashes remain.
- All original target contract fields and four ordered prerequisites match
  `original-action.json`, unless a later peer amendment has first been explicitly
  reconciled and independently reviewed.
- `frozen.json`, `frozen.lock.json`, `frozen_layout.json`, `layout_areas.json`,
  `template.html`, mathematical references, build scripts, dependency pins,
  workflows and all peer Lean sources are byte-identical to the integration base.
- The regenerated graph retains all node coordinates, edge paths, visual areas
  and panels. The target's conditional style and generated timestamps are
  expected differences. With the current Open-to-Conditional transition, the
  target remains an unfinished input, so no peer Open border becomes ready.
- The main header retains only its existing title, status legend, proof-area
  navigation and zoom/fit controls. No operational acceptance text is placed
  there. Evidence details belong in the contribution documentation and metadata.
- The complete final diff is independently reviewed before merge. If main
  advances, repeat the peer-preservation and source-input compatibility checks
  on the new base; reuse kernel evidence only when its required input bindings
  remain valid.

Root may append an accepted completion/release paragraph to coordination and a
bounded contribution paragraph to the blueprint README after acceptance. Keep
all peer paragraphs and their historical counts intact. This plan itself does
not release claim #181 or mark PR #182 ready.
