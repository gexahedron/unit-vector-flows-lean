# Same-witness readout adapters for the eight nonmoving paper families

**UNCOMPILED SOURCE CANDIDATES. No Lean execution, fresh check, audit success, or kernel acceptance is claimed.**

The five modules in this checkpoint strengthen the existing ordinary, compact
physical/final, incoming, and selected-compact family wrappers. Every added
property is attached to the same existential regularity chart C and state x.
The ordinary or compact continuation family K, its complete endpoint carriers,
selected end members, actual native solution, parameter, and original weight
are retained.

The sources were constructed from immutable public source at
`12c328d9fde7d002071c04dbacc8672493899ad8` while the workspace was offline.
The geometry/property dependencies are frozen at `feb57f942cde3a9e2825a4074706e3d4eaa96a40`.
The separately published named-brane adapter is
[4b2cb668](https://github.com/gexahedron/unit-vector-flows-lean/blob/4b2cb6680c76af5f5339f8ae7c7fc306d844c5c0/docs/research/continuation-readout-retention-6e96/selection-candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutBranes.lean),
SHA-256 `ebb5bbf702c0f750f195c42aad005a5ec84bfd60929906e8631fa006937f2a0b`.
It must be assembled with these files; this checkpoint does not duplicate it.

## Public family interface

All names below belong to `JainFirst.Pairwise.NativeSelectedContinuationRegularity`.

| Original PaperContinuation case | Stronger predicate | Residual theorem |
|---|---|---|
| `ordinary` | `OrdinaryFamilyRegularWithReadout` | `residual_OrdinaryFamilyRegularWithReadout` |
| `compactPhysical` | `CompactPhysicalFamilyRegularWithReadout` | `residual_CompactPhysicalFamilyRegularWithReadout` |
| `compactFinal` | `CompactFinalFamilyRegularWithReadout` | `residual_CompactFinalFamilyRegularWithReadout` |
| `ordinaryToIncoming` | `OrdinaryToIncomingFamilyRegularWithReadout` | `residual_OrdinaryToIncomingFamilyRegularWithReadout` |
| `incomingToOrdinary` | `IncomingToOrdinaryFamilyRegularWithReadout` | `residual_IncomingToOrdinaryFamilyRegularWithReadout` |
| `selectedCompact` | `SelectedCompactFamilyRegularWithReadout` | `residual_SelectedCompactFamilyRegularWithReadout` |
| `ordinaryToSelectedIncoming` | `OrdinaryToSelectedIncomingFamilyRegularWithReadout` | `residual_OrdinaryToSelectedIncomingFamilyRegularWithReadout` |
| `selectedIncomingToOrdinary` | `SelectedIncomingToOrdinaryFamilyRegularWithReadout` | `residual_SelectedIncomingToOrdinaryFamilyRegularWithReadout` |

Each predicate also has the forgetful theorem
`PredicateWithReadout.toOriginalPredicate`, using the exact names recorded
in `family-adapters-source-manifest.json`. Each proof introduces the original
input, output, and native solution and applies
`NativeRegularAtWithChart.toNativeRegularAt`. This forgets only geometry;
it does not choose another chart, state, family, or parameter.

The original outer argument order is retained by every residual theorem.
The manifest records that order explicitly for the common paper wrapper.
The root task owns the separate moving case and joint PaperFamilyRegular
assembly; no PaperContinuation type or common selector is defined here.

## Mathematics retained in each branch

The ordinary branch still obtains both original end spectra from
ordinaryCompactSpectra_at_retainedWeight and all native end jets from
ordinaryContinuationEndJets. Its finite endpoint-carrier argument still covers
empty and chordless stages.

The compact physical and final branches keep their different lower-brane
geometries. The final branch uses the actual final-time lower brane and
full-chord final-frame equivalence. Both branches derive their same retained
weight spectra and two-ended jets before applying the stronger named-brane
producer.

The incoming branches keep the original support equality, membership-only
chord cast, exact spectral transport, and forward/reverse end-jet derivations.
The selected branches use the literal Q.data p i endpoints and original
selected parameters. Their member spectral/rate weights and chord finiteness
come from the same retained EndMembers witness. Selected endpoints are never
replaced by seed endpoints.

All eight predicates quantify over every original input, every original output,
and every native solution. The only logical strengthening replaces
NativeRegularAt by NativeRegularAtWithChart with
`Property C := Nonempty (ChartReadoutGeometry incl C)`.
No frame bound, coordinate-derivative bound, new spectrum, end-jet hypothesis,
regular member, or local-cover hypothesis is added.

## Reuse and scope control

The original public finiteness and selected-end-jet helpers are imported and
reused. The two small private same-chord spectral transport helpers are reused
through direct import-all of their original modules. They are not copied into
new generic helper theorems. Three private selected fixed-pair proofs do need
stronger conclusions and are retained under distinct names with the original
proof steps.

Each module derives its finite-dimensional Feature instance locally, following
the reviewed named-brane adapter. This is not a new theorem premise. Existing
proper-space constructions and section include/omit controls remain intact.

No adapter invokes `exists_commonRegularParameter_mem_open`,
`exists_commonRegularParameter_mem_ball`, or another parameter selector.
The original ordinary-only existence wrappers are deliberately not duplicated.
The root task can combine all nine residual predicates once, at the existing
upstream common-parameter choice, with the same fixed problems, endpoint
members, weight, and prescribed open set or ball. An already fixed weak choice
is not reselected or silently enriched.

## Source comparison and limits

All 26 retained complete theorem/definition commands compare identically to
their original commands after removing the intended geometry property and
reversing only the named stronger APIs. This comparison includes each proof
body, not just theorem premises. The include/omit commands governing weight,
spectral, rate, and EndMembers hypotheses are separately recorded.

Eight new forgetful proofs were inspected directly. The detailed comparison
is a derived source analysis in `family-adapters-source-comparison.json`;
it is not an original compiler receipt. The author performed this comparison.
Independent review and actual elaboration of these five new modules remain
pending. Compiled generated/private/axiom counts are unknown.

These are research files under a research directory. No production Lean file,
active contribution manifest, controller, workflow, paper, or blueprint status
is changed. The earlier ten-module audit design remains exactly ten modules;
these additional wrappers have not been added to that prospective audit.

## Source files

| File | Lines | SHA-256 |
|---|---:|---|
| `NativeSelectedContinuationRegularityReadoutOrdinary.lean` | 146 | `88a6e5c22ee857a95a1f19b4e8b9a21a80b56fa258f89f363764f8f6006c43af` |
| `NativeSelectedContinuationRegularityReadoutCompactCases.lean` | 136 | `025404f91e94d945de1d3c943d8acc2c4459b1ac35e2c0b569fadf6235b7c323` |
| `NativeSelectedContinuationRegularityReadoutCompactEnds.lean` | 203 | `b678b0fbfabdb6754453647a26ae290fa6036f910025ef5d2fec9af0fca0f698` |
| `NativeSelectedContinuationRegularityReadoutIncoming.lean` | 210 | `fa084cce2027b0e02cc06bf9d202128aaa0e6f0a5192fc1eeac16262405816b7` |
| `NativeSelectedContinuationRegularityReadoutCompactSelected.lean` | 336 | `5c121bbbe3f6508866db91760b543395b148dc2c4b347c8b2f68328f04204851` |
