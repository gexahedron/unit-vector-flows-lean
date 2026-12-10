# Prospective ten-module readout audit

**UNCOMPILED, UNEXECUTED SOURCE DESIGN. No kernel acceptance or audit success is claimed.**

This isolated candidate prepares an exhaustive audit for the ten frozen research
modules in [snapshot 4cdfecc4](https://github.com/gexahedron/unit-vector-flows-lean/tree/4cdfecc4448a6d5a30b767b5b721bef5b0369f7c/docs/research/continuation-readout-retention-6e96/candidate).
It is preserved on a separate research branch based on
`feb57f942cde3a9e2825a4074706e3d4eaa96a40`
(tree `dc04137e1f0f3fda540610da17a050d756f048f2`).
All ten proof-source Git blobs are identical at that parent and the frozen snapshot.

The candidate was reconstructed from retained tool-state source after the
workspace disconnected before file creation. The original local write failed;
no recovered local audit file or lost execution receipt is claimed. All ten
frozen proof files were then re-read from immutable Git objects, their SHA-256
values rechecked, and their explicit source declarations recounted. The first
published audit also corrects two reserved-word local identifiers caught during
source-only review of the unsaved draft. No proof source was changed.

## Concrete parser correction

The first unexecuted audit source (SHA-256 `338737aaf0b7768162388f06b75c6bccff0cdf1c65fd931c70d36c51cc692520`) used
`matches` as a local binder. Subsequent [hosted regional-audit diagnostics](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48491677499)
identified that token as reserved in the pinned import environment. The current
candidate renames only that binder and its two references to `helperMatches`.
All ownership, private-contract, body, structure, axiom and reconciliation
controls remain unchanged. This correction supersedes the earlier source-only
no-blocker observation for that binder; the corrected candidate is still
uncompiled and unexecuted.

## Files and scope

- `JainFirst/Pairwise/NativeSelectedContinuationReadoutPackageAudit.lean` is the prospective audit root.
- `ci/lean/contributions/continuation-readout-geometry-20261210-6e96.json` lists exactly ten implementation roots and this one audit root.
- `inventory.json` binds each logical module to its immutable research path, Git blob, SHA-256, and explicit declaration contract.
- This README explains the design and its limits.

These files remain beneath this research-only directory. The nested manifest is
a reviewable proposal, not an active production contribution manifest. No
production root, controller, workflow, or proof file is added or changed.
The separately prepared uniform preglue readout modules are outside this scope.

## Explicit source inventory

| Module suffix under JainFirst.Pairwise | Public theorems | Public definitions | Structures | Named private contracts |
|---|---:|---:|---:|---:|
| NativeSelectedContinuationReadoutGeometry | 7 | 1 | 2 | 0 |
| NativeSelectedContinuationReadoutMovingInjective | 1 | 0 | 0 | 0 |
| NativeSelectedContinuationReadoutFrameChange | 6 | 1 | 0 | 0 |
| NativeSelectedContinuationRegularityChartProperty | 5 | 1 | 0 | 0 |
| NativeSelectedContinuationRegularityReadoutCompact | 1 | 0 | 0 | 0 |
| NativeSelectedContinuationRegularityReadoutMoving | 1 | 0 | 0 | 0 |
| NativeSelectedContinuationReadoutCompletedEquiv | 6 | 3 | 0 | 0 |
| NativeSelectedContinuationReadoutGeometricJet | 2 | 0 | 0 | 7 |
| NativeSelectedContinuationRelativeStateDerivative | 4 | 1 | 0 | 0 |
| NativeSelectedContinuationReadoutDerivativeConjugacy | 2 | 0 | 0 | 0 |
| **Total** | **35** | **7** | **2** | **7** |

The 44 explicit public heads comprise the 35 theorems, seven definitions, and two
structures. The seven private contracts comprise one definition and six
theorems, all owned solely by GeometricJet. These are source inventory counts,
independently checked by a second reviewer. They are not observed compiled
declaration counts.

The structure contracts predict two constructor names and nine direct
projection names. The future audit checks those predictions against registered
structure metadata and actual module origins before accepting them. Generated
declaration totals, private totals, exported totals, and recursive axiom totals
remain unknown until execution; the inventory records them as null.

## Origin and recursive-axiom checks

Every owned module must appear as both a direct public import and a direct
import-all. The direct import allowlist is exact: the ten owners, Lean, and the
implicit Init import. It does not use module-name prefixes.

The exhaustive scan groups every imported constant by
`Environment.getModuleIdxFor?` and `header.moduleNames`. Each actual-origin
constant is checked once, including private declarations, local instances,
compiler-generated declarations, constructors, projections, and recursors.
Namespace membership is never used as the ownership test.

For every such constant the candidate rejects a new axiom, unsafe or partial
declaration, open type, open stored body, or open recursor-rule right-hand side.
A definition, theorem, or opaque declaration must have an available stored body
under import-all. Recursive `collectAxioms` dependencies must be a subset of
`propext`, `Classical.choice`, and `Quot.sound`; this rejects `sorryAx` as well
as any other unexpected axiom. The safety and term-closedness checks apply to
all actual owned declarations; recursive axiom collection traverses their
logical dependencies using Lean's existing mechanism.

The origin grouping and recursive axiom check follow the accepted
[PhaseAuditScan](https://github.com/gexahedron/unit-vector-flows-lean/blob/a2ae09d7d84d13c684900b2116b5cf7790c09717/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseAuditScan.lean).
Private-name resolution and full type printing also use the
[RegionalReadoutJetsAudit template](https://github.com/gexahedron/unit-vector-flows-lean/blob/4152c8c12dfbdfed2709d3403e1e2b4870d8000f/JainFirst/Analysis/RegionalReadoutJetsAudit.lean).
Each named private contract carries its own exact owner and declaration kind.
It is resolved only inside that owner's actual-origin bucket; the seven
GeometricJet helpers are never required in the other nine modules.

## Full contracts to print

The printer preserves proof terms and binder types, raises the pretty-printer
budget, and rejects any remaining Unicode or ASCII ellipsis. It prints:

1. All 44 explicit public types, including every public theorem.
2. All seven public definition bodies, plus the private `pointFrozenStripData` body.
3. Both structure constructor types and all nine direct field/projection types.
4. Registered parent relations and the flattened field names, including the
   embedded `toChartReadoutGeometry` field.
5. The exact types of `pointFrozenStripData` and all six private helper theorems.

Thus the prospective contract contains 62 full type records and eight full
definition-body records. Structure metadata records supplement these types.
The ten original proof modules are not rewritten or copied into this packet.

The seven public bodies are `ChartReadoutGeometry.atNativeSolution`,
`chartReadoutFrameChange`, `NativeRegularAtWithChart`,
`retainedReadoutFibreMap`, `retainedReadoutTargetEquiv`,
`retainedReadoutSourceEquiv`, and `retainedContinuationCurrentSpatialSection`.
Their printed bodies expose the exact retained witness, completed actions, and
current spatial section instead of leaving those contracts opaque to review.

## Prospective output reconciliation

All records carry the `READOUT_PACKAGE_` prefix. The expected record classes are
`PUBLIC`, `PRIVATE`, `CONTRACT`, `STRUCTURE_CTOR`, `STRUCTURE_FIELD`,
`STRUCTURE`, `AXIOMS`, `ORIGIN`, and `TOTAL`.
One AXIOMS record is emitted for every actual-origin constant. The audit records
per-owner and global counts, deduplicates the scanned names, and checks that
every printed explicit/private/structural contract appears in the exhaustive
scan. Actual totals come from that same environment enumeration.

The printed expression fingerprints are Lean's internal structural hashes,
not cryptographic source or output hashes. A future acceptance packet must
separately bind the compiler, source bytes, inherited inputs, generated outputs,
complete logs, and fresh-check receipts. This source-only packet contains none
of those execution claims.

## Current validation status

No Lean compiler, fresh checker, or audit was run to prepare this candidate.
Only immutable source reads, declaration inventory checks, hash checks, and
source-level API inspection were performed. The pinned Lean 4.36.0 APIs for
constant bodies, structure metadata, recursor rules, and axiom collection were
inspected. The checker itself and its structure-name predictions still require
compilation and review before adoption.

The parent RegionalReadoutJets validation and any proof-body repair remain a
separate task. This candidate neither incorporates a parent repair nor turns
the ten research modules into accepted production mathematics. It does not
close the continuation sliced-inverse action or claim neck-uniform estimates.

## Candidate file hashes

| File | SHA-256 |
|---|---|
| Audit source | `3764d98bc551d3dba63a073df44fb0b3c3b02f0e0feabc3602143e22a85dad7a` |
| Prospective manifest | `072918be75aa85eb0088d0dd75d988eb25bc2225fe521d87e878b87cba829de1` |
| Source inventory | `d3b7fef572512502a7acbc2b4d04fe15801582a5bef131f8f4355364843d6413` |
