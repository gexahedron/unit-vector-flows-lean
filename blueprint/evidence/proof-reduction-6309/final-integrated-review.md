# Independent final integration review

Reviewer: `recover_review`, 11 December 2026.

**PASS.** This review concerns the final integrated graph on main commit
`5540b7a7cd6707adc3952da36af914702e7d9579`, the eight retired applications,
the separately accepted proper-ray action, and the final manuscript source.
It supersedes the earlier seven-action review for final accounting. The earlier
`final-seven-integration-review.md` and its JSON remain useful records of the
initial application against `87902d293203e075fdf8d377aa7db3c0acc51da7`; their
counts and manuscript fingerprints are not the final integrated counts or
edition.

## 1. Exact accounting and credit

| Stage | Active actions | Proved | Open | Conditional |
| --- | ---: | ---: | ---: | ---: |
| Initial review baseline `87902d29` | 665 | 608 | 57 | 0 |
| Updated main `5540b7a7`, including the independently accepted peer reductions | 660 | 608 | 52 | 0 |
| This package's seven coordinate, frame, gauge and phase deductions | 653 | 608 | 45 | 0 |
| Acceptance of the existing proper-ray implementation | 653 | 609 | 44 | 0 |
| This package's topology deduction | 652 | 609 | 43 | 0 |

The present package reduces Open actions by **nine**, from 52 to 43. It removes
eight independent proof-plan actions and accepts one previously unfinished
implementation at its original action. It adds no action. The five reductions
already merged between the initial review and the integration baseline are peer
work and are not counted as this package's contribution. Across both changes,
the initially observed count of 57 becomes 43.

The eight removed IDs are the following, all in `continuation-homotopies--`:

- `composition-coordinates`;
- `end-breaking-coordinates`;
- `composition-neck-continuous-frames`;
- `end-breaking-neck-continuous-frames`;
- `composition-source-identifications`;
- `end-breaking-source-identifications`;
- `end-breaking-phase-slice`;
- `parameter-convergence-topology`.

The only surviving action whose status changes is
`generic-topology--proper-ray`, from Open to Proved. Its statement, assumptions,
prerequisites and existing source bindings are retained. The source-file list
is extended by the seven implementation and audit modules checked in the
separate proper-ray acceptance record. This review does not claim that a new
full homotopy Lean application was compiled for any of the eight deductions.

The final graph has **1,583 arrows**, compared with 1,600 at the integration
baseline. Arrow reduction is reported separately from the reduction in Open
actions.

## 2. Independent graph and contract checks

I recomputed all ancestor sets from the baseline Git object and the final
`milestones.json`, without relying on migration success flags. For every
surviving action, its final ancestor set is **exactly** its original ancestor
set with the eight retired IDs removed. The graph remains acyclic, and the
proof root reaches every surviving action. No original mathematical supplier
has disappeared from a surviving dependency chain.

I compared every field of every surviving node. Outside `needs` and `evidence`,
the only changes are the proper-ray status and added source-file bindings,
and the two explicitly recorded proof-order clauses in the composition and
end-breaking preglue-closeness assumptions. Those clauses replace an early
assumption of the compactification topology by the identical complete physical
convergence predicate, followed by its proved topological realization. All
other surviving statements, assumptions, witnesses, conditional premises,
identifiers, groups and file bindings are unchanged.

The fourteen records archived for the seven-action migration equal the
corresponding complete original records from main `5540b7a7`. For the topology
step, I reconstructed the entire pre-migration milestones object by restoring
its four archived records, its old metadata and its original node order. Its
encoded bytes have exactly the SHA256 recorded as the topology migration's
input. Thus the topology history preserves the actual preceding contracts,
not a reconstruction with abbreviated or altered assumptions.

The two inherited coverage quotations now state accurately that their original
scope is retained except for the explicitly updated topology proof order. The
former `verbatim` labels have been removed from the active evidence, while the
complete original quotations remain in the history and preserved catalogue.
Both wording changes are included in `chronologyEdits`; the common action's
source-audit digest and output hashes were updated. The correction changes no
statement, prerequisite, status or geometry.

## 3. Both original collar chains survive the adaptive migration

The final main already retires both H coverage applications. The topology
migration therefore uses the common surviving assembly action
`cylindrical-comparison--identify-end-complexes`.

I added and checked the requested guard in `migrate_topology.py`. Starting from
each complete archived coverage record, it recursively substitutes every
retired intermediate supplier using the preserved catalogue. It rejects
missing records and cyclic archived chains. It then verifies that each
resulting surviving frontier is contained in the common action's actual
ancestor set. Checking that the two archived coverage records merely exist
would not have been sufficient.

Independent resolution in the final graph gives nine surviving composition
frontier entries and ten end-breaking entries. Both include the appropriate
original frame, parameter-section, endpoint-jet, closeness, equation,
nonlinear, inverse, value-uniqueness and class work. The end-breaking frontier
also retains the full proper-ray action. The exact lists are recorded in
`final-integrated-review.json`.

All seven original direct topology suppliers remain ancestors of the common
assembly: parameter chain-index identity, unbroken convergence, limit energy,
endpoint compactness, full level-class conservation, chain-index identity and
fixed-index energy. In particular, this deduction does not close or remove
the unfinished physical area/class work in fixed-index energy.

The proof order is now: original native analytic and physical inputs; raw
corrections and punctured collars in the native topology; every-tail physical
reconstruction and uniqueness; the existing collar topology and metrizability
construction; then topological coverage and the downstream count. Neither
the closeness estimates nor proper escape presuppose the topology being
constructed. Both sorts of faces contribute to the one common topology.

## 4. Mathematical scope and source bindings

The detailed deductions remain those in `coordinates-independent-review.md`,
`homotopy-frames-source-review.md`, `frames-phase-independent-review.md`,
`homotopy-topology-review.md` and `topology-independent-review.md`. The final
integration preserves their material distinctions:

- Composition uses the raw splice anchored at its fixed matching chord.
  It does not apply the fixed-anchor smoothness theorem to a varying midpoint.
  Removing midpoint normalization multiplies by a source-constant orthogonal
  matrix and preserves the original spatial bounds. For end breaking the
  original midpoint is fixed once the neck is large.
- The continuity argument includes the complete first jets of the actual
  transport matrices and all six source-gauge coefficient profiles. The
  original H scalar boundary parameter and its exact exterior formulas are
  retained. There is no assumed new estimate for a derivative in the neck at
  infinity.
- Native coordinates use a common compact-feature inverse and the converse
  boundary-trace argument. Weighted membership is proved from the original
  endpoint decay at each fixed actual parameter. A small uniform value bound
  is not substituted for weighted Sobolev membership.
- The phase argument uses equality of the tubes on the whole original fibre
  ball, at every admitted displacement and for every original regional state.
  It does not replace that identity by equality at the centre or its first jet.
  The original continuation component and displacement carry no added phase
  condition.
- The topology keeps the entire native nonnegative-parameter stratum,
  including the identity points at zero. It uses lower-level `FaceCollars`
  declarations and the exact native/physical convergence arguments, without
  assuming that the entire native stratum is locally real. Proper escape is
  checked in the open union of the original real-coordinate neighborhoods.
  Metrizability uses the actual finite countable-cover argument and the
  locked mathlib theorem, not first countability alone.

The seven-action bindings contain 67 declaration checks across 41 source
files. The topology bindings contain 30 declaration checks across eight
source files. Their union has 48 distinct local source files. I verified their
bytes against the pinned source hashes and source Git objects; the declarations
remain those independently reviewed. The external topology ingredients remain
the separately checked declarations at the project's locked mathlib revision.
No additional package version or unproved geometric adapter has been introduced.

## 5. Frozen geometry, gates and manuscript

I compared the final frozen SVG data with the integration baseline. Every
surviving node subtree is byte-for-byte identical. Every panel and area subtree
and every root viewport attribute is also identical. Only retired nodes and
the dependency arrows are removed or rerouted. The shared builder, geometry
checker, router, template and Lean acceptance gates are unchanged from the
baseline Git object.

The final manuscript source reflects the fixed matching-chord anchor, the
complete matrix and gauge jets, the uniform inverse and reverse trace
argument, and full-radius phase naturality. It now constructs the H topology
after physical reconstruction. The native identity face is retained, and the
proper-ray argument explicitly uses the open real-coordinate locus. The
relative shear has the correct sign:

\[
 +(1-t)\bigl(\rho_{\tau_0+\sigma}-\rho_{\tau_0}\bigr)
       (\sigma_1-\sigma_0).
\]

The final terminology corrections use the scalar shear parameter and
Lagrangian boundary conditions. The cutoff is specified as nondecreasing with
its actual constant exterior intervals. The phase test is a smooth covector
field along the fixed autonomous strip. These changes do not enlarge the
analytic hypotheses.

I validated the final paper build receipt against the actual TeX, PDF and
reference-file hashes. It records a successful 75-page build, preservation of
all old labels and all 88 manuscript search locations, with 652 active graph
bindings. External source and reference records are unchanged. Existing
reference records differ only in manuscript page ranges. The only topology
migration output hash subsequently superseded is `math-references.json`, by
this recorded paper reindexing. All other migration output hashes match.

This agent reviewed the mathematical source and receipt; rendered page
inspection is recorded separately. Exact final fingerprints and the machine-
readable checks are in `final-integrated-review.json`.

There is no remaining integration correction identified by this review. The
final count of 43 Open actions is a real net reduction with the original
unfinished geometric and analytic suppliers preserved.
