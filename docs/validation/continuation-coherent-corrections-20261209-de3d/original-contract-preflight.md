# Independent original-contract preflight: continuation coherent corrections

Reviewer: `/root/claims_audit`, independent of the Newton/finite-selection and
gauge-continuity implementation authors. Scope: original statement, paper,
existing theorem reuse, and predecessor interfaces. This is a preflight review;
it is not compilation or acceptance of any newly written source.

## Source pins

- Main inspected: `a288d3696904c763b280d842895a7d1d955650ad`.
- Original action: `continuation-maps--breaking-coherent-corrections`.
- Claim: GitHub issue 192, owned by session `de3d0e52bf5e`.
- Equation-continuity predecessor: PR 134, exact proof source
  `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
- Physical-phase predecessor inspected: PR 143, exact primary source
  `22ae26adfe77c13985f3ca9af270aec517201d19`.
- Main paper: `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
  `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.
- Reused `TrineCoherentCorrections/Newton.lean`, SHA256
  `326861f8d2bb80dbe6d3ce306a32afea82a963bffda0f55b72b0c9817907f378`.
- Main `ContinuationBreakingFrames/Interfaces.lean`, SHA256
  `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee`.

## Original mathematical target

Construct one coherent continuation correction family, choosing once a positive
rate, positive uniform inverse bound, nonnegative error constant, positive source
radius, and a common neck threshold over the original finite allowed-breaking
carrier of the required selected continuation problems. At every admitted neck,
retain the original preglue, positive weight, source and target norms, trace
planes, frames, phase and full end paths. The selected inverse is an inverse of
the actual centre derivative restricted to the original one-phase slice. The
selected zero lies in the same fixed source ball and slice, solves the original
restored equation including its generally nonzero centre residual, satisfies the
exponential bound, is unique in that ball and slice, and varies continuously
after the same original source gauges near every base neck, including the first
admitted neck. Only a later threshold is allowed downstream.

The five original prerequisites remain unchanged:

1. `continuation-maps--breaking-preglue-error` (proved on inspected main).
2. `continuation-maps--breaking-equation-continuity` (Open, PR 134).
3. `continuation-maps--breaking-nonlinear-remainder` (proved).
4. `continuation-maps--breaking-sliced-inverse` (Open).
5. `continuation-maps--breaking-carrier-finite` (Open).

The physical phase is a transitive prerequisite of the sliced inverse. Its dual
continuity may therefore be consumed without pretending that arbitrary
discontinuous slice choices satisfy the original hypothesis. No additional
direct blueprint prerequisite should be invented merely because that
transitive data is explicitly passed to an implementation.

## Paper alignment

The manuscript's fixed-boundary Floer discussion uses ordinary continuation and
breaking/gluing to establish finite chain-map and homotopy identities. Its
moving-boundary discussion likewise invokes breaking and gluing for the selected
comparison strips. The current action supplies the local correction construction
in that standard gluing argument; it does not by itself establish compactness,
coverage, the chain-map identity, homotopy invariance, or Jain's conjecture.

The manuscript's phase construction uses a smooth covector supported in a
compact interior window, normalized on the longitudinal derivative. The phase
is continuous on physical maps and is exactly linear in the chosen tubular
coordinates. The physical-phase predecessor records this same property on the
whole original tube region. This is consistent with the one-dimensional phase
target in the new correction argument. The full weighted Sobolev source remains
infinite dimensional.

No paper amendment is indicated by the proposed Newton and continuity reduction.
The endpoint dictionary remains the existing one: manuscript negative/positive
ends correspond to native output/input. Both signs of breaking must be kept;
their phase translations are `id` and `fun R => -R` respectively.

## Accepted continuity theorem and exact seam

Reuse the accepted main theorem
`TrineCoherentCorrections.continuousAt_symm_sliceZero` with phase target `V = R`.
It requires no continuity of `D_R` or `Q_R`. Its a-posteriori Newton estimate and
a finite-dimensional correction into nearby phase kernels give continuity from
the following data:

| Abstract input | Literal continuation source |
| --- | --- |
| `E p` | `StripW1p delta (W p).planes 4` |
| fixed `X` | the same weighted source at the base neck |
| `g p` | `(G.gauge p).sourceEquiv delta hdelta 4` |
| `reader p` | raw-jet subtype inclusion composed with `g p` |
| norm-reader identity | definitional equality of the subtype norm |
| reader continuity | `G.continuous_sourceEquiv_reader` |
| local inverse norm bound | `G.continuous_ambient` and `sourceEquiv_inverseAmbient` |
| `f p` | the original `FramedSectionAt.sectionMap` |
| `D p` | its actual derivative at zero |
| `Q p` | the original supplied slice inverse, included into the full source |
| `Lambda p` | `phase.functional p` composed with the same `g p` |
| range/kernel clauses | actual equality `Q.range = phase.functional.ker` |
| phase surjectivity | `OriginalPhysicalPhaseSlice.functional_surjective` |
| dual continuity | `OriginalPhysicalPhaseSlice.same_gauge_continuity` |
| quadratic and uniform bounds | original nonlinear-remainder and sliced-inverse predecessors |
| selected zeros | the newly constructed Newton family |
| strict interior bound | proved by raising the common neck threshold |
| equation continuity at actual zero | regional adapter described below |

The phase theorem restricts the existing gauge with the literal
`G.pullbackParameters` along the later-ray inclusion. It gives dual continuity
on an open neighborhood containing the base. Restrict parameters to that
neighborhood and the final neck ray to apply the theorem. No correction needs to
fit inside the small source ball used for the predecessor's finite-probe phase
argument. That ball is used to establish operator continuity; the physical
phase pullback itself holds on the whole original region.

## Essential regional equation obligation

The predecessor's mere existence of a positive local C1 ball at every base neck
does not imply that the Newton correction lies in that ball. Such radii can
shrink faster than the error bound. An appeal to exponential decay alone would
leave an actual gap.

PR 134 deliberately retains a stronger same-family certificate:
`HasLocalGaugeNativeC1` has leading conjunctions
`Continuous (equationJetBackground W)` and continuity of the original offsets.
The remainder is its original local native/C1 source-ball conclusion. The
canonical `equationJetBackground` is the transverse clamp of the original
background, defined in `EquationRetainedOffset.lean`; its domain membership and
equality with the original background on the physical strip are proved there.
The arbitrary off-strip extension `W.background` itself need not vary
continuously and must not be substituted for this canonical representative.

The planned regional adapter can derive joint continuity at every supplied
regional state, rather than only at zero, from:

- `EquationModel.equationValueReader` and `equationRawReader`;
- `EquationGaugeReaders.continuous_actualSourceGaugeValues` and
  `continuous_actualSourceGaugeRaw` for the same original gauge;
- `EquationRepresentative.equationParameterWithBackground` and
  `continuousOn_equationParameterWithBackground`;
- `EquationRepresentative.equationParameterWithBackground_mem_domain`;
- `EquationRepresentative.pulledSection_eq_banach_withBackground`, whose exact
  equality holds on the full actual coordinate region;
- main's `NativeOrdinaryTwistedSpliceSource.contDiffOn_restoredBanachEquation`
  and `isOpen_restoredParameterDomain`.

At a regional point, the value reader's strict norm inequality supplies an open
neighborhood still in the original region. The model parameter is continuous,
and the smooth Banach model is continuous on its open domain. Exact equality on
that neighborhood transfers continuity to the literal pulled original section,
with the same offset. This derives the analytic input needed by the accepted
moving-slice zero theorem.

A main-only supporting theorem may accept a faithful continuous background,
actual readers, offset and source-gauge data and prove this regional result.
Full original-action acceptance additionally requires an explicit narrow
adapter from the original predecessor's exact retained certificate. Omitting
that adapter leaves extra input assumptions; it does not discharge the full
action.

## Nine original paper constructors and witness preservation

The paper-facing consumer must cover exactly:

1. `ordinary`, including the empty stage;
2. `compactPhysical`;
3. `compactFinal`;
4. `ordinaryToIncoming`;
5. `incomingToOrdinary`;
6. `selectedCompact`;
7. `ordinaryToSelectedIncoming`;
8. `selectedIncomingToOrdinary`;
9. `selectedMoving`, with both values of `forward`.

Every stored member, full endpoint chord path, moving boundary track and both
breaking signs must remain the original ones. Use the same supplied
`RetainedPaperFrames` witness throughout. The natural named witness for the
equation/phase integration is PR 134's `continuousRetainedPaperFrames`, certified
by `continuousRetainedPaperFrames_continuous`. No equality with the old arbitrary
`retainedPaperFrames` selector is available or needed. Main's residual and
nonlinear results already quantify over arbitrary admissible supplied frames
and can therefore be instantiated on this exact witness.

The inverse predecessor must be supplied for that same phase and frame family.
Independently choosing phases and then asserting that an inverse for some other
slice serves them would be invalid. A literal restricted-operator isomorphism
gives the full-source inverse and `range = kernel` by inclusion; assuming the
desired correction family or its continuity is unacceptable.

## Finite uniformity

The original carrier consists of allowed breaking representatives or native
quotient pairs, chosen once. It is not the set of all parametrized autonomous
strips, which contains translation families. A generic theorem for any finite
subset of `BreakingIndex` is appropriate when followed by the exact original
carrier reindex and unchanged representatives.

Choose common positive radius and rate by finite minima, inverse/remainder/error
bounds by suitable finite maxima or nonnegative sums, and a threshold above
every relevant start, phase neck, inverse neck and residual threshold. Include
`N >= 0` when replacing member rates by their minimum, since the elementary
exponential comparison otherwise reverses for negative necks. Raise the common
threshold until every correction has norm strictly below the common radius
(for example below half that radius). Do not shrink the original tube radius,
change the source norm, or select a smaller positive weight.

If member zeros were first chosen on larger balls, their later restriction to
the common smaller ball must preserve the same states, justified by the
exponential estimate and original uniqueness. A `later` operation should retain
inverses and states literally. Treat the empty finite carrier without requiring
an arbitrary breaking witness.

Common constants are for the required selected finite collection at a fixed
graph instance. No uniformity over every unrestricted Hilbert-family parameter
is inferred merely from the nine constructor cases.

## Current upstream evidence and publication boundary

The freshly read PR 134 body reports successful run `48302958398`, attempt 1,
for exact proof head `ce64be11` through checked integration `6f8e253b`: all 57
fresh strict roots, 342 output companions, 365 complete public types and 1599
actual-origin declarations, including 811 private declarations, with Std3
recursive axioms. Independent type, source, artifact and original-contract
reviews are reported complete. No current failing Lean root is reported.

The PR remains draft and the original action Open because automatic approval
review rejected publication of its original raw archive, requiring exact user
approval. The blocked artifact is `16288050965`, 29499366 bytes, SHA256
`8db05124dc0728c3e11c62868eb9bbb6d7bded7151f653d616c0022421de4482`.
This review did not download, reconstruct or publish it. Do not copy that raw
archive or treat source reuse as permission to bypass the publication boundary.
Readable sources and reviews may be pinned and attributed; the predecessor's
normal merge/publication remains its owner's responsibility.

## Acceptance decision criteria

The full original implication is mathematically complete only after the actual
regional continuity adapter, all-nine same-witness composition, original finite
carrier uniformity, actual inverse/range attachment, Newton existence and
uniqueness, strict interior bound, and same-gauge continuity are all present.
Every implementation and audit root then needs fresh strict compilation and
independent complete type/body/origin/axiom and executable-evidence review.

A supporting generic Newton theorem, a source-level record packaging assumed
continuity, a result only for compact problems, or a theorem on a different
frame selection is partial progress and leaves the original action Open.
If the full implication is proved under the unchanged genuinely unmet original
predecessors, any permitted metadata publication must say Conditional and retain
those dependencies; it must not claim an unconditional coherent family.

