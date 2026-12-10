# Actual relative continuation universal surjectivity

This contribution implements the conditional surjectivity argument for the
original cylindrical relative continuation family. The six-module proof core
has compiler and independent mathematical acceptance. The seventh module,
which constructs and retains the actual coefficient packet, is under fresh
validation. No complete seven-origin acceptance or blueprint promotion is
claimed at the source snapshot below.

Claim: [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209).
Contribution: [PR #212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212).
The exact original statement and assumptions are preserved in
[original-action.json](original-action.json).

## Mathematical statement and retained witnesses

Fix the original selected cylindrical datum, both comparison members, an
arbitrary relative parameter, the retained weight, and an ordered pair of
complete chord paths. At every native solution with positive neck, the goal is
surjectivity of the derivative in the state, neck, and both relative Hilbert
coordinates. The construction covers every proper stage, including the empty
stage, with the same selected data. It makes no selection of a regular parameter.

The theorem concerns positive finite necks. The identity face at neck zero has
its separate regularity obligation; the relative perturbation vanishes there.
The original endpoints, chord carriers, comparison families, weight, physical
frame, and moving boundary tangent data remain fixed throughout the argument.

The six-core deduction is conditional on the exact section's geometric
Fredholm premise. At its chart centre, with the relative parameter fixed, it
proves

\[
  D_{(v,T)}\Psi(0,T_0,c_0)\ \text{Fredholm}
  \quad\Longrightarrow\quad
  D_{(v,T,c)}\Psi(0,T_0,c_0)\ \text{surjective},\qquad T_0>0.
\]

Here the domain and target are the original retained weighted spaces. The
finite-dimensional step uses only the real neck coordinate, not a
finite-dimensional assumption on the Hilbert parameter space.

## Proof chain

The implementation directory is
[`JainFirst/Unconditional/RelativeContinuationUniversal`](../../../JainFirst/Unconditional/RelativeContinuationUniversal).

| Module | Role in the deduction |
| --- | --- |
| `ParameterDerivative` | Identifies the actual relative-parameter column through the affine Hamiltonian line and the complete moving-gauge residual readback. |
| `TranslatedDirections` | Converts existing uniform translated-direction approximation into closure of the parameter-block range in the retained weighted target. The compact union of source supports may overlap. |
| `Surjectivity` | Applies the existing Fredholm-cokernel and unique-continuation argument to the actual state operator and its physical frame. It retains the full derivative by inserting zero neck velocity into a state/relative preimage. |
| `Section` | Attaches those columns and the state operator to the identical literal `spatialRelativeSection` and its given coefficient witnesses. |
| `Actual` | Supplies the required free-region visit from the original cylindrical geometry of each native solution. No shifted strip is asserted to solve a comparison PDE. |
| `GeometricFredholm` | Recovers Fredholmness of that same state block from the exact state-plus-real-neck derivative, then concludes full surjectivity. |

The final six-core theorem is
`retained_moving_section_surjective_of_geometricFredholm`.

### The retained coefficient consumer

[`RetainedCoefficients.lean`](../../../JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean)
uses the merged [PR #173](https://github.com/gexahedron/unit-vector-flows-lean/pull/173)
APIs once each: `exists_retainedMovingReferenceReadout` selects one reference
`C`, and `moving_coefficients_of_retained_readout` constructs one coefficient
tuple for that reference. `RetainedMovingCoefficientPacket` keeps `C`, `G`,
`F`, their smoothness, and their native readbacks together.

`RetainedMovingCoefficientPacket.sectionMap` is defined literally from that
packet. The final constructor theorem
`exists_retained_coefficientPacket_native_and_conditionalOnto` returns its
smoothness, centre zero, native smooth-core realization, and the implication
from geometric Fredholmness to surjectivity for this same section. The original
outgoing and incoming weight certificates remain explicit. For the original
action, both are projected from the already-retained
[`OriginalPacketCylindricalWeight`](../../../JainFirst/Pairwise/NativeCylindricalCommonWeightPicker.lean);
the incoming projection uses `edge ∉ s`, and positivity comes from the same
retained weight data. No packet or weight is selected again. No independently
chosen existential section is identified with the packet's section.

## Remaining mathematical attachments

For this cylindrical deduction, the two remaining local section/Fredholm
attachments are:

| Prerequisite | Required attachment |
| --- | --- |
| `continuation-analysis--parameter-sections` | The native chart and zero correspondence, with the same completed section, weight, moving boundary data, and any represented-point transport required by its consumers. |
| `continuation-analysis--parameter-fredholm` | Fredholmness of the exact state-plus-neck derivative of that section at fixed relative parameters. |

The selected reference record contains no hidden Fredholm certificate. Its
frame, compact tube, and finite readout cannot substitute for the second
attachment. The family-data predecessor is already Proved on inspected main
`f37fedbbbe9adba7ea94f8600dd733dfc5bef659`; it is not an additional open
condition. A later Conditional metadata update must preserve these two
same-section obligations and explicitly include the existing Fredholm
dependency. The staged blueprint still leaves this action Open.

The parent parameter-regularity action also uses an original compact
fixed-boundary family. The cylindrical declarations in this contribution do
not supply that compact family's total-onto theorem. The peer
[compact supplier composition plan](https://github.com/gexahedron/unit-vector-flows-lean/blob/285221c86413845d16018afea08b3382e01c5393/docs/validation/relative-homotopy-regularity-1fe023/compact-onto-existing-supplier-composition.json)
records a separate reuse route and its remaining exact compact-section column,
operator, and represented-point attachments. That document is a source-level
plan, not an implemented or compiled compact supplier. This contribution's
watched proof cohort is unchanged by that separate boundary.

## Accepted evidence and current validation boundary

### Accepted six-core result

The accepted proof source is
[`576933834715f3dc39a792706dbe82c019bd8ff1`](https://github.com/gexahedron/unit-vector-flows-lean/commit/576933834715f3dc39a792706dbe82c019bd8ff1),
checked by [run 48505660148, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48505660148).
Its 33 fresh strict roots comprise 26 prerequisites, the six implementation
modules, and the Audit. All passed with stable inputs. Independent readback
checked the 198 fresh output files, all 20 required full kernel types, and the
complete six-origin inventory, including private and generated declarations.

The durable review checkpoint is
[`0fd33147b4c0060eb796b1dbf5f6c143a1916873`](https://github.com/gexahedron/unit-vector-flows-lean/tree/0fd33147b4c0060eb796b1dbf5f6c143a1916873/docs/validation/relative-universal-f0de/checkpoint-20261210/evidence/hosted-57693383-48505660148).
It contains the
[independent acceptance report](https://github.com/gexahedron/unit-vector-flows-lean/blob/0fd33147b4c0060eb796b1dbf5f6c143a1916873/docs/validation/relative-universal-f0de/checkpoint-20261210/evidence/hosted-57693383-48505660148/independent-six-origin-acceptance.md),
[artifact readback](https://github.com/gexahedron/unit-vector-flows-lean/blob/0fd33147b4c0060eb796b1dbf5f6c143a1916873/docs/validation/relative-universal-f0de/checkpoint-20261210/evidence/hosted-57693383-48505660148/readback.json),
and
[original receipt checks](https://github.com/gexahedron/unit-vector-flows-lean/blob/0fd33147b4c0060eb796b1dbf5f6c143a1916873/docs/validation/relative-universal-f0de/checkpoint-20261210/evidence/hosted-57693383-48505660148/independent-referee-original-receipts.json).

The original provider ZIP is artifact `16384824343`, 22,533,847 bytes, SHA256
`514586ddf327bafed0c508dbd95312d2c2e0b1b204633a910921ef77eba095e0`.
The independent acceptance report has SHA256
`521f7fb4c1e90a840dce2577c96641b997b3be8595e06742eeca20f3aaa1b03b`.
The small archive does not contain every external imported binary or the
compiler binary; recorded external receipts are not represented as independent
physical rehashes of absent bytes.

### Current seven-module trial

The current reviewed candidate is
[`0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b).
Its consumer SHA256 is
`d09be32edf3fd382e61c58fbd6b7b0e7a02b2dad415037602320e1ff30838705`.
It specializes the existing canonical finite-jet/product instances and exposes
the definition needed for section conversion; public statements and the
single retained coefficient construction are unchanged.

The preceding [run 48528519706](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48528519706)
at `457d5cad07b9cf75bdcd61bd582238320556c81a` passed the six prior
implementation modules, failed consumer instance synthesis, and blocked the
Audit. Its authenticated artifact is `16399286597`, with ZIP SHA256
`36ddb6cafff5b8bb2f57c538ad7fe325cb2dff0c3ee183d7bf286dc24cf20afb`.
No successful seven-origin result is inferred from that run or the repair's
independent source review.

The active
[contribution manifest](../../../ci/lean/contributions/relative-universal-onto-20261210-f0de.json)
requires all seven implementation roots and their Audit. Acceptance requires
24 complete public-head types, the full public packet constructor type, and
the complete `sectionMap` definition body: 26 separately identified payloads.
The Audit checks actual module ownership, visibility and declaration kinds,
all private/generated declarations, and recursive axioms. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted.

Full expressions use a lossless shared-DAG representation. Lean decodes the
serialized JSON and checks structural equality with the original expression;
metadata is rejected rather than discarded. The independent reader checks the
wire format and declaration/role coverage. The helper-only codec diagnostic
does not count as project proof acceptance. Fresh complete compiler outputs,
the full seven-origin payload, and independent contract/evidence review remain
the gate for this candidate.

## Historical provenance

Earlier compiler failures, source repairs, and review boundaries remain in
[diagnostics](diagnostics), the [compiler repair review](compiler-repair-review.md),
the [independent referee report](author-independent-referee.md), and
[research](research). The
[previous README at 457d5cad](https://github.com/gexahedron/unit-vector-flows-lean/blob/457d5cad07b9cf75bdcd61bd582238320556c81a/docs/validation/relative-universal-f0de/README.md)
preserves the earlier chronological account through the initial Audit resource
failures. Later Audit changes and full-payload acceptance are bound by the
checkpoint above. Historical passes and unsuccessful trials retain their
original scope and identities.
