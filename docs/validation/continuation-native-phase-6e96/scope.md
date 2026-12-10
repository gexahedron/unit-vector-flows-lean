# Native continuation phases and retained endpoint collars

Action: `continuation-maps--breaking-sliced-inverse`.
Claim: <https://github.com/gexahedron/unit-vector-flows-lean/issues/213>.
Contribution: <https://github.com/gexahedron/unit-vector-flows-lean/pull/214>.
First complete six-module source checkpoint: `a26d2590f8b46f19f71cf651c11869e07f691bd4`.

## Original objective and present boundary

The active action asks for one bound and one neck threshold on the finite
carriers of all required continuation breakings. At every subsequent neck,
the derivative of the same retained restored completed continuation equation,
restricted to the same retained one-phase kernel, must be an isomorphism onto
the original L4 target with that bound on its inverse.

This contribution develops native inputs to that construction. It does not
claim the whole inverse or change the action's Open status. The selected
continuation problem, original positive weight, preglue, frames, phase,
correction family and trace sources remain the supplied ones. A different
complement, an onto-only chart transfer, or a directional conjugacy would not
suffice for the original objective.

## Mathematical content

### A bound before all moving alignments

`PhaseBound` fixes the original compact interior test and the original
nonnegative weight. It chooses one positive constant before every fibre
alignment with a specified common operator bound, every longitudinal shift,
and every pair of moving trace planes. For isometries no additional compactness
or continuity premise is required. The actual source functional satisfies

\[
 \|e^{\delta |a|}\,\theta_{a,e}\|\le B,
 \qquad \|\theta_{a,e}\|\le B e^{-\delta |a|}.
\]

The proof estimates the same weighted raw value pairing and descends through
the isometric inclusion of the original completed source. Zero-dimensional
fibres and the endpoint case `delta = 0` are not excluded. `PhaseFinite` then
chooses one such constant for the whole supplied finite carrier, including
heterogeneous fibre types and the empty carrier.

### Attachment to the supplied physical phase

`PhaseAttachment` proves that the original whole-region physical pullback
determines its continuous linear functional: its coordinate region is an open
neighbourhood of zero. A full-ball inverse-coordinate identity then identifies
that supplied functional with the compactly supported source reader above.
The resulting bound applies to the same phase, rather than to a newly chosen
functional with a different kernel.

The geometric comparison is explicit input to this attachment. The module
does not claim it for every arbitrary phase record. Concrete phases in PR143
use this same `InteriorPhaseTest.sourceFunctional` with isometric comparisons,
but no unmerged PR143 source is imported by this contribution.

### Actual completed columns and their response

`PhaseColumn` applies the existing directional multiplier, longitudinal
translation, plane-preserving fibre patch and smooth weight gauge to the
supplied original weighted state. It proves both the source norm bound and
the exact physical readback of this actual column. The formula retains the
square-root gauge factor; it does not replace it with a sharp exponential.

`PhaseColumnResponse` assumes the original physical value identity and the
fixed test's normalization against that field. From the exact comparison
plateau on that same test support, it derives, for both breaking signs,

\[
 \left|e^{\delta\ell}\theta_{\pm\ell,e}(c_{\ell})-1\right|
 \le \frac{\delta}{\ell}\int |\text{cutoff}\cdot\text{covector}(\xi)|.
\]

It also proves convergence to one along arbitrary diverging neck families,
allowing both alignments and trace planes to vary. A response estimate or its
desired limit is not an additional hypothesis. Identifying the supplied state
with the actual autonomous translation kernel and bounding this column's
defect under the original continuation derivative remain separate obligations.

`PhaseColumnOperator` then defines the literal real column map `U(t) = t c`
from this same completed state. It proves `norm U = norm c`,
`norm (D.comp U) = norm (D c)`, and the exact equality between the operator
phase-composition error and the scalar response error above. The two signed
estimates therefore supply the precise operator-norm phase-error term used by
the existing one-phase inverse algebra. No additional response or small-defect
hypothesis is introduced; the still-needed defect is explicitly `D c`.

### Native endpoint data from the retained preglue

`PlateauData` uses only the original all-neck retained preglue certificate.
Its splice windows cover the negative half-line up to `-start/2 + 1` and the
positive half-line from `start/2 - 1`. Consequently the original Hamiltonian,
complex-structure endomorphism and both boundary tracks equal the endpoint
data there, at every transverse time and target point. This removes a separate
exact-collar premise.

The exterior versions preserve the literal endpoint maps `u(s+R,t)` and
`u(s-R,t)` and the unchanged central map `w(s,t)`. The stored `start` itself
suffices.

`PlateauCoefficients` now substitutes these exact data into the actual native
principal and zeroth coefficient definitions, in the same supplied tube and
at every displacement. Their true fibre derivatives agree. The wider
half-collar has a margin of at least two around every point of the closed
exterior, providing a source neighbourhood even at its boundary. This proves
equality of the full existing four-term spatial first-jet symbol, including
the joint principal derivative and the zeroth residual's fibre derivative.
The contribution involving `dJ` is retained.

This is a same-tube replacement of continuation data by endpoint data. The
comparison with the independently retained component or regularity chart
still needs its actual tube/frame relation and derivative covariance. A
coefficient equality does not independently provide differentiability or a
completed-operator inverse. The earlier operator handoff is a preserved
snapshot; the new coefficient module completes its same-tube replacement step.

## Scope of the requested audit

| Module | Public theorems | Public definitions |
| --- | ---: | ---: |
| PhaseBound | 4 | 0 |
| PhaseAttachment | 7 | 0 |
| PhaseColumn | 5 | 2 |
| PhaseColumnResponse | 9 | 1 |
| PhaseFinite | 1 | 0 |
| PlateauData | 4 | 0 |
| PhaseColumnOperator | 5 | 1 |
| PlateauCoefficients | 7 | 0 |
| Total | 42 | 4 |

The contribution manifest requests these eight roots and `PhaseAuditScan`.
The audit discovers every declaration by actual compiler module origin,
including private and generated declarations; it does not infer ownership
from namespace spelling. It requires all 46 public contracts, prints all
their types and the four definition bodies, and rejects axioms outside
`propext`, `Classical.choice`, and `Quot.sound`, unsafe/partial declarations,
open types and truncated term rendering. The source-controls review and
mathematical review are distinct from actual compiler acceptance.

## Remaining original analytic construction

The continuation component and original endpoint operator must still be
identified in the same retained frames and at the same weight, with the
appropriate kernel ranks and component inverse bounds. The actual native
cut/patch operators must preserve the trace planes and satisfy both completed
partitions. Both forward and reverse commutator estimates are needed. The
actual endpoint translation and the equation defect of its same patched
column must be established. Finally these native data must be assembled on
the supplied finite carriers into the exact inverse requested by the action.

No paper mismatch was found in the reviewed implications. No paper text or
blueprint statement, prerequisite, status or layout is changed here.

## Validation and recovery provenance

Fresh strict compiler acceptance is pending at this checkpoint. The original
five-module hosted run is `48458708086`, attempt 1, source `ba954c9d`; the
expanded source is submitted through the unchanged repository workflow.

The local host reset after partial dependency-build progress, then removed
the checkout, runtime and native caches. Those local compiler logs and
receipts are unavailable and are not recreated as evidence. The unpublished
collar source, extended audit, manifest and two native review documents were
recovered from retained transcripts; their complete file hashes match those
recorded before the reset. The recovery reports distinguish these exact
source recoveries from executable proof evidence.
