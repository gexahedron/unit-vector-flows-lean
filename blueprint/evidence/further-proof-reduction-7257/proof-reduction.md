# Recovered independent proof-reduction review

## Recovery and verification boundary

This document reconstructs the earlier review from retained conversation
context after the workspace reset. It is not a new inspection of the rebuilt
repository and is not new Lean compilation or kernel acceptance. Statements
about exact source contents, hashes and upstream counts below are explicitly
retained pre-reset observations. The rebuilt repository must be checked
against them before publication.

The original review baseline was
`188fe6093c418124f56034e20da6e59f71b024e6`: 733 active nodes, 612 Proved,
110 Open and 11 Conditional. The final pre-reset integration review read
`0de5c122393fa1a0a7ad9e4b5f973a2b122d461c`: the same 733 active IDs, 613
Proved, 108 Open and 12 Conditional. Those observations are historical,
not an assertion about current main after the reset.

No production source, graph or paper was edited by this reviewer. The four
retirements described here were reviewed independently; the root agent owns
the combined eleven-retirement integration and its final status accounting.

## 1. Four endorsed retirements

| Original Open action | Deduction retained in the chosen proof |
| --- | --- |
| `continuation-homotopies--composition-coherent-corrections` | Pointwise Newton on the original full sources, then the existing generic moving-source C0 continuity theorem |
| `continuation-homotopies--end-breaking-coherent-corrections` | The same Newton construction on the original one-phase slice with the original homotopy displacement; the generic theorem handles the moving phase |
| `continuation-maps--breaking-slice-closeness` | Same-reading normalization, whole-square preglue closeness, original weighted coordinates, phase identity and native-zero readback |
| `collar-coverage--disc-slice-closeness` | Same normalized disc readings, whole-square preglue closeness, original measured coordinates, original slice identity and actual residual realization |

These are deletions of duplicate application work, not status promotions.
All original geometric producers remain active. Complete old records must
be preserved in history. At surviving consumers, substitute the original
prerequisite unions and identify the same globally chosen correction
family from the generic deduction; do not make a new choice independently
in each consumer.

The two Newton retirements require the three openly documented contract
corrections in Section 3. They are not valid if the previous underspecified
continuity wording is silently retained.

## 2. Two generic Newton applications

### Existing generic mathematics

The pointwise theorem is
`JainFirst.StripGluing.exists_unique_zero_in_slice`, in
`JainFirst/StripGluingNewton.lean`.

The exact parameter-continuity theorem is
`JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero`,
in `JainFirst/Unconditional/TrineCoherentCorrections/Newton.lean`.
Its namespace does not restrict its statement to a trine geometry. It is
an abstract theorem for arbitrary moving Banach sources, fixed-source
gauges, actual norm readers and finite-dimensional phase functionals.
It requires joint C0 continuity at the selected base zero and no continuity
of the centre derivatives or chosen right inverses in the neck.

The earlier audit read its existing native application
`StageCoherentCorrections.CoherentMember.base_carried_continuousAt`, in
`JainFirst/Unconditional/StageCoherentCorrections/Continuity.lean`.
The complete source audit and `TrineCoherentCorrections/Audit.lean` already
recorded this abstract theorem as accepted supporting mathematics, with
the standard recursive axioms. Reusing it does not claim that the actual
H-family analytic inputs have been formalized.

### Exact original analytic inputs

For each retained member and physical neck R, let E_R be its original
weighted state source, let F_R:E_R -> Y be the original restored equation,
and let D_R be its derivative at zero. Retain the actual weight, target
measure, boundary trace planes, physical residual offset and chart region.
For end breaking, E_R is the original X_R x R after the already required
moving-boundary trivialization, with the original real displacement sigma.

The uniform-inverse producer gives an inverse Q_R with norm at most M:
D_R Q_R=id. For composition D_R is an isomorphism on the entire source, so
Q_R has full range. For end breaking the restriction to K_R x R is an
isomorphism, and Q_R means its inverse included in E_R. Its range is
exactly K_R x R, where K_R=ker(lambda_R) is the original physical phase
kernel. No source gauge is assumed to preserve that kernel.

The nonlinear producer supplies an original common ball of radius rho_0
and a nonnegative constant L such that its remainder N_R satisfies

    ||N_R(x)-N_R(y)|| <= L (||x||+||y||) ||x-y||

on that ball. The residual producer supplies
`||F_R(0)|| <= C exp(-kappa R)` for kappa>0. Constants initially indexed
by the configuration can be replaced by a common minimum or maximum
because the retained configuration carrier is finite. The configurations
are the original matched K1/K2 rigid solutions or the original pairs
(v,w,tau0); no unbounded additional family is substituted.

### One retained family of zeros

First fix the common C0 pulled-domain radius rho from Section 3. Choose
one positive Newton radius r smaller than rho and rho_0 and such that
`4 M L r < 1`. Raise one common neck threshold until
`M C exp(-kappa R) <= r/2`. The pointwise generic theorem yields the unique
zero in the closed r-ball and the prescribed range of Q_R, with

    ||x_R|| <= 2 M ||F_R(0)|| <= 2 M C exp(-kappa R).

Raise the same threshold once more, if necessary, so all these zeros lie
strictly inside the ball, for example with norm at most r/2. Choose the
family once over the entire retained finite carrier and admitted ray.
The inverse is unique on its prescribed source, and zero uniqueness
identifies every subsequent use with this same choice. Restricting to a
later common ray preserves the family; it does not authorize a new family.

### Parameter continuity on the same sources

At a base neck a use the original local gauge g_R:E_a -> E_R. The original
weighted raw-jet reader supplies a fixed-space reader whose norm is
exactly `||g_R x||`; its operator-norm continuity is supplied by the
source-gauge package. The inverses of g_R are locally bounded. No
isometry or replacement norm is assumed.

For composition take the finite-dimensional phase space to be zero. The
phase map is zero, surjective onto that space, and the range of Q_R is
the whole E_R.

For end breaking extend g_R by the identity on sigma and put
`Lambda_R(y,sigma)=lambda_R(g_R y)`. The original phase-slice producer
requires dual-norm continuity of this pulled phase and nonzero lambda_a,
hence surjectivity onto R. The original inverse range is exactly its
kernel after transport. These facts give the generic theorem's two range
conditions as well as continuity and base surjectivity of Lambda.

The generic theorem itself constructs nearby comparison points in the
moving phase kernel through a finite-dimensional right inverse at the
base. Consequently no new phase-kernel equivalence theorem and no
continuous family of inverse operators must be formalized. For intuition,
with ell_R=lambda_R o g_R and ell_a(v)=1, the correction

    P_R(x)=x-(ell_R(x)/ell_R(v))v

sends ker(ell_a) into ker(ell_R) near a. This formula explains the moving
slice step but is not a separate new proof obligation.

Joint C0 continuity of the pulled equation at the selected base zero is
now sufficient. The same quantitative contraction estimate gives

    ||x_R-z_R|| <= 2 M ||F_R(z_R)||,

where z_R is the transported base zero, adjusted into the original moving
slice when necessary. The right side tends to zero. The actual norm
reader and locally bounded inverse gauge give continuity in the retained
base source. This includes the relative endpoint of the admitted neck ray.

No transformed quadratic estimate is needed: the generic theorem uses
the original moving-space bounds throughout. No neck derivative of the
equation, operator-norm continuity of D_R, or continuity of Q_R is used.

## 3. The three explicit contract corrections

### Why the old wording was insufficient

Both H equation-continuity actions previously supplied, after each base
neck a was chosen, some radius rho_a on which a continuity statement held.
Nothing guaranteed that the selected zero x_a lay in that ball. An
exponentially small zero does not repair this: the unspecified radius
rho_a could shrink faster on the unbounded ray. One must openly supply a
common domain containing the selected zeros.

The end-breaking source-identification action additionally said only
that the coefficient fields and first derivatives were continuous in R,
without specifying the bounded-function topology or both forward and
inverse fields. Pointwise continuity is insufficient for the strong-source
norm-reader hypothesis. Its intended exact topology must be stated.

### Correction 1: composition-equation-continuity

For the SAME retained finite family of composition pairs, original
equations, weight and source gauges, there are a threshold N and a radius
rho>0, chosen before the pair b and base neck a, such that for every b and
a>=N the following holds. After restricting the original gauge
g_(b,a,tau) to an open neighbourhood J of a in the admitted neck ray,

    (tau,y) -> F_(b,tau)(g_(b,a,tau)y)

is jointly continuous on J times the closed rho-ball in the original
fixed source at a, with values in the retained original L4 target
realization and norm. Every image state lies in the original coordinate
region, and g_(b,a,a)=id. Choose the later Newton radius strictly smaller
than this common rho. State differentiability and the uniform quadratic
remainder remain with their original producers.

### Correction 2: end-breaking-equation-continuity

For the SAME retained finite family of end-breaking configurations,
original equations, weight and source gauges, there are a threshold N and
a radius rho>0, chosen before e and base neck a, such that for every e and
a>=N the following holds. After restricting the original state gauge
g_(e,a,R) to an open neighbourhood J of a in the admitted neck ray,

    (R,(y,sigma)) -> F_(e,R)(g_(e,a,R)y,sigma)

is jointly continuous on J times the closed rho-ball in the original
fixed source X_(e,a) x R, with values in the retained original L4 target
realization and norm. Every image pair lies in the original joint
coordinate region and original sigma interval. The gauge is the identity
on sigma and is the identity at R=a. Choose the later Newton radius
strictly smaller than this common rho. State differentiability and the
joint state/sigma quadratic remainder remain with their original producers.

These two statements remove the previous unnecessary requirement of
continuity of state derivatives as the neck varies. They are C0 equation
statements only; physical tube-readout continuity remains separate.

The common pulled ball must allow for nonisometric gauges. At each base,
continuity of the actual raw-jet reader and the identity base gauge allow
the existing neighbourhood to be restricted so the gauge norm is at most
2. Taking rho no larger than half the retained original nonlinear radius
then keeps all image states in that original ball. This restricts an
existing gauge, without selecting another one. At the selected base zero,
the strict bound `||x_a|| < r < rho` turns continuity on the product with
the closed rho-ball into the ambient `ContinuousAt` used by the theorem.

### Correction 3: end-breaking-source-identifications

Retain the original gauges, original completed trace sources and identity
at the base. Explicitly require the forward and inverse coefficient fields
and their longitudinal and transverse first derivatives to be continuous
in R in the bounded-function norm, as in
`ContinuousWeightedSourceGaugeFamily`. These are its six coefficient
profiles. The induced original weighted raw-jet readers are consequently
continuous in operator norm, and inverse source gauges are locally bounded.

The existing sources `TrineSpatialGluingGaugeFamilyOperators` and
`ContinuationCoherentCorrections/GaugeContinuity` derive the reader and
local inverse bounds from this exact package. The source-gauge construction
itself stays Open. The correction specifies the topology required by the
strong-source continuity conclusion; it supplies no new actual H gauge.

All three corrections must be recorded with full before/after statements
and unchanged statuses. They are not silent hypothesis additions or
stand-ins for the unconstructed geometric inputs. No physical readout is
added to either C0 equation action. The prior review checked that each
equation-continuity action had only its coherent-correction action and
regional value-uniqueness action as immediate users; no surviving use
required the discarded derivative continuity in the neck.

## 4. Continuation slice-closeness assembly

Original prerequisites of
`continuation-maps--breaking-slice-closeness` were:

1. `continuation-maps--breaking-phase-normalization`;
2. `continuation-maps--breaking-preglue-closeness`;
3. `continuation-maps--breaking-nearby-coordinates`;
4. `continuation-maps--breaking-native-zero-readback`;
5. `continuation-maps--breaking-phase-slice`.

Fix the original broken configuration, original sequence and supplied
normalized readings. Phase normalization supplies original necks R_n
tending to infinity and zero physical phase. Whole-square preglue
closeness supplies distances d_n tending to zero to the SAME U_(b,R_n).
The original nearby-coordinate theorem supplies y_n in its original
weighted source and coordinate region, with literal physical readout
equal to the given native strip and `||value(y_n)|| <= C d_n`.

The same physical phase pullback identity gives lambda_(R_n)(y_n)=0.
The actual native-zero readback gives F_(b,R_n)(y_n)=0. Given any positive
value tolerance and any neck bound, these conclusions hold eventually
with the requested tolerance and threshold. No new subsequence,
normalization, source, neck, phase or correction family is selected.

This is not a C0-to-Sobolev-smallness inference. It gives the original
regional weighted state and small VALUE norm needed by the downstream
regional uniqueness action. The required analytic coordinate membership
is already supplied by the nearby-coordinate producer.

At the last pre-reset upstream review, whole-square preglue closeness
had become Conditional. Its unchanged geometric conclusion is proved
from the original same-witness phase-normalization and index-one broken
convergence (including total energy). Those two conditions and its
Conditional status must be retained exactly. The retirement remains a
valid direct application and does not close either of those inputs.

## 5. Disc slice-closeness assembly

Original prerequisites of `collar-coverage--disc-slice-closeness` were:

1. `collar-coverage--disc-slice-normalization`;
2. `collar-coverage--disc-slice-preglue-closeness`;
3. `collar-coverage--disc-slice-coordinates`;
4. `nonlinear-estimates--disc-face-sections`.

Keep the translations and scales of the original normalization. The
accepted whole-square preglue-closeness theorem explicitly accepts those
supplied normalized readings, so their distance to the SAME retained
preglue tends to zero at those SAME scales. The accepted original
measured-coordinate theorem gives y_n in that weighted face source and
coordinate region, with literal tube readout and a value norm controlled
by that distance. Hence the value norm tends to zero.

The retained physical normalization pulls back to the original kernel
K_epsilon by the identity required in the original disc slice construction
and inverse. The native strip equation, read through the actual restored
physical residual of `disc-face-sections`, gives F_epsilon(y_n)=0. This
uses the original equation realization, not the converse of a forward
recovery theorem. All prescribed tolerance and scale bounds now hold
eventually on the same normalized readings.

Again no small weighted Sobolev norm is inferred from uniform closeness.
The same regional weighted membership, value control and phase are
supplied by the retained original parents. Retire only the assembly
action; retain its normalization and all coordinate/physical-equation
prerequisites and preserve the original marked disc and attaching point.

## 6. Rejected shortcuts

### H regional value uniqueness

Keep `composition-value-uniqueness` and `end-breaking-value-uniqueness`.
Their inputs assume small uniform values, and small sigma at end breaking,
at an arbitrary point of the original coordinate region. The available
nonlinear parent only estimates remainders on a small STRONG source ball.
`Polygon.Close.norm_le_of_zero_of_apriori` additionally needs a regional
value-controlled remainder estimate. The ordinary/disc version had an
actual same-source regional measured estimate; no corresponding H
attachment was established in this audit. Its construction cannot be
hidden by deleting either value-uniqueness action.

### H native physical continuity and source identifications

Keep both H native-continuity actions and both source-identification
actions. The existing theorem
`ContinuationEquationContinuity.continuous_actualSourceGaugeValues`
gives continuity of the actual bounded value readers for arbitrary
original tubes under the retained source-gauge family. That half needs
no additional compact feature or projector construction.

But `ContinuationEquationContinuity.continuous_familyNativeMap` also
requires one FIXED smooth physical readout with exact tube-readout
identity and continuous actual feature maps. The current H uniform-frame
contract only retains bounded compatible tubes and spliced transports;
the neck-frame contract lists preglue, transport and first core-jet
continuity. Those centre/linear data do not determine all higher-order
state dependence of the tube. A bounded nonlinear state-squared term
with a discontinuous parameter coefficient illustrates the missing
control. No fixed H readout identity was located in the original contract.

For end breaking the actual readout is T_(e,R,sigma)(x), so joint R/sigma
control is additionally essential. Continuity of the sigma=0 preglue
does not supply it. Do not combine this physical readout task with the
corrected equation C0 task. The independently reviewed source-gauge
constructor `sourceGaugeFromFeatureJets` is useful only after its exact
compact actual feature carrier, trace and jet inputs are actually present.

### Composition recovered native index

Keep `continuation-homotopies--composition-recovered-index`. The Banach
perturbation part follows from the quadratic remainder and a small state,
using the existing norm-derivative and Neumann inverse lemmas. However,
`ContinuationBreakingIndex.NativeSection` and `.NativeIndex` explicitly
construct only the recentered fixed-datum coefficient section and leave
its identification with `RetainedNativeChart.stateLinearization` in the
original H atlas as separate work. The current H parents do not supply
that attachment. No separate current end-breaking-recovered-index node
was present in the last pre-reset snapshot.

### Kernel contained in image instead of square-zero

The algebraic route is sound and already formalized in
`RawStripExactness.lean`, `RawFiniteStageCountEndpoint.lean` and
`RetractedEdgeComparison.lean`. A block triangular operator needs only
the cross identity d_U a+a d_W=0 to propagate ker(d) contained in image(d).
A chain retract transfers this predicate without assuming d squared zero.

This does not identify independently selected native matrices. The prior
exact audit found genuine additional compact outgoing attachment,
endpoint regularity and counted one-sided retract obligations. Current
H contracts cover the cylindrical based round trip, not every required
compact based U/O/T comparison. The protected base product Hamiltonian,
terminal zero Hamiltonian and outgoing Hamiltonian-image branes block
a blanket literal-identification shortcut. Local vertex curvature and
disc-face analysis remain necessary.

The earlier migration removed three Open records, but pair-square had
already been retired by the present baseline. Simply repeating it could
therefore remove only two currently obvious Open records while adding
real compact-comparison work and broadening many H contracts. No net
reduction was established by that route. It would also require changing
the terminal claim to direct intersection: a cohomology-nonvanishing
claim cannot silently survive if square-zero is no longer constructed.

## 7. Preserved pre-reset integration facts

The final pre-reset endpoint comparison from 188fe609 to 0de5c122 found
no active ID additions or removals and only these node changes:

- `continuation-maps--breaking-preglue-closeness`: Open to Conditional,
  adding its explicit conditions, source list and acceptance evidence;
- `cylindrical-continuation-energy`: Open to Proved, changing only status,
  source list and evidence, with the original statement and assumptions.

All eleven root-selected retirements remained Open and all three
corrected continuity/source-gauge records were unchanged upstream.
The planned combined result on that snapshot was 722 active nodes,
613 Proved, 97 Open and 12 Conditional: eleven fewer unfinished actions
than the then-current 120. That arithmetic must be rerun on recovered
current main; it is not a post-reset verification.

Upstream evidence groups to preserve were
`continuationNativeContinuity440d`, `continuationPreglueCloseness69a1`,
and `cylindricalContinuationEnergyF3f9`, with their accepted source-bound
receipts. The fixed-K native-continuity support did not restore its
previously retired node and did not prove the missing H readout.

The prior paper review approved the generic Newton proof, the definition
of closed labelled cone classes, the tagged boundary topology and the
cofinal-ray argument. It requested a neighbourhood basis consisting of
the tag TOGETHER WITH a collar tail, and common-radius selection before
the Newton radius. The root applied those refinements before reset.
An upstream four-line convention clarification identified formalization
Hamiltonian K=-H and positive/negative `input`/`output` endpoints. Preserve
that concrete mapping when recovering the revised convention paragraph.

## 8. Required recovery verification

Before using this reconstruction as publication evidence, reread the
rebuilt exact generic theorem and the fourteen affected node records,
compare them with these premises, verify the same dependency choices,
rerun active and unfinished counts, preserve peer source audits, and
regenerate the final manuscript/hash/page references. Those steps are
not asserted completed by this reconstructed report.
