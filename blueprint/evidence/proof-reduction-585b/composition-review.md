# Composition estimates from one native coefficient representation

Reviewer/author: dependency-reduction subagent, 11 December 2026.
Baseline: `94a881902930039e96e6d5ed204459e23ccf530f`.

## Decision and exact count

Replace the two independent Open applications
`continuation-homotopies--composition-nonlinear-remainder` and
`continuation-homotopies--composition-value-uniqueness` by one Open
construction, `continuation-homotopies--composition-common-coefficients`.
The proposed construction represents the original equations by one smooth
finite-dimensional coefficient map on a compact set of backgrounds. It
does not ask for either of the retired estimates. The existing generic
theorems listed below derive both estimates from that representation.

This changes **two unfinished actions into one**, a net reduction of one.
It does not claim that the original composition frames, inverses, coordinate
recovery, equation continuity, or this new coefficient representation have
already been constructed. On the reviewed main alone this would change
61 Open + 1 Conditional to 60 Open + 1 Conditional. The independent ten-row
reduction in `proof-reduction-0afad` is not counted here.

The new node is deliberately explicit. The exported fixed-continuation
frame construction cannot simply be called at every neck and then be
assumed to give one common coefficient datum. Its ordinary moving wrapper
uses one continuation datum and one-way moving clock; the existing relative
moving coefficient theorem is local about a finite neck. Neither is the
required common representation for all composition necks.

## Proposed single construction

Keep the originally selected graph, stage, continuation data, relative
parameter, positive weight, full endpoint chords, composition pair and
original pregluing representative. Write `T_b,tau` for its originally
chosen spatial tube, `r_b` for the common radius supplied by the existing
uniform-frame construction, `E_b,tau` for its original weighted completed
source, `Q_b,tau` for the original restored equation, and `e_b,tau` for the
original weighted physical residual of the preglue. The source planes may
vary with `tau`.

The construction is one representation of that family: for each pair `b`,
construct a finite-dimensional real normed coefficient space `Z_b`, a
compact subset `K_b` of an open set `U_b`, and smooth maps

```
G_b : Z_b x X -> ContinuousLinearMap R X X
F_b : Z_b x X -> X
```

on `U_b x ball(0,r_b)`, together with the actual bounded background readers
`beta_b,tau : R^2 -> Z_b` taking values in `K_b`, such that on the original
full coordinate region

```
Q_b,tau = T_b,tau.spatialOffsetSection
  beta_b,tau U_b G_b F_b e_b,tau.
```

The equality is of the original restored completed equation, and therefore
includes its actual derivative at zero. The `G_b` and `F_b` readbacks must
be the native principal and zeroth coefficients of the original `H_tau`
in that same tube. Keep the original radius, trace planes, source and L4
target norms, complete endpoint paths, physical moving boundary, and
nonzero offset. The coefficient space and compact set are fixed before
`tau`. No estimate, inverse, zero, source-smallness, native-map equality or
continuity in the neck is supplied as a replacement hypothesis.

An implementation may output the stronger existing
`ContinuationBreakingFrames.FixedCoefficients` record and faithful
`FramedSectionAt` views of the original tubes. That record also carries
frame and readout fields not used in the two deductions. The smaller
representation just stated suffices, using the lower-level tube theorems;
there is no reason to introduce an additional obligation solely for that
stronger wrapper. If using the stronger record, `tube`, `sectionMap`,
`offset`, the source planes and `tube.radius` must be literally the original
ones, not newly chosen equivalent objects.

The original uniform-frame action is existential and currently Open.
Its physical tube is chosen once, before the correction family. The
natural common-readout construction is an available way to make that
initial choice. This proposal never reselects an already retained tube or
correction, and never claims that an arbitrary unrelated neckwise tube
choice automatically has a common smooth coefficient presentation.

## Why the remaining construction is concrete

For `tau >= 1`, let `alpha = relativeScale tau = exp(-tau)`. The selected
relative direction is fixed. The original Hamiltonian, with the original
sign convention, is

```
H_tau(s,t,p) = H_A(t,p)
 - P_plus(b_plus)(s+tau,t,p) - alpha P_plus(c_plus)(s+tau,t,p)
 - P_minus(b_minus)(s-tau,t,p) - alpha P_minus(c_minus)(s-tau,t,p).
```

`data_hamiltonian`, `translatedData_eq_perturbHamiltonian`, and linearity of
the original perturbations give this formula. The two relative terms do
not vanish at a finite neck and must be retained. The whole almost complex
structure is exactly that of `A`, by `translatedData_sameComplexStructure`.

Use the two *coefficient readers*

```
l_plus(s,tau) = continuationBoundedLength 1 (s+tau)
l_minus(s,tau) = continuationBoundedLength 1 (s-tau).
```

This is not a reparametrization of a solution or of its derivatives.
The original perturbations vanish on `s <= 0` and `s >= 1`.
The bounded reader equals its argument on `[-1,1]`, remains in the same
constant-coefficient tail outside that interval, and is constant beyond
`[-2,2]`. Hence the Hamiltonian formula remains exact after replacing the
two longitudinal coefficient arguments by these bounded readers, at every
displaced target point. Differentiating this exact identity preserves the
native Hamiltonian vector field and the physical residual.

The original round-trip boundary clock is

```
kappa_tau(s) = beta(s+tau) - beta(s-tau),
beta = Real.smoothTransition,
```

or its prescribed reverse orientation. It lies in `[0,1]`. It too is read
exactly by the bounded clocks because `beta` is constant off `[0,1]`.
Its first source derivatives are uniformly bounded, as are those of each
bounded reader. The relative scalar `alpha` lies in `[0,1]` and has zero
source derivative. The already proved
`shiftedParameter_mem_compact_segment` gives the same compactness directly
for both original Hilbert parameters; no bounded ball in the full Hilbert
space is declared compact.

Combine these finitely many scalar features with the original straightened
preglue and its certified frame. The original uniform-frame construction
supplies the common physical image/frame bounds and first-jet bounds.
The natural fixed-boundary tube readout, followed by the actual planar
shear at `kappa_tau`, provides a common finite-dimensional readout. Applying
the native coefficient formulas to that readout, the original autonomous
structure, and the displayed Hamiltonian gives the candidate `G_b,F_b`.
The compact feature/jet carrier lies in a single open coefficient domain
after the initial tube radius is chosen. The existing
`exists_uniformCoefficientDomain` is the appropriate finite-dimensional
domain lemma.

What remains to formalize is precisely the faithful attachment of those
formulas to the same original composition tubes: compact backgrounds,
smooth coefficient maps on the full originally chosen fibre ball, their
native readbacks, and the exact restored equation equality. These are the
fields of one coefficient representation. They are **not already proved**
by citing a fixed-K or local finite-neck wrapper. No additional generic
quadratic or small-value argument remains after this attachment.

## Exact deduction of the nonlinear remainder

Fix `b`, and suppress it in the notation. Compactness and smoothness give
one `L >= 0` such that `G` and `fiberHadamardFactor F` are `L`-Lipschitz in
the fibre on `ball(0,r/2)`, at every background in `K`. This is exactly
`Floer.V4.exists_spatialSplice_fibre_lipschitz_of_compact`.

At the original nonnegative weight, the existing
`SpatialStripTube.exists_uniform_spatialStripTube_value_norm` gives one
`C_value > 0` before the neck and before the varying source planes, with

```
norm(T_tau.fullBoundedValue) <= C_value.
```

Choose `rho = r / (4 C_value)`. Then `C_value rho = r/4 < r/2`.
The existing
`StageGluing.Nonlinear.Estimate.spatialOffsetSection_quadratic_of_subBall`
applies to the exact original tube and offset at every neck. It concludes
that the closed `rho` source ball is in the original coordinate region
and that

```
norm(N_tau(x)-N_tau(y))
  <= (2 L C_value) (norm(x)+norm(y)) norm(x-y),
N_tau(x) = Q_tau(x)-Q_tau(0)-fderiv Q_tau(0)(x).
```

All constants depend on the common representation and original weight,
not on the neck. The result uses the actual derivative of the restored
equation. Its proof explicitly preserves an arbitrary, generally nonzero
offset; it does not pretend the preglue solves the equation. For uniformity
over the finite configuration carrier use
`ContinuationBreakingNonlinear.exists_uniform_of_finite`.

The higher-level `exists_fixedRemainderConstants` confirms the same
quantifier order: it chooses the constants from `A,delta` first and only
then quantifies over *any* continuation datum, branes, ends and centre.
No fixed-datum restriction on the composition family is needed for this
statewise estimate.

## Exact deduction of small-value uniqueness

Use the original uniform inverse `Qinv_tau` on the entire original source;
composition has no phase slice. Its bound is the unchanged `M`. The
original coherent correction `x_tau` is kept fixed. No different zero is
selected.

For a regional state `y`, the existing
`ContinuationBreakingValueUniqueness.norm_spatial_offset_remainder_le_value`
gives

```
norm(N_tau(y)) <= 2 L norm(value_tau(y)) norm(y)
```

whenever the coordinate values lie in `ball(0,r/2)`. This is a value-form
estimate on the entire original coordinate region. It does not require
that `y` have small weighted source norm.

Choose a positive `nu < r/2` with `4 M L nu <= 1`; for example

```
nu = min (r/4) (1/(4 M L + 1)).
```

For every original zero `y` with `norm(value_tau(y)) <= nu`, apply
`norm_le_two_inverse_centre_of_value_remainder`. Since the inverse is
defined on the entire source, its range is the entire source. This yields
the exact quantitative clause of the original action:

```
norm(y) <= 2 norm(Qinv_tau(Q_tau(0))) <= 2 M norm(Q_tau(0)).
```

To identify `y` with the *same* supplied correction, the projected
residual tends to zero by
`norm_inverse_centre_le_of_quadratic` applied to that correction:

```
norm(Qinv_tau(Q_tau(0)))
  <= norm(x_tau) + M C_quad norm(x_tau)^2 -> 0.
```

The original coherent producer already supplies `norm(x_tau) -> 0`.
Thus, after raising only the neck threshold, both `x_tau` and `y` lie
in one fixed source ball on which `2 M C_quad radius < 1`.
`eq_of_zeros_mem_range_of_quadratic` then identifies them. This argument
does not add a centre-derivative bound, a new residual-decay assumption,
a norm-smallness premise on the unknown zero, or a uniqueness predicate.
The old equation-continuity input is preserved because it belongs to the
unchanged coherent correction construction, even though no continuity
is needed by this pointwise deduction.

For all composition pairs together,
`ContinuationBreakingValueUniqueness.exists_common_constants` combines
the finitely many positive tolerances and thresholds without identifying
different source spaces, coefficient sets, original inverses or corrections.

## Dependency changes and preserved original contracts

The new action depends on the original composition preglue,
preglue-error and uniform-frame actions. The preglue-error dependency is
preserved even though its quantitative decay is not used to obtain the
common coefficient representation. This preserves the complete ancestry
of the retired nonlinear estimate rather than silently dropping a
supplier used by coherent correction consumers.

Replace the nonlinear-remainder prerequisite at its surviving consumers
by the new coefficient action. Replace value uniqueness by the new
coefficient action and its original uniform-inverse and
equation-continuity prerequisites. Before applying any graph reduction,
preserve the complete original assumptions of the two retired rows and
the exact correction-family scope at every final surviving consumer.
The original rows and their evidence belong in the archive.

On the inspected main the nonlinear estimate is used by composition
physical jets, native continuity, and value uniqueness. Value uniqueness
is used by composition coverage. If an independently reviewed migration
has already retired native continuity or coverage, transport the complete
deduction and original assumptions to their actual surviving consumers;
do not resurrect a retired action or count it a second time.

No status promotion is proposed. The new coefficient construction and
all unchanged native producers remain Open.

## Further candidates deliberately retained

The common coefficient maps give uniform smoothness in their finite
arguments. They do not by themselves prove continuity in `tau` of the
actual background readers. In particular, the existing
`composition-neck-continuous-frames` statement names preglue first jets
and transport matrices, but does not explicitly identify every first
spatial derivative of those transport matrices needed by the complete
coefficient background. An arbitrary source-gauge family is not an
identity with the physical frame jets.

The original weighted offset also requires its exact local support and
readback to prove L4 continuity. At a fixed base neck the two translated
windows lie in a bounded common interval, which makes the needed estimate
plausible, but that attachment is not a conclusion of the new coefficient
construction. Therefore `composition-equation-continuity` and
`composition-source-identifications` remain unchanged. The fixed-K local
C1 wrapper, which can choose a source radius depending on the base neck,
is not substituted for the original common-radius H continuity contract.

The end-breaking estimates also remain unchanged. Their source contains
the homotopy displacement `sigma` jointly with the state. The statewise
spatial-section theorems above do not establish the necessary joint
parameter estimates merely by renaming the source.

## Validation boundary

All cited generic declarations and their material hypotheses were read
at the pinned main. `composition-source-bindings.json` contains exact
paths, declaration lines and SHA256 hashes. The proposal adds no Lean
source and claims no new compiler run. It is an independently reviewable
proof-route replacement with an explicit one-action residual
construction, not a declaration that the composition geometry is complete.
