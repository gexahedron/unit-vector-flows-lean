# Original ordinary coefficient drift on the actual continuation splice

**Status: UNCOMPILED; independent source/API review pending.**

This is a source-only follow-up for action
`continuation-maps--breaking-sliced-inverse` (#213). It adds five
public theorem candidates and one definition, with no private helpers.
It changes no production root, contribution manifest, workflow,
controller, old candidate or paper text.

## Concrete result

Let `C` be the same original
`CompletedPhysicalSection G φ axes u δ` and let `T` be the literal
negative or positive continuation breaking frames. For each sign, the
candidate derives one recovery map `Q`, a rate `rate > δ`, a positive
constant `B`, and a sufficiently large neck threshold, before every
admissible `R` and `hR : T.start ≤ R`.

For almost every `z` in the open strip, on the actual width-two splice
window, put

- negative: `q = z + (R, 0)`, `ξ = Q(χ_C(q), e_R(z))`;
- positive: `q = z - (R, 0)`, `ξ = Q(χ_C(q), e_R(z))`.

Here `e_R` is the actual ambient difference between the preglue and the
translated original ordinary component. It is not an assumed error
field.

The conclusion retains all of the following information from the
recovery construction:

1. `ξ(z)` lies in the ball of the **original** `C.tube.radius`.
2. `(χ_C(q), ξ(z))` lies in the original geometric coefficient domain.
3. `C.tube.tube(q, ξ(z))` is exactly the centre of the literal
   `T.frames R hR`.
4. This physical equality holds as a full source germ near `z`.
5. The recovered coordinate field is locally smooth at `z`.

The new conclusion compares the full finite coefficient first jet at
this recovered state with the actual coefficient of the original
completed ordinary centre operator:

```text
‖ordinaryFiniteFirstJet C q (ξ z) (Dξ(z)(0,1)) j
    - sectionCoefficient C q j‖
  ≤ B * exp (-(rate * (R / 2))) * ‖j‖.
```

The quantifier over `j` covers all three independent raw variation
slots. The constants precede every neck and every admissibility proof.
The ordinary shifts are exactly `+R` and `-R`. No continuation
component shift is introduced.

## What the finite symbol contains

For the original principal coefficient `G`, zeroth residual `H`,
background `a`, displacement `x`, transverse state derivative `tx`
and raw jet `j = (j₀, jₛ, jₜ)`, the definition is

```text
jₛ + G(a,x) jₜ
   + (D G(a,x)[(0,j₀)]) tx
   + D_x H(a,x) j₀.
```

The third term is retained. It is not removed because the represented
map is a preglue, and no equation or vanishing residual is assumed at
the recovered state.

At `x = 0` and `tx = 0`, production
`SpatialStripTube.spatialCentreJetCoefficient_ae` identifies this
formula with `sectionCoefficient C`, almost everywhere on the actual
equation measure. Production
`SpatialStripTube.spatialLinearization_eq_centreJetOperator`
identifies that coefficient with the original `C.linearization`.
The candidate does not construct another operator or change the
weight, moving source planes, index, phase, or translation kernel.

## Proof structure

### 1. Uniform compact finite estimate

`exists_spatialCoefficientFirstJet_fiber_bound` takes the smooth
coefficient maps on an open product `U × ball 0 ρ`, a compact
parameter set `K ⊆ U`, and an auxiliary compact estimation radius
`0 ≤ r < ρ`.

The partial derivative

```text
D(a,x) = D_x H(a,x)
```

is smooth on the same product by the existing
`ContDiffOn.fderiv_right` API, with the same normalization used in
production `LocalHadamardFactor.lean`.

Production `exists_fiberDifference_firstJet_bound`, specialized to
zero parameter/displacement velocities, gives

```text
‖G(a,x) - G(a,0)‖ ≤ B_G ‖x‖,
‖D(a,x) - D(a,0)‖ ≤ B_D ‖x‖.
```

Compactness of `K × closedBall 0 r` bounds the full derivative
`D G(a,x)`. Expanding the actual four-term symbol and cancelling only
the common longitudinal slot gives a constant `B` such that

```text
‖L(a,x,tx)j - L(a,0,0)j‖
  ≤ B * (‖x‖ + ‖tx‖) * ‖j‖.
```

All three remaining terms are separately bounded, including
`D G(a,x)[(0,j₀)] tx`. There is no hypothesis asserting the desired
symbol bound, no global extension of the coefficients, and no
vanishing hypothesis for `H(a,0)`.

### 2. Apply only the original retained data

`exists_originalOrdinary_finiteFirstJet_bound` applies that estimate to

- the original `C.principal_smooth` and `C.residual_smooth`;
- `K = closure (range C.background)`, compact by boundedness and finite
  dimensionality;
- the original `C.background_mem` and `C.domain_open`;
- the unchanged domain radius `ρ = C.tube.radius`.

For the estimate alone it uses `r = C.tube.radius / 2`. This is a
compact subset of the existing chart, not a replacement chart or a
reduced region in the recovery theorem. The actual recovery still
lands in the original full tube and retains its original
coefficient-domain certificate. Exponential decay merely increases the
neck threshold until the already derived recovered displacement lies
in that auxiliary compact subset.

### 3. Attach the actual original-weight splice recovery

The negative and positive theorems use the exact frozen recovery
theorems from
[checkpoint d19f9d00](https://github.com/gexahedron/unit-vector-flows-lean/tree/d19f9d00f978e7f74ca47143b1fd4436cc43c908/docs/research/continuation-readout-retention-6e96/splice-recovery-candidate).

That package derives, from original matched endpoint jets and the
actual cutoff preglue,

```text
‖ξ_R(z)‖ + ‖Dξ_R(z)‖ ≤ B_state * exp (-(rate * (R / 2))),
rate > δ.
```

The operator norm bounds the transverse derivative at `(0,1)`.
Substitution into the finite coefficient estimate gives the new
exponential comparison. The centre coefficient identity is transported
to `z ± (R,0)` using only the existing measure-preserving translation
to transport almost-everywhere statements. This is not a claim that
translation is an isometry of the original weighted source completion.

## Explicit premises and unchanged identities

The final theorems specialize to finite-dimensional feature and
chord-coordinate spaces `F` and `X`, as in the preceding recovery
package. In particular, finite dimensionality of `F` supplies the
properness instance for `F × (Point →L[ℝ] F)`; the generic production
breaking-frame interface is stated using that properness instance.
This source candidate does not claim the more general interface.

Within that explicit setting, the geometric premises are the original
`T`, original `C`, `EndpointRateSupplier` at the same `δ`, and the
corresponding original `NegativeExactCollar` or `PositiveExactCollar`.
They take no new
neck-uniform norm bound, no assumed ambient error estimate, no assumed
off-centre coordinate, no replacement frame, and no zero residual at the
preglue.

Every neck-dependent field is constructed from the same original
ordinary component and the actual preglue. The background and coefficient
maps are the exact ones already retained by `C`.

## Scope limits and remaining comparison

This is the original ordinary **finite-coefficient drift** at the
recovered splice. It does not yet compare those coefficients with the
preglue's own frame coefficient.

The weaker type `CompletedPhysicalSection` does not by itself provide

```text
P.hamiltonian = (mixedStageRoundData axes).hamiltonian.
```

Production's off-centre identification with the literal geometric pair
first jet requires the associated height-vector-field identity.
That identity must be attached from the actual ordinary family datum.
This candidate neither adds it as an unexplained premise nor silently
assumes the geometric identification. The centre operator connection is
already exact from the retained finite section construction and does
not require this extra geometric attachment.

Full splice covariance still needs the actual off-centre change between
the original ordinary frame and the preglue frame, including its
source derivatives and the correction produced by the nonzero
physical residual. The frozen residual-reader estimates address one
such correction, but they are not imported or silently promoted to a
complete covariance identity here.

The recovered field remains regional and pointwise. There is no new
global `StripW1p` state, strip-boundary trace conclusion, cut/patch map,
completed inverse, index-zero assertion for the ordinary component, or
moving-endpoint adapter. The a.e. coefficient estimate covers the
literal open-strip equation measure; the earlier pointwise recovery
theorem remains available separately.

## Source/API validation and provenance

The two source files have been read against the pinned production
interfaces and the exact frozen recovery theorem signatures. The
generic derivative-smoothness and compact-bound proof patterns are
taken from the existing production APIs, and the symbol definition is
the actual production `spatialCoefficientFirstJet`.

No Lean executable, parser, build, audit, workflow, cache process, or
compiler acceptance claim is part of this checkpoint. The dependency
recovery package is itself explicitly uncompiled and still pending
independent review at this checkpoint. Source-level review and
byte-identity checks do not constitute compiler validation.

`PROVENANCE.json` records all candidate hashes, the frozen four-module
recovery dependency, and the key immutable production inputs. No
unrelated or frozen source is modified.
