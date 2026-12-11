# Fixed-index continuation energy from full-path asymptotics

Baseline: `3539678ad67262604df5af7835d8866d10b3833f`.
Candidate action: `continuation-maps--fixed-index-energy`.
Author: independent energy audit lane of campaign e08f. This is a mathematical
deduction and source review, not a new Lean compilation or acceptance of the
still-open actual-index attachment.

## Decision and the previously rejected route

The original action can be deduced without a new geometric hypothesis **provided
the retained actual-index supplier is applied at its original full scope,
including the compact fixed-boundary problems**. The deduction below proves the
missing compact physical-area comparison for complete, possibly nonconstant
Hamiltonian chords. It uses the already accepted all-order end asymptotics and
the existing normalization of area on arbitrary smooth labelled chains.

This goes beyond the moving-only reference-fibre argument recorded in
`proof-reduction-20261211-b3c/agents/continuation-index/continuation-index-audit-20261211-b3c.md`.
That audit correctly rejected applying
`HamiltonianImageContinuationClassArea.lean` to nonconstant full chords. Its
radial-cap theorem explicitly assumes constant whole end paths. The present
argument never applies that theorem and never replaces an original chord by its
value at a corner.

The new step is a smooth representative of the **difference of two original
same-end strips**. A common reparametrization makes both ends smooth; the two
vertical homotopy tracks cancel because the entire end paths agree. The
argument therefore needs neither an absolute index for an open class nor an
individual cap theorem for a nonconstant chord.

No index formula is proved here. The current
`cylindrical-comparison--actual-index-attachment` action, its genuine native
operator and compact/moving realizations remain unfinished and retain their
original scope. An implementation proving only the moving branch is insufficient
for this deduction's compact branch.

## 1. The compact same-end area comparison

Let `(M, omega)` be one of the original compact sphere-product ambients and let
`L0,L1` be its two original fixed smooth Lagrangian labels. Let `u,v` be original
native continuation strips, possibly for different interior continuation data,
with the **same complete** negative and positive chords `gamma_minus(t)` and
`gamma_plus(t)`. All selected geometric data and the original positive weight
are retained. The end-jet supplier gives, for each strip and each order, positive
exponential decay rates and bounds for every derivative of the difference from
these actual parametrized chords. These constants may depend on the strip.

Write `A(u)` for the integral of `u*omega` over the infinite strip. It is
absolutely convergent. In the compact ambient, the form is bounded in a fixed
smooth embedding; the longitudinal derivative is exponentially small at both
ends, and the time derivative is bounded by the smooth chord derivative plus an
exponentially small error. Thus the absolute area density is bounded on each
tail by `C exp(-lambda |s|)`. The middle is compact and smooth. This also supplies
the actual area limit in the existing finite-rectangle energy identity.

We prove

```
area([u] - [v]) = A(u) - A(v).                         (1)
```

The left side is the original closed labelled class, not a coefficient
evaluation or a class obtained by changing the endpoint paths.

### A smooth representative at infinity

For `-1 < r < 1` put

```
f(r) = r / (1 - r*r),
f'(r) = (1 + r*r) / (1 - r*r)^2 > 0.
```

This is an orientation-preserving smooth diffeomorphism onto the real line.
Compose the physical strip with `s=f(r)` and extend at `r=-1,+1` by the exact
paths `gamma_minus(t), gamma_plus(t)`. In each chart along a compact segment of
either chord, repeated chain rule expresses every derivative of the error as a
finite sum of an end derivative times products of derivatives of `f`.
Every such product has at most a finite-order pole at the relevant endpoint.
The all-order end-jet bound therefore gives, for each derivative order, a bound

```
C (1 - |r|)^(-N) exp(-c / (1 - |r|)) -> 0
```

for some `C,c>0,N`. The exponential dominates every such pole. All longitudinal
derivatives of the error consequently vanish at the added face, and all pure
time derivatives there are exactly those of the original chord. A finite cover
of the chord proves this uniformly in `t` on `[0,1]`. The extension is smooth up
to the four sides; no constant-chord assumption enters.

If the smooth-chain normalization is read using maps on open neighborhoods,
make one further **common** time reparametrization. Set

```
b(t) = exp(-1/t) for t>0, and 0 for t<=0,
rho(t) = b(t) / (b(t) + b(1-t)).
```

The denominator is positive everywhere. The map is smooth, is zero on
`t<=0`, is one on `t>=1`, and is an orientation-preserving diffeomorphism of
`(0,1)` onto itself, flat at both boundary points. Composing with `rho` and
extending constantly in the transverse direction gives smooth ambient maps on
a neighborhood of the square. Joint smoothness at the corners follows from
the preceding bounds, which are uniform in the original closed time interval,
and the flatness of `rho`. The two horizontal side curves lie in the same
original labels. Since these labels have their actual smooth embedded models,
their lifts are smooth as well. This covers different native smooth models of
the two labels through `areaEvaluationFamily_of_twoSmoothSides`.

### Exact preservation of the closed class

Rescale the longitudinal variable linearly from `[-1,1]` to `[0,1]`. In the
original compactification this defines a continuous increasing endpoint-fixing
map `theta:[0,1]->[0,1]`. The two new squares are

```
U(x,t) = u.map(theta(x), rho(t)),
V(x,t) = v.map(theta(x), rho(t)).
```

Use the common source homotopy from `(x,t)` to `(theta(x),rho(t))`, obtained by
linear interpolation in each source coordinate. On the lower and upper sides
the homotopy remains in `L0,L1`. On each vertical side its values are the same
for `u` and `v`, namely `gamma_minus` or `gamma_plus` composed with the same
interpolating time map. The standard prism identity applied to the difference
of the two homotopies has cancelling vertical terms. The horizontal prism
terms are precisely labelled side chains. Passing to the existing labelled
chain quotient yields

```
[U] - [V] = [u] - [v].
```

This is why only a closed difference is used. It would be unjustified to infer
the equality of each individual open class after an arbitrary time
reparametrization. The original signed two-triangle orientation is kept in both
squares, and the lower and upper side signs agree with
`ContinuationStrip.polygonClass`.

The equality of original labelled boundaries needed here is already the exact
theorem `ContinuationStrip.boundary_polygonClass_sub_eq_zero`; it permits
different continuation data and nonconstant complete chords. It asserts an
equality of actual chains, not merely an equality of scalar periods.

### Physical integral and the original area character

Apply the accepted smooth-chain normalization to the signed two-triangle
chain of `U` minus that of `V`, with their two signed smooth horizontal side
chains. `areaEvaluationFamily_of_twoSmoothSides` has **no condition that the
vertical sides be constant**. It evaluates this chain as
`integral U*omega - integral V*omega`. The two positive changes of variables
`s=f(r)` and `t=rho(tau)` recover `A(u)-A(v)`. Absolute integrability just proved
justifies passing to the entire open strip. Smooth artificial faces have
measure zero and introduce no area term. Together with the exact class
preservation, this proves (1).

The representative construction is uniform as a construction: the same `f`
and `rho` work for every positive exponential rate. It does not claim uniform
end-asymptotic constants across a moduli space. Such uniform constants are not
needed anywhere in this proof.

## 2. Fixed index gives equal compact areas

The retained actual-index supplier is used for the **same original native
state derivatives** at the fixed original weight, with the original complete
end chords:

```
ind(Du) - ind(Dv) = Maslov([u]-[v]).                  (2)
```

On the original compact graph-stage labels, the already established geometric
Maslov/degree and closed area/degree calibrations give

```
area(B) = pi * Maslov(B)
```

for every closed labelled class `B`. Hamiltonian-image labels retain the same
calibration under the original symplectic transport. No analytic index is
inferred from a scalar coefficient. If both indices equal the prescribed
integer `k`, equations (1) and (2) give `A(u)=A(v)`.

This uses only the relative formula. In particular it never asserts the false
absolute shortcut `ind(Du)=2*degree(u)` on an open endpoint fibre. Any endpoint
grading offset cancels within that same fibre.

## 3. The actual compact energy bound

Fix one selected original `K` and one complete ordered endpoint pair. The
accepted continuation identity reads, in the repository's curvature convention,

```
E(u) = A(u) + Hend(input,output) - integral curvature_K(u).
```

The original admissible-family curvature bound on the compact target gives
`|integral curvature_K(u)| <= Bcurv` before choosing `u`. A prechosen parameter
ball gives the existing constant `B0+B1*radius`; for a single already selected
member take any radius containing that same parameter. The endpoint integral is
the same for `u` and `v`. Hence, on a nonempty index-`k` fibre, choose one
reference `v` once and obtain

```
E(u) <= E(v) + 2*Bcurv.                              (3)
```

For an empty fibre use zero. This bounds the entire original fixed-index
carrier across all its realized classes; it assumes neither finite strip
count nor a pre-existing energy cutoff. Finite complete endpoint carriers and
the finite list of comparison problems in the fixed graph permit a maximum (or
a sum of nonnegative fibre constants) before the endpoint pair and strip are
chosen. The already accepted finite-fibre aggregation theorem implements this
elementary operation and makes no finiteness assumption on solutions.

## 4. The moving branch

For the identical original `selectedMoving` problem, the accepted
`selectedContinuation_energy_le_actualCollaredArea_on_ball` supplies one `B>=0`
with

```
E(u) <= area(actualCollaredClass(u)) + B.
```

The actual same-end relative index formula, the original intrinsic tangent
Maslov character, and the actual lower/upper monotonicity give equal collared
areas in a fixed-index fibre. Choose one `v` if the fibre is nonempty and use

```
max(0, area(actualCollaredClass(v)) + B).
```

The empty-fibre and finite-endpoint arguments are the same. The existing
physical-area theorem already includes the original collar, endpoint sewing
defect, curvature allowance and original graph degree normalization. None of
these are replaced by the larger coefficient-label class.

For the existing relative H family, the analogous accepted bound is uniform
over its original nonnegative necks and its prescribed parameter ball. If the
original H actual-index supplier is used across two independent finite necks,
the same reference-fibre argument supplies a neck-uniform fixed-state-index
bound. This observation does not remove any H index attachment and is not an
extra action retirement claimed by this report.

## 5. All nine original constructors

| Original `PaperContinuation` constructor | Area argument | End paths |
| --- | --- | --- |
| `ordinary` | Compact difference proof (1) | Original `Pminus/Pplus` full chords, all stages including the empty stage |
| `compactPhysical` | Compact difference proof (1) | Full original physical height-data chords |
| `compactFinal` | Compact difference proof (1) | Full original final-frame chords; constancy is unnecessary |
| `ordinaryToIncoming` | Compact difference proof (1) | Same ordinary and incoming physical endpoint paths |
| `incomingToOrdinary` | Compact difference proof (1) | Same paths in the prescribed reverse direction |
| `selectedCompact` | Compact difference proof (1) | Both original selected Q-member endpoint paths |
| `ordinaryToSelectedIncoming` | Compact difference proof (1) | Original P endpoint and selected Q endpoint |
| `selectedIncomingToOrdinary` | Compact difference proof (1) | Original reverse-direction endpoints |
| `selectedMoving` | Existing actual collared-area bound and relative Maslov attachment | Original moving full endpoints, both directions, unchanged retained member |

The compact argument is equation-independent once the actual all-order jets
and physical energy identity are available; it therefore covers all eight
compact constructors directly. The common end-jet supplier explicitly
transports back through the endpoint Hamiltonian flows to the original
unstraightened chord, so no change of end data is implicit in this table.

## 6. Dependency, accounting and verification limits

The four original direct suppliers are preserved:

1. `continuation-regularity`;
2. `continuation-analysis--fredholm`;
3. `cylindrical-comparison--actual-index-attachment`;
4. `cylindrical-continuation-energy`.

Their baseline transitive closure already contains `continuation-analysis--end-jets`,
the continuation data/energy identity, native class-area normalization, both
compact Maslov/degree calibrations, compact closed area calibration and the
actual collared class/Maslov producers. Inlining the deduction must preserve
that closure in each consumer. The all-order end jets must remain explicit in
the mathematical explanation; a mere C0 asymptotic assumption would not justify
the smooth representative used above.

At the baseline there are four direct consumers: end-complex comparison,
composition preglue error, index-one broken convergence, and the continuation
sliced inverse. Retiring this independent energy action and inlining its
unchanged suppliers would remove one Open action without changing any other
action's contract or status. No actual-index, class-conservation, gluing or
finite-count task is removed by this report.

This report contains the new full-path mathematical proof. It does **not**
assert that a specialized Lean theorem implementing the flat reparametrization
has been compiled; source anchors are exact-byte references to the accepted
generic ingredients. Acceptance as a proof-plan deduction requires independent
review of the smooth-extension and chain-prism argument above. If the project's
chosen accounting requires a specialized compiled wrapper before retiring such
a deduction, the action must remain Open until that wrapper is checked.
