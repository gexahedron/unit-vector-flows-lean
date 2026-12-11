# Independent review: the bubble-index numerical deduction

Date: 2026-12-11. Reviewed against the original active records on main
after PRs 313 and 314. Target:
`continuation-homotopies--bubble-negative-index`.
No Lean source or blueprint status was changed by this review.

## Verdict

**Accept retirement as a direct mathematical deduction**, provided the
integration retains both original continuation chain-index identities,
the actual area/Maslov calibrations, and the original parameter-index
supplier. This removes one separate Open action; it does not prove or
remove either chain-index action and does not promote a new Lean theorem.

The original target is expressly a numerical statement independent of
compactification existence. The conclusion follows from the still
required chain-index identities. It does not follow merely by citing
the same-ended actual-index attachment: the latter alone does not
identify a differently ended sewn chain's caps and endpoint terms.

## 1. The geometric statement being used

Keep the original graph, selected continuation data, full outer and
intermediate chords, retained weight, and original operator selections.
Write `k` for the index of the unbroken solution's fixed-parameter state
operator and `I` for the sum of the fixed-parameter indices of a matched
chain of remainder levels. Write `a` and `a_i` for their actual
geometric relative classes, with the original collars and caps when
the boundary moves.

A bubble remainder in this numerical assertion has geometric difference

```
a - sum_i a_i = sum_j inclusion_j(beta_j),
```

where each `beta_j` is the original disc or sphere class, transported
from its actual frozen brane to the common collared pair, and at least
one bubble is nonconstant. Constant components contribute zero.
This is the geometric meaning of a remainder obtained by deleting
bubble components. It is not a definition of an integer from the
coefficient weights, and it is not an assertion that arbitrary
extracted maps already satisfy this equality.

**The surviving limit-class actions must still prove this equality for
the actual extracted configurations.** This numerical deduction does
not replace that application or the energy/compactification work.

For fixed `K`, apply
`continuation-maps--chain-index-identity`. For the selected relative
family, apply
`continuation-homotopies--parameter-chain-index-identity`, including
its two-continuation-level case at infinite neck. Their actual original
conclusions give

```
k - I = mu(a - sum_i a_i) = sum_j mu(beta_j).
```

The equality uses the geometric determinant Maslov character on the
same relative group. There is no inference from equality in the
coefficient-label group to equality in this geometric group.

## 2. Every original nonconstant bubble costs at least two

For a bubble holomorphic for its actual frozen tame structure,
nonconstancy gives strictly positive physical symplectic area.
The original calibrations give area `pi * mu`; their integral periods
make this geometric `mu` even. Therefore `mu >= 2`.
The argument applies to the whole bubble in the actual product
ambient; it does not assume that a nonconstant product component is
holomorphic for a split almost complex structure.

### Compact factor labels

The original vertex and stage calibrations compute the determinant
Maslov integer as twice the original total degree. The compact-stage
area is `2*pi` times that same degree. Hamiltonian movement of the
original lower factor is already present in the retained brane, rather
than replaced by an unmoved model.

`NativeCylindricalFactorLowerPeriods.movedLower_factorEvenPeriods`
uses that exact `movedLowerEmbedding` and its actual symplectic form.
Its proof transports the original relative integration pairing through
the actual coordinate diffeomorphism and Hamiltonian time map.
`NativeCylindricalFactorRemainingPeriods.remaining_factorArea_eq_character`
computes the remaining-stage area on every full relative class;
`remainingFactorAreaCharacter_even` proves the relevant character even.
These are not hypotheses about an independently selected brane.

### The lower brane frozen at a moving boundary point

At a lower bubbling point freeze the actual boundary parameter `r`.
The brane is the graph of the resulting smooth profile `sigma_r` times
the same already moved compact factor. It is not the union of moving
tracks used for coefficient evaluation.

`CrossBlock/Energy/LowerFactor.pairDiscMonotone_lower` is quantified over
**every smooth profile**, not only the two endpoint profiles. Its body
retracts the exact graph-times-factor pair onto a constant graph slice,
uses relative-area naturality, and compares the actual tangent
determinant rays. The graph line has a global angle
`arg(1 + i * sigma_r')`, so it contributes zero Maslov winding. The
planar area form is exact and the graph is contractible, so the planar
relative area contributes zero. The same compact-factor calibration
therefore applies to the actual frozen lower brane.

Equivalently, the inverse of the actual planar shear transports this
single frozen brane to the reference graph. This is a symplectic
transport of the same relative class and determinant planes. No
assumption about preserving a varying moving track during a homotopy
is needed here: `r` is frozen for the bubble. This explicit argument
supplies the frozen-brane qualification in the original contract.

### The complete upper label

The upper brane is the original trace times its original remaining
stage. The coordinate shear fixes it. Trace monotonicity and the actual
trace-evenness theorem concern the full trace relative group.
The remaining-factor calibration concerns the full original remaining
stage. Their product therefore has area `pi * mu` and even `mu`.

The exact full-product area check is
`ContinuationCollaredAreaDegree/UpperDegree.pairDiscArea_upper_eq_two_pi_mul_originalDegree`.
Its proof splits the actual area into the trace and original remaining
stage and uses `actualUpperDegrees_sum`; it includes every sphere
factor. The geometric Maslov identification is the actual
`CrossBlock/Energy/UpperFactor` determinant-ray comparison, not a
coefficient-character definition.

### Spheres

The planar factor contributes zero to a closed sphere's area and first
Chern number. In the round sphere product the sphere contribution to
the relative Maslov character is twice the first Chern number, with
periods `(area, mu) = (4*pi, 4)` on each positive factor sphere.
These conventions are also explicit in
`NativeCylindricalTraceMonotonicity.cylindricalTraceFactorSphere_periods`.
The relative calibration on the image of a sphere class agrees with
its physical area and this geometric Maslov contribution. Positivity
thus gives at least four, which is stronger than the required two.
This argument uses additivity and the existing full-product
calibrations; it does not apply the separate three-sphere block theorem
to a general graph target.

For a nonempty collection of nonconstant bubbles, additivity yields
`sum_j mu(beta_j) >= 2`. No disjoint-energy accounting or existence of a
bubble tree is required for this numerical implication.

## 3. The actual parameter contribution

For fixed `K`, the original unbroken expected dimension is `k <= 1`.
The chain identity gives `I <= k - 2 <= -1`. Quotienting any
nonstationary autonomous levels by translation only decreases the
dimension further.

For the relative family, the original one-parameter dimension bound is
`k + 1 <= 1`, so `k <= 0`. On a positive finite neck, the remainder has
the same one real geometric parameter; its expected dimension is at
most

```
I + 1 <= k - 2 + 1 <= -1.
```

This is the actual parameter column of the selected section. The
source-proved `moving_geometricDerivative_index` and
`compact_geometricDerivative_index` identify that operator with the
fixed-state index plus one, while keeping the Hilbert perturbation
parameter(s) frozen. It is not a count of the ambient parameter space
or an independently chosen section.

At infinite neck the two distinguished levels are the already
selected fixed continuations. The boundary stratum has no larger
geometric parameter contribution than one (in fact zero), so the
same upper bound applies. At the identity end the boundary parameter
is frozen; again its contribution cannot exceed the actual single
interior parameter. The original parameter-sections/identity
attachment is retained. No transversality or compactness theorem is
silently supplied by this arithmetic.

The remainder dimension here is the dimension of the original strip
solution problem after deleting the bubbles. Marking an attachment
point does not produce an unmarked strip when that strip problem is
empty; it does not change the negative-index contradiction used by
the original contract.

## 4. Dependency and accounting conditions

At each original consumer, substitute the target's original suppliers
and **both** original chain-index identities. Preserve the actual
parameter-sections supplier and the trace-evenness input. Do not remove
the fixed-`K` or homotopy limit-class actions, actual-index attachment,
fixed-index energy, parameter atlas, or compactness obligations.

The numerical argument introduces no new analytic estimate, no new
selected datum, no source-weight identification, and no new
class-conservation premise. Its only class equality is the original
geometric condition of being that bubble remainder; demonstrating
that condition for extracted limits remains in its existing separate
producer. On that exact interpretation the target is redundant and
the net Open reduction is one.
