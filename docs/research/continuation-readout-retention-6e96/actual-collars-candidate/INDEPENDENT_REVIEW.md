# Independent source review: actual continuation-breaking collars

**SOURCE/API/MATHEMATICS REVIEW: PASS. UNCOMPILED; NO KERNEL ACCEPTANCE.**

Reviewed source: `NativeContinuationPreglueReadoutActualCollars.lean`,
commit `f93de5b0d6389ead83c960618d40a81d94d98c90`,
Git blob `46a9b53efe8a40021e0b68fc6620d8cd53f530d1`,
SHA-256 `54d92be1f13c091c6e180fd1696fda37fa0c07dc651428738af18a44398f68d2`.
There are 18 public and three private theorem declarations in 372 source lines.
Actual compiler-generated counts remain unknown.

The reviewer read the whole source and the exact production
`ContinuationBreakingPreglue.Main` and `ContinuationBreakingFrames.Interfaces`
fields. The preceding regional frame comparison was independently reviewed
earlier. This is a source-level mathematical/API review only.

## Exact physical identification

Negative and positive breaking-frame objects extend the original frame family
about the literal negative/positive preglue. Their `preglue_at` certificate
has the same `start` as the family, and `at_length R hR` supplies the
original map identities at that exact neck.

The two private component-point lemmas use only the original representation
certificate `C.tube.map x = w.map` and the production central identity.
The public framed-centre lemmas then use the literal member's `centre_map`.
No new preglue, frame family, threshold, chart, state, weight or auxiliary
parameter is selected.

| Breaking | Continuation region | Ordinary region | Ordinary argument |
| --- | --- | --- | --- |
| Negative | `-(R / 2) + 1 ≤ s` | `s ≤ -(R / 2) - 1` | `(s,t) + (R,0)` |
| Positive | `s ≤ R / 2 - 1` | `R / 2 + 1 ≤ s` | `(s,t) - (R,0)` |

The continuation component has source shift zero. The separate ordinary-map
lemmas have exactly the production signs and hypotheses. They make no
statement about an ordinary Fredholm index, kernel, inverse, or weighted
translation norm.

## Actual frames and boundary planes

Both finite comparison fields are instantiated with the literal
`T.coefficients`, `T.frames R hR`, C and x. Their previously required
pointwise physical equality is discharged by the central preglue identity.
The forward and reverse expressions are therefore the actual opposite
frame compositions at shift zero, and their mutual-inverse identities follow.

The frame/inverse results require the original tube-region membership.
The trace-plane results require the original smooth-core membership, exactly
where the underlying physical tangent-plane certificates apply. They treat
both Boolean boundary choices, derive closed-strip membership, and use the
same lower and upper physical branes. Different global endpoint paths of
the preglue and component are allowed and are never equated.

No inverse or plane-preservation fact is claimed on the splice window.

## Local source derivatives and residual zero

Strict central membership and open-strip membership give an open
neighbourhood on which the physical maps agree. The source-germ proof
intersects those two neighbourhood conditions and applies the closed-central
identity pointwise. Composing that germ equality with the actual ambient
embedding gives equality of ordinary ambient derivatives.

This step is a derivative of the physical source map. It does not claim the
full fibre-variation covariance of the framed nonlinear equations.

The residual-zero proofs independently apply the original off-splice field.
On the negative strict central region, `s + R/2 > 1`; on the positive
region, `s - R/2 < -1`. The respective absolute-value rewrites and linear
arithmetic establish exactly the strict hypotheses in the production
certificate. The resulting equation uses the original `family.data a`.
No global preglue equation or residual decay premise is introduced.

## Relation to the inverse programme

The earlier uniform-jet candidate chooses a bound before all framed members
over the same fixed coefficient package. Its application to
`T.frames R hR` gives the required uniform frame bounds on these actual
collars once the same component geometry/end-jet certificate is retained.

This file supplies the literal collar identities needed for that application.
It does not establish the full first-jet comparison, completed patch maps,
the nonzero splice residual correction, the ordinary endpoint operator
comparison, a two-sided parametrix, or the uniform one-phase inverse.

The full action remains Open. No production source, audit scope, manuscript,
blueprint status or compiler receipt is changed by this review.
