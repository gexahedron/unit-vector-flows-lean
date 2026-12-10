# Actual negative and positive continuation collars

**Status: UNCOMPILED source candidate; independent source/API review pending.**
This is a source-only research checkpoint for action #213. It does not change production
modules, contribution manifests, accepted evidence, workflows, or the action's status.

## What is discharged

The preceding regional frame comparison required a pointwise physical-map identity.
The actual retained breaking families already contain the certificate that proves it.
This module derives that identity from
`T.preglue_at.at_length R hR` for the literal retained `T.frames R hR` and the original
represented continuation component `C.tube.map x = w.map`.

The continuation component remains unshifted throughout. The separate ordinary map
identities use precisely the signs and far regions in production:

| Breaking | Central continuation region on the closed strip | Ordinary far region | Ordinary argument |
|---|---|---|---|
| Negative | `-(R / 2) + 1 ≤ s` | `s ≤ -(R / 2) - 1` | `(s,t) + (R,0)` |
| Positive | `s ≤ R / 2 - 1` | `R / 2 + 1 ≤ s` | `(s,t) - (R,0)` |

The 18 public theorems, in symmetric negative/positive pairs, establish:

1. Equality of the literal framed centre and the same represented continuation map
   on the original closed central region.
2. The separate shifted ordinary-map identity on its original far region.
3. Identification of both finite Gram/readout expressions with the actual opposite
   frame compositions, at source shift exactly zero.
4. Both mutual-inverse identities on the same central region.
5. Forward and reverse trace-plane equivalences for both original boundary branes.
6. Full source-germ equality at every point of the strict central region in the open strip.
7. Equality of the two ambient first derivatives at those points.
8. Zero continuation residual on that strict central region, derived directly from
   the retained `off_splice` certificate.

Items 5–8 each have the indicated separate declarations; the source contains nine
public declarations per breaking. Three private lemmas only supply closed-strip
boundary membership and the two physical-point identities.

## Exact retained inputs

Every frame theorem uses the actual `NegativeBreakingFrames` or
`PositiveBreakingFrames` object, the same `R` and `hR : T.start ≤ R`, the same family
member `family.data a`, and the original weight `δ`. No threshold, frame family, chart,
parameter, radius, endpoints, or coordinate state is reselected.

The component input remains `g : ChartReadoutGeometry incl C` for the literal
`RetainedNativeChart C` and its literal `x`. The proof uses the original representation
certificate `C.tube.map x = w.map`. That certificate is still necessary: the theorem
does not identify an arbitrary unrelated represented component with `w`.

The exact-frame and inverse statements require `x ∈ C.tube.region`. Boundary-plane
statements use the stronger existing `x ∈ C.tube.core` because the production tangent
certificates are stated there. The physical centre/far-map identities and local
germ statements do not need either hypothesis. The strict-central residual statement
does not even use `C`, `x`, or `g`: it follows from the original breaking certificate.

The source deliberately permits different full end paths for the whole preglue and
the continuation component, as the production negative and positive breakings require.
The original lower/upper tracks and physical branes agree, and this is exactly what the
trace-plane proofs use.

## Relation to the uniform bounds

The preceding `NativeContinuationPreglueReadoutUniformJets` candidate already proves
a common value and first-jet bound before every admissible `W` and every source shift.
Instantiating it with this very `T.coefficients`, `T.frames R hR`, and shift zero gives
bounds before every admissible neck length. This module supplies the missing geometric
identification on the actual continuation collar; it adds no neck-uniform bound input.

As before, obtaining the uniform derivative bound at the chosen component state uses
`RetainedReadoutAt incl C x`, or the existing same-state wrapper built from the selected
native solution and its original end-jet bound. This new collar file only needs
`ChartReadoutGeometry` for the geometric identities.

The finite-source shifts in the ordinary-map statements assert no weighted Sobolev
translation isometry. No operator, index, or kernel of an ordinary endpoint is converted
into a newly regularized continuation operator.

## What is still missing

The ambient derivative theorem differentiates equal physical source germs. It is
**not** the full fibre-variation covariance of two framed linearizations. That next
step must compare the literal section coefficient symbols, including variation of the
principal coefficient against the current transverse derivative and variation of the
frame against the residual.

On the strict central collar the physical residual is now proved to be zero, so a
correct full covariance proof can cancel its residual correction locally. Nothing here
sets the global preglue residual to zero. On the splice window the residual correction
must remain, and its contribution still needs its own uniform estimate.

The ordinary far-map equalities by themselves do not identify the ordinary endpoint's
retained stage operator. That comparison must use the original ordinary stage/readout
and exact-end continuation data, preserving its original weight, index, and kernel.

No completed patch map, completed derivative conjugacy, bounded inverse, or closing
theorem for action #213 is claimed.

## Preparation and validation

The workspace was offline. This new source was prepared in memory from the exact
public production definitions and the frozen preceding research source, then saved
directly to the isolated research branch. Existing frozen files were not edited.

Validation is source/API inspection and exact public readback only. Lean was not run,
no compiler acceptance is asserted, and no workflow was dispatched. The prospective
logical module is
`JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars`; imports of preceding
research modules require an explicit research overlay when a later authorized compiler
gate is prepared.

The preceding analytic dependency is the corrected
`RegionalReadoutJets.lean` at immutable commit
`4dd8c3d1a9bb53528d3d1195623e15d55562dca2`,
SHA256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
This checkpoint does not replace the older production file present in its base tree,
or change the acceptance status of any dependency.

The exact source identities and immutable direct inputs are in `PROVENANCE.json`.
