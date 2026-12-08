# Bounded area-contract review and required final application

Date: 7 December 2026. Independent reviewer: `contract_review`.

This document preserves the initial bounded review and a subsequent
completed source review. The later section **Completed source review of
the four-module area extension** gives the current mathematical
disposition. Earlier statements that the window/application files were
not yet available record the initial inspection. Neither stage claims
strict compiler or artifact acceptance.

## Present review boundary

This report supplements, without changing, `source-review.md` for the
initial seven implementation modules. Its purpose is to specify the
remaining exact area attachment and review the newly added generic
chain-integration adapter.

The reviewed additional file is:

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeContinuationEndpointActualChainArea.lean` | `ccaecb1ff6f2795cfde26b220a0b17817aee3519eb708b2feddaa6bc34905e00` |

**Mathematical source verdict for this file:** accepted. Its three
theorems evaluate the literal signed ambient chain and bound the
correction by the absolute areas of the same two caps, with the correct
orientation and no additional geometric premise.

**Not yet accepted:** the planned
`NativeContinuationEndpointActualWindowArea.lean`, the exact selected
one-way/relative-family area application, strict compilation, exhaustive
axiom audit, and artifact validation. The window file was not yet present
when this bounded inspection was performed. No action-status change is
made or authorized by this report. A later source review must check the
actual window theorem and final applications before the prospective
disposition below can be used.

## Existing integration API and the new adapter

`JainFirst.integrationIntCochain_squareSmoothChain` in
`JainFirst/StripRelativeClassSmooth.lean` evaluates the smooth singular
chain of a square as the unit-square integral of `planeAreaDensity`.
It derives the required finite-domain integrability from smoothness.

For `C : SmoothCappedWindow I L` and `sigma : SmoothForm I M Real 2`,
the new theorem `C.integrationIntCochain_ambientChain` unfolds the exact

```text
C.ambientChain = negative square chain + window square chain
                  - positive square chain
```

and applies this integration theorem to the three globally smooth maps.
The resulting identity is

```text
integration(C.ambientChain)
  = integral(C.negative) + integral(C.window) - integral(C.positive).
```

`C.integrationIntCochain_ambientChain_sub_window` subtracts the same
window integral. `C.abs_integrationIntCochain_ambientChain_sub_window_lt`
then uses the real triangle inequality `abs_sub` to obtain a strict bound
from the summed absolute cap integrals. The source preserves the actual
maps and the positive-cap reversal; it does not introduce substitute
chain or cap witnesses.

This calculation requires neither closedness of the form, a Lagrangian
condition, intrinsic smooth label lifts, an extra integrability premise,
nor a homology/class-identity premise. It is integration of the actual
smooth ambient chain.

## Exact additional identity required

Use the same cap record returned by the existing endpoint theorem and
write

```text
a_k = caps.negativeCut k
b_k = caps.positiveCut k
C_k = the literal caps.cappedWindow at k.
```

Both cap records already supply `a_k < b_k` as
`(caps.cuts k).2.2`. No new cut sequence is needed.

Let `omega` be the original full product form
`NativeCylindricalEdgeFirst.edgeForm`, and let `clock` be the same
one-way clock or relative `compactClock forward T`. Define, in terms of
the actual maps,

```text
I_k = (integrationIntCochain omega.val).hom C_k.ambientChain

A_k = integral over [a_k,b_k] x [0,1] of the original physical
      continuation strip's symplectic area density

B_k = integral over [a_k,b_k] x [0,1] of planeAreaDensity omega.val
      (physicalCollar W.outgoingProfile W.incomingProfile clock u).
```

The desired exact final theorem is

```text
I_k - (A_k + B_k)
  = caps.negativeSewnArea W k - caps.positiveSewnArea W k.
```

Equivalently, it may state

```text
I_k = A_k + B_k
      + caps.negativeSewnArea W k - caps.positiveSewnArea W k.
```

The planned window theorem supplies the equality between the integral of
`C_k.window = actualSewnWindow W clock u a_k b_k` and `A_k + B_k`.
The reviewed chain adapter supplies the remainder. The final proof must
execute both rewrites on the retained `caps.cappedWindow` and identify
its two cap integrals with this same record's `negativeSewnArea` and
`positiveSewnArea`. The original physical area may use
`Floer.continuationAreaDensity`; any density or iterated-integral
conversion must retain the original form, map, orientation and finite
rectangle.

## Required selected-family conclusion

Combine that exact equality with the existing small-area result for the
same caps to prove

```text
for every eta > 0, there is N such that for every k >= N,
  abs (I_k - (A_k + B_k)) < eta.
```

The public application must preserve the existing order: the original
packet weight, family members, selected base parameters and full chords
remain fixed; one chart pair precedes the allowance; the allowance
precedes every nonnegative neck, both independent relative parameters,
and every native strip. The cap record and eventual index may depend on
the solution and neck. Both directions and the one-way comparison must
be covered on their exact clocks. No uniform cut index or common decay
rate over all solutions is required or inferred.

Thus any fixed positive allowance, for example one, is a bound common to
the required family after choosing the supplied sufficiently late cuts
for each solution. The stronger arbitrary-allowance statement already
matches the accepted endpoint-area quantifier convention.

A generic theorem whose cap smallness or window identity remains an
unexecuted hypothesis is not itself the final selected-family
application. The original producers and the original cap estimates must
be applied in source, without choosing a second cap record or silently
changing the weight, charts or cuts.

## Does this suffice for the original endpoint-area action?

**Yes, provided the actual window identity and the final same-cap
selected applications are independently reviewed and the executable
gates pass.** Canonical smooth-chain integration additivity, the exact
physical strip-plus-band window identity, and the same cap estimates
then prove the bound on the actual endpoint corrections. This is the
remaining finite-window/chain-area attachment identified in the
initial review.

The original action statement is unchanged:

> The endpoint area corrections for the same actual full-product caps
> admit one uniform bound for the required family.

Its original inputs remain `cylindrical-continuation-energy--endpoint-caps`
and `cylindrical-window`. At the inspected base `cylindrical-window` is
Formalized. If the remaining applications pass review and validation,
the original area action should become Conditional on the original
selected-data application of endpoint-caps, retaining both arrows. A
suitable prospective condition is:

```json
{
  "node": "cylindrical-continuation-energy--endpoint-caps",
  "hypothesis": "The original selected-data application of endpoint-caps for the same retained continuation members and relative homotopy family, with the original datum, packet weight, full chord paths, selected base parameters, charts and cuts retained at every nonnegative neck."
}
```

This condition carries the unchanged original selected-family route. It
does not add supplied cap geometry or cap-area conclusions to a final
theorem that constructs and estimates them itself.

## Distinction from invariant class-area evaluation

The conclusion above is an equality and bound for integration of the
actual smooth ambient chain. `polygonClass_eq_ofChains` already records
which native labelled class that representative defines, and
`polygonClass_boundary` records its actual ends.

It does **not** by itself prove

```text
PolygonClass.areaEvaluation (... C_k.polygonClass ...)
  = integration(C_k.ambientChain),
```

or equality with an independently defined whole-strip class. Any claim
of that stronger form would additionally need the appropriate smooth
labelled-side normalization and the original-class comparison. The
relevant existing APIs are `PolygonClass.areaEvaluation_of_twoSmoothSides`
in `JainFirst/PolygonArea.lean`, and the heterogeneous-model
`areaEvaluationFamily_of_twoSmoothSides` and `nativeClassAreaFamily` in
`JainFirst/Pairwise/StripFamilyAreaClass.lean`. They require actual smooth
side-chain representatives in the boundary models and the closed-form
and vanishing-on-labels hypotheses.

These stronger whole-strip/class-evaluation assertions are outside the
endpoint-correction bound and belong to the separate original
class-identification/area-degree consumers. They should remain explicit
there. The new contribution must describe its proved quantity as the
integral of the actual chain and not silently rename it an invariant
class-area evaluation.

## Current conclusion

The new generic chain adapter is mathematically sound at the recorded
hash. The exact window equality and the selected same-cap application
specified above would suffice to complete the original numerical
endpoint-area construction, with Conditional application status on the
preserved endpoint-caps input. Those files and all executable gates
remain pending; the initial seven-module review and its original-area
Open disposition remain the current accepted source scope until that
follow-up review occurs. No paper correction is indicated by this
adapter or proposed attachment.

## Completed source review of the four-module area extension

The independent reviewer subsequently read the completed window proof,
the actual cap-chain applications, and both final original-family
applications. All seven implementation hashes recorded in
`source-review.md` were rechecked and remained unchanged. The four
additional reviewed source hashes are:

| Source in `JainFirst/Pairwise/` | SHA256 |
| --- | --- |
| `NativeContinuationEndpointActualChainArea.lean` | `ccaecb1ff6f2795cfde26b220a0b17817aee3519eb708b2feddaa6bc34905e00` |
| `NativeContinuationEndpointActualWindowArea.lean` | `44f306fe29edadea83136d797deb15ceb513f006fd560f3839949e28b690c82c` |
| `NativeContinuationEndpointActualArea.lean` | `0a60f2e479813329275b42fbc3fc12a458749c0dc0c59e9b157d2528c032f961` |
| `NativeContinuationEndpointActualAreaApplication.lean` | `9298fee27297fb8d24c8432755c99fa3cdb5a3c5fa9e246162f7644068a2eaec` |

### Current mathematical verdict

**Accept the source as completing the numerical endpoint-area
construction for the exact published one-way and relative producers.**
The exact finite-window/actual-chain area residual from the initial
seven-module review is now discharged in source. No remaining
construction or same-cap application gap was identified for the
original endpoint-area correction bound.

After the strict compiler, exhaustive audit, and source/artifact gates
pass, recommend **Conditional** for
`cylindrical-continuation-energy--endpoint-area-bound`, on its unchanged
original endpoint-caps input. The original statement and both input
arrows remain unchanged. This source review does not itself update any
status and does not declare executable acceptance.

### Exact finite-window proof

`integral_planeAreaDensity_affine_transition_on_strip` proves the
orientation-preserving change of variables from the unit square to the
original physical rectangle, with the same transverse smooth
transition. It uses `stripSymplecticAreaDensity`, whose derivatives are
taken within the closed physical strip. It therefore does not assume
that the compactified strip map extends smoothly across its clamped
transverse boundaries.

The proof uses the positive affine scale `b - a`, strict monotonicity of
`Real.smoothTransition` on the closed unit interval, its endpoint values,
and its nonnegative derivative. The density chain rule is applied to
the same original map within its stated domain, and the product
change-of-variables theorem retains the correct orientation. The
globally smooth-band version gives the ordinary `planeAreaDensity`
integral on the same rectangle.

`integral_planeAreaDensity_actualSewnWindow` splits the globally smooth
actual window into its two open halves. On the lower half, the actual
lower graph membership identifies the map with the literal
`physicalCollar` at the same clock, including all compact coordinates.
On the upper half, it is the unchanged original strip after the same
transverse flattening. The established half-sewing integral theorem
accounts for the seam, and the two changes of variables give

```text
integral(actualSewnWindow W clock u a b)
  = original physical strip area on [a,b] x [0,1]
    + actual physicalCollar area on [a,b] x [0,1].
```

No finite-window identity or strip/band integrability estimate is an
extra supplied premise. Smoothness of the flattened maps supplies the
square integrability used in sewing. For the native product
specialization, smoothness of the actual band supplies its continuity
and integrability on the finite compact rectangle. Product integration
then identifies this integral with the existing iterated `fullArea`
definition at the same `a`, `b`, physical lower boundary, and clock.

The native form in `integral_nativeArea_actualSewnWindow` is
`nativeLiftedCollarForm.prod (sphereProductForm ...)`, which is exactly
the existing `NativeCylindricalEdgeFirst.edgeForm` abbreviation. There
is no replacement symplectic form or dropped sphere contribution.

### Exact same-cap correction

`actualStripAndCollarArea` records the sum of the original closed-strip
within-area integral and the existing actual-band `fullArea`. It does
not define the desired correction tautologically as a cap difference.

`FullProductEndpointCaps.chain_area_correction` and
`SameEndFullProductEndpointCaps.chain_area_correction` execute the
window theorem and the canonical smooth-chain integration theorem on
the same `caps.cappedWindow`. The cuts satisfy `a < b` by the existing
record field `(caps.cuts k).2.2`. The negative and positive square
integrals are the record's literal `negativeSewnArea` and
`positiveSewnArea`, so the proved equality is exactly

```text
integration(caps.cappedWindow ... k).ambientChain
  - actualStripAndCollarArea W clock u
      (caps.negativeCut k) (caps.positiveCut k)
  = caps.negativeSewnArea W k - caps.positiveSewnArea W k.
```

Both corresponding `abs_chain_area_correction_lt` theorems use this
equality and `abs_sub`. They preserve the original positive-cap
reversal, physical clock and original cut sequences. The generic
convergence lemmas in the final application file apply the same bound
to the previously proved convergence of the summed absolute cap
areas, yielding convergence of this actual signed correction to zero.

### Executed original-family applications and quantifiers

The final public applications are:

- `selectedContinuation_endpointCorrection_of_originalPacketWeight`;
- `selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight`.

Each applies the original packet-weight sewn-cap producer, retains the
same returned cap record and `SewnReadbacks` proof, and supplies the
actual `collaredSquare` end and attaching-path readbacks. Its area
conclusion refers to the canonical `caps.cappedWindow` of those exact
caps. It does not choose a second chain, cap record, chart pair or cut
sequence for the estimate.

The selected theorem returns the exact correction identity at every
cut, convergence of that same correction to zero, and an eventual
absolute bound below the prescribed allowance. Raw endpoint constancy
is derived from `retainedData_hamiltonian_zero` for the same original
input and output chords. There is no new endpoint, decay, confinement,
regularity, area or integrability assumption.

For the relative application, the original `Kfirst`, `Ksecond`,
`bfirst`, and `bsecond` remain fixed, and the datum is literally
`translatedData Kfirst.family Ksecond.family bfirst bsecond T c` with
both independent relative parameters. The smooth physical clock is
derived from the published `compactClock` theorem; the starting and
finishing clocks are derived from that same producer. Neither is
supplied by a new external premise.

The chart pair precedes the arbitrary positive allowance; the allowance
precedes every `T >= 0`, every relative parameter pair, and every native
solution. Both directions remain universally quantified, with the
original `edge notin s` hypothesis retained. The eventual index may
depend on the strip and neck, exactly as allowed by the original
endpoint-area convention. Thus the proof provides a common positive
allowance for the full required family without asserting a uniform
convergence threshold or uniform cut location.

### Original-action disposition and unchanged scope

The original endpoint-area statement is the one quoted above: a
uniform bound on the actual endpoint corrections. Its previous
finite-window/chain correction residual is now proved. The selected
application remains tied to the original endpoint-caps input, whose
own application remains Conditional on the original selected-collar
route. The existing `cylindrical-window` input is Formalized at the
inspected base and is preserved as an ordinary input.

After executable acceptance, use the exact prospective
`conditionalOn` entry recorded above, linking only
`cylindrical-continuation-energy--endpoint-caps`. Do not remove either
original dependency, rewrite the action as a generic supplied-family
statement, or describe it as an unconditional node.

No whole-strip class identity, invariance under changing cuts,
`PolygonClass.areaEvaluation` identity, Maslov comparison, or total
continuation-energy theorem is proved or required to claim this
numerical endpoint-correction result. The distinction and the stronger
smooth-side normalization APIs recorded above remain valid. Those
separate original actions retain their obligations.

The finite-cut construction and the added-band formula agree with
manuscript section 3.1. No paper correction is required by these four
area modules. The initial seven-module review remains valid at its
recorded hashes; its area residual is superseded by this reviewed
extension, rather than silently removed from the historical report.

### Executable gates still pending

All eleven implementation files have mathematical source acceptance at
their recorded hashes, but this report still does not claim strict
compiler acceptance, exhaustive actual-origin axiom acceptance, or
artifact binding. Compiler repairs must be checked against these exact
source versions, with bounded mathematical re-review if they change
statements, constructions, or proof dependencies. No implementation
file or blueprint status was edited by the independent reviewer.
