# Exact-central auxiliary cutoffs

**Status: UNCOMPILED research source. Independent source/API review pending.
No compiler or fresh-audit acceptance is claimed.**

This one owner changes only auxiliary analytic cutoffs. It supplies a concrete
partition whose whole central support lies inside the original exact-central
physical region, including the closed support needed by the cutoff-map API.
The original preglue, component charts and states, actual frames, weight,
phase tests and correction family are absent from its inputs and remain
unchanged in the intended application.

## Exact formulas

Write D for the fixed production constant `cutoffDerivativeBound`.
For negative breaking the definitions are

- χ(R,s) = neckCutoff (R/16) (s + 3R/8);
- g0(R,s) = neckCutoff (R/64) (s + 19R/64);
- g1(R,s) = 1 - neckCutoff (R/64) (s + 29R/64).

The central target weight is 1 - χ. Positive breaking is exactly reflection
s ↦ -s of all three definitions.

| Scalar | Negative closed support | Derivative closed support | Derivative bound |
|---|---|---|---|
| χ | s ≤ -5R/16 | [-7R/16, -5R/16] | 16D/R |
| 1-χ | s ≥ -7R/16 | [-7R/16, -5R/16] | 16D/R |
| g0 | s ≤ -9R/32 | [-5R/16, -9R/32] | 64D/R |
| g1 | s ≥ -15R/32 | [-15R/32, -7R/16] | 64D/R |

The support and derivative estimates assume R > 0. Every scalar is smooth
and lies in [0,1]. The positive support intervals are the reflected intervals,
with unchanged derivative constants. The source proves the closed support
claims, not just statements about points where a multiplier is nonzero.

The exact guard identities are

```text
g0 * χ = χ
g1 * (1 - χ) = 1 - χ
g0 * χ + g1 * (1 - χ) = 1.
```

The guards equal one on the entire closed support of their corresponding
target weights. Each derivative-support interval lies inside the existing
negative growing window [-3R/4,-R/4]; positive breaking uses [R/4,3R/4].
This last containment is immediate arithmetic from the displayed intervals,
not a geometric comparison claim.

## Why the central support stays exact

At R ≥ 64, every ordinary target/guard support lies strictly in s < -R/4,
and every central target/guard support lies strictly in s > -R/2 + 1.
The worst central endpoint is -15R/32. Its distance from -R/2 + 1 is
R/32 - 1, which is at least 1. Thus the closure of the central support is
still strictly in the exact-central region. Reflection gives s < R/2 - 1
on the positive central side.

The owner also lifts these closed support statements to the literal strip
functions (s,t) ↦ χ(s). A general proved calculus lemma bounds the full
source derivative of such a strip function by the established one-dimensional
derivative bound. These are the scalar inputs required by the production
`StripFibreCutoffUniform.exists_stripFibreMap_cutoff_uniform` interface.

For the intended application, existing same-C,x strict-central physical
and frame identities can therefore cover the entire central cuts. A new
central off-centre recovery across the physical splice is not required by
this particular cutoff layout. This observation does not identify the
preglue globally with a native solution.

## Original phase support and the separate physical threshold

For an unchanged phase cutoff κ with |w.1| ≤ S on its closed support,
R ≥ max(64,2S) puts the shifted negative support z+(R,0), or the shifted
positive support z+(-R,0), on the exact scalar plateau χ=g0=1 and g1=0.
The proof takes κ itself and its original support bound; it selects no
replacement phase. The whole original unit-width physical splice is also
on this scalar ordinary plateau.

There is a distinct threshold for physical ordinary-collar containment.
At R=2S the edge of the phase window can reach s=-R/2 (or s=R/2), so
the scalar plateau theorem alone does not imply that containment.
The owner separately proves that R ≥ max(64,2S+4) gives

- negative phase window: s ≤ -R/2-2 < -R/2-1;
- positive phase window: R/2+1 < R/2+2 ≤ s.

These are scalar domain facts. The actual phase readback still needs the
original physical translation and frame identities. In particular,
`PhaseColumn.scaled_phase_physicalPatchedColumn` assumes equality of the
whole fibre patch with the comparison frame on the phase support. Setting
its scalar cutoff to one does not establish that frame identity.

## What this owner does and does not provide

There are six public definitions, 38 public theorems and six private proof
helpers. All inputs are real scalar data, ordinary function smoothness for
the general strip-lifting lemma, or a bound on the same original phase
support. No native geometric regularity, index, inverse, residual-zero,
frame-compatibility or decay estimate is assumed.

The ordinary support still uses the existing exact ordinary collar together
with the original-Q growing comparison. Its actual smooth trace-preserving
frame maps and coefficient estimates must be attached by the integration
adapter. This owner supplies no new recovery witness and no boundary-plane
claim. The same original central derivative, index-zero attachment and
central frame certificate must also be used unchanged.

The existing completed cut/patch APIs perform translation at weight zero
after the directional/smooth gauge constructions. This source makes no
weighted-source translation-isometry claim and changes no weight or
directional model. The final two-sided inverse engine, phase-column
attachment, commutator budgets and smallness threshold are outside this
scalar owner.

## Source and review provenance

Logical owner:
`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs`.

The direct production dependency is
`JainFirst.Native.StripAnalysis.StripThreePieceCutoffs`, imported publicly
and with `import all` for its existing scalar cutoff helpers. At the accepted
production reference 823065e09d10b0251c770b0f399ce9424fd15f50 its SHA256 is
1765a9ef0414f964bb825d4259dcf20291e6c374a549150f09822735d1c704f8.
The underlying `StripGluingSplice` source is pinned in PROVENANCE.json.

The early checkpoint 0ef1d7dbafc8b521fe89b89fbeef73238f0aef0d intentionally
contained only the first arithmetic/support part. This complete candidate
adds calculus, exact derivative supports and phase-window statements in the
same owner. The early checkpoint remains immutable.

The author inspected the production cutoff and phase/cut-map interfaces,
checked all support/plateau arithmetic, and preserved the distinction between
a source-level proof and kernel acceptance. No Lean process, build, workflow,
manifest or production-source change was made for this candidate.
