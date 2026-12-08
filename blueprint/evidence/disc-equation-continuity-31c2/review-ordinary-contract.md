# Independent ordinary-source and original-contract review

## Scope and status

Reviewer: the local-S proof subagent, reviewing the independently authored ordinary
implementation and the root-authored final contract. This is a read-only source
review of `OrdinaryBackground.lean`, `OrdinaryModel.lean`, `Ordinary.lean`, and
`Main.lean`, with the shared reader and model interfaces and the original action
record inspected for context. The reviewer authored the three `Trine*.lean`
modules; this document **does not claim an independent correctness review of
those modules**. The joint assembly's quantifiers and its use of their stated
output were reviewed.

The reviewed working tree had HEAD
`23c4e5ffe0c3f1de263ff3e807884343f84a48d2`. The actual reviewed bytes are identified
below, since the proof may have been uncommitted relative to a preceding source
checkpoint during the review.

| Reviewed source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean` | `f5bb5b16416d13d4a1b892cb28a46f2c87d359e0a1d55f69216bbcf0a5a3dcd3` |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean` | `6b666c6a4248db049ab7e50e05c7579914b9e409c5607affebe633750e9aaa50` |
| `JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean` | `80e2916ca8aad18a739fa1243e0f6677e54ba6cb75d24f2e0a825e4a246bc990` |
| `JainFirst/Unconditional/DiscEquationContinuity/Main.lean` | `d2c44c9b5240addbe2c9fd2064eddd8bfd07b35757d147d18a5e9e539df3c52c` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |

**Source-contract conclusion:** no weakening of the original action, additional
geometric hypothesis, replacement of selected witnesses, or manuscript mismatch
was found in this reviewed scope. This is not compiler, axiom-audit, artifact, or
blueprint acceptance. At the time of this review, local prerequisite compilation
was blocked by host resource termination; the new proof modules had not yet
passed executable verification. Fresh strict compilation, the exhaustive audit,
and independent evidence acceptance remain required.

## Original action

The original action is
`face-pregluing--disc-equation-continuity`. It asks for local positive-scale C1
continuity of the entire transported equation

\[
 h_{\epsilon_1,\epsilon}^{-1}\,F_\epsilon\,g_{\epsilon_1,\epsilon}
\]

on one sufficiently small fixed source ball for every face, fixed attaching
node, and positive reference scale. Its two stated prerequisites are the retained
positive-scale frame identifications and the physical coefficient description.
Its assumptions explicitly require the same W, the already retained maps, and
the original residual including its nonzero centre. They do not ask for
continuity at scale zero.

`LocalC1Equation` in `Main.lean` matches that obligation. It supplies a positive
radius and an open parameter neighbourhood containing the reference scale. On
the entire closed source ball, the state stays in the original chart region and
the actual pulled equation is smooth in the state. At every scale in that
neighbourhood, the equation values and their actual Fréchet derivatives converge
uniformly on the same closed ball. The quantifier order places the neighbourhood
and ball before every varying scale and state, as required.

The parameter neighbourhood is open in the retained gauge neighbourhood.
`ContinuousWeightedSourceGaugeFamily.isOpen_neighborhood` makes that gauge
neighbourhood open in the positive scale space itself. Consequently this is an
ordinary local positive-scale statement, not continuity on a smaller discrete or
otherwise arbitrary parameter topology.

## Same retained W, source, target, and identifications

The ordinary implementation fixes an arbitrary
`W : RetainedJointOriginalDiscW P δ`. The actual equation is always the equation
of `W.ordinaryMeasured stage c node epsilon hε`. This row is the original native
section from `W.ordinary`, with its existing conformal measured realization; it
is not a separately selected disc chart or a new section at a different
representative.

The frame packet is exactly
`DiscScaleFrames.ordinaryFrames W hw stage c node a₀`. Its source is the already
named `W.ordinarySourceMap`, and its target is the already named canonical target
transport. No source gauge, trace plane, target measure, disc representative,
weight, or datum is reselected by these proof files.

The final function is `pulledEquation D`, whose definition is literally the
inverse of `D.target` applied to the original measured equation on `D.source` of
the reference state. The intermediate `flatEquation` applies the actual target
density isometry. The final passage back applies one fixed isometry at the
reference scale. This preserves the original target norm and derivative norm;
it does not assert an unproved norm equivalence or replace the source
completion by an unweighted one.

The reader identities are also about these same sources. `rawReader` is the
actual transported source followed by its original three-slot inclusion.
`dsReader`, `dtReader`, and `d0Reader` are fixed projections of that inclusion.
The physical bounded-value reader is the retained base reader composed with the
original source gauge; the pointwise readback holds on the complete closed
strip. Thus the model uses actual completed-source jets and actual physical
values, not independent comparison data.

## Precise premises and their provenance

The ordinary conclusion takes `StageWeight G φ P δ` and `W.PhysicalDomains`.
The joint conclusion additionally takes the original local-S range assumptions
`0 < εL` and `εL < Real.pi`. These are the already selected data and original
coefficient-domain hypotheses. They are not new continuity, derivative,
uniform-inverse, correction, or compactness assumptions.

In particular, `PhysicalDomains` is the existing property of W that records the
original geometric feature domains and the same common radius. The existing
producer
`selectedWeightOrder_retainedJointOriginalDiscW_with_physical_domains` retains
one original selected packet and returns W together with this property.
`exists_retainedJointOriginalDiscW_with_physical_domains` supplies the
per-member producer. Thus the new theorem can be applied to the same selected W
with its already retained domains; it does not demand selection of a different W
satisfying an additional analytic property.

The imported positive-scale frame action remains an explicit prerequisite.
This review does not grant acceptance of that separate contribution or remove
its dependency arrow.

## Complete original carriers and scale quantifiers

`RetainedOrdinaryDiscCarrier P stage` is the dependent sum of the full original
middle chord, boundary side, and `OrdinaryFaceFibre`. The theorem quantifies over
all `stage : Finset E`; there is no nonempty-stage premise. It therefore includes
the registered empty stage and all proper stages. It also quantifies over every
original face, every real attaching node, and every strictly positive reference
scale.

The joint statement quantifies over the full original local-S carrier
`RetainedOriginalTrineDiscCarrier F aL`, which includes the original full chord,
both boundary sides, and the original Maslov fibre. It combines the two
conclusions at the same W and the same retained δ.

The radius and scale neighbourhood may depend on the fixed face, node, and
positive reference scale. That is exactly the original action's scope. The
statement neither requires nor claims a common source equivalence as the scale
tends to zero, or a single analytic ball uniform over all unbounded attaching
nodes.

## Actual residual, centre, and model equality

`ordinaryFlatCentre` is the genuine original measured equation at state zero in
the flat target. Its continuity follows from the existing original-centre
readback. `ordinaryFlatEquation_ae` explicitly retains that term. The final
`pulledEquation_zero` lemma in `Main.lean` again exhibits the genuine residual
at zero; it is not replaced by zero during modelling.

`ordinaryFlatEquation_eq_model` combines the existing exact physical coefficient
readback, the original centre readback, the actual three jet slots, and the
pointwise physical value identity. Equality is proved as equality of the L4
elements by almost-everywhere equality. The Hadamard factor only rewrites the
zeroth-order dependence on the state; the centre remains a separate, unchanged
summand.

The bounded coefficient background and centre are extended outside a compact
positive scale interval using a clamped scale. On the chosen open interval
around the reference scale, clamping is the identity. Both background and
centre readbacks are proved there before model equality is invoked. This
auxiliary extension changes no physical equation, source map, or gauge on the
neighbourhood in the conclusion.

## Uniform derivative meaning

The proof uses the Banach-smooth restored equation model, a parameter map
continuous in bounded-function, operator, and L4 norms, and a product
neighbourhood contained in its genuine coefficient domain. It also intersects
with the original frame packet's common region window.

The model is identified with the literal equation on an open state ball.
`Generic.lean` uses this local equality to identify the actual Fréchet
derivatives. Thus the uniform derivative conclusion is about
`fderiv ℝ (pulledEquation D a) v`, not an independently supplied linearization
or a derivative formalized only at the zero state.

The final ordinary theorem shrinks the radius by a factor of two. This places
the whole requested closed ball strictly inside the open ball on which literal
model equality and state smoothness hold. Uniformity on the closed ball then
follows by restriction. The joint contract applies the same harmless shrinking
to the stated local-S theorem. This step uses no compactness of an
infinite-dimensional source ball.

One source-level issue was found in the initial shared generic draft: the
`ContDiffAt.congr_of_eventuallyEq` argument had its equality reversed. The
reviewer reported the exact Mathlib API; the root removed that symmetry, and the
reviewer observed the correction in the working source. This is an elaboration
issue in the proof draft, not a weakening of the theorem. The corrected source
still requires strict compilation.

## Manuscript correspondence and limits

The inspected manuscript passage around `eq:pair-square` describes the
one-dimensional strip boundary as broken strips and Maslov-two discs on either
boundary, with gluing producing the boundary calculation for the curved
identity. It uses ordinary monotone Floer theory and later the fixed-index
energy bounds to justify the finite boundary calculation.

The new action supplies a local analytic part of the disc gluing construction:
continuous variation, with derivative control, of the actual completed equation
at each positive gluing scale. This is compatible with the manuscript's
geometric gluing claim. No manuscript amendment is indicated by this step.

It does not itself produce a uniform inverse, a nonlinear correction, a collar
at scale zero, compactification, weight multiplication, or the differential
square identity. Those remain separate mathematical obligations. The new
contract and proof scope do not claim any of them, so no additional implication
is being inferred from this local continuity theorem.
