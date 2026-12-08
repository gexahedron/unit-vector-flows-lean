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

## Independent source-review addendum at `b257568b`

Reviewer: `/root/trine_equation`, 8 December 2026. This addendum independently
reviews the ordinary-author and root-author changes from
`e29d492ed8703fc05d1a4fe59d66dde47a6d6d2a` through
`b257568b9a8da611a12546bdee798f0de9cc05a5`. The four source digests in the first
review above agree exactly with their committed bytes at `e29d492e`. The
newly reviewed bytes were obtained from the latter immutable commit and also
matched the working tree when inspected.

| Reviewed source at `b257568b` | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean` | `6a8d7f1ed13f5b97a7f27916f541f2115b321def0a369e7753afdeff6186802d` |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean` | `31934957ea253bbec6f44073874ad37a24bd180d674754e5f688a0c1787e2436` |
| `JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean` | `3bc024f99ec0396946dfdc928f96baba69725dc09c8d6bd8b5b67097bfe4f4ff` |
| `JainFirst/Unconditional/DiscEquationContinuity/Main.lean` | `fd614567fa81117221a5c4a4c1ac06a6cb852e0ddd9e390893edcb3bbf857702` |

The manuscript file is byte-identical across the two commits and retains SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

### Delta findings

`OrdinaryBackground.lean` replaces an insufficient simplification of the centre
continuity proof by pointwise `Continuous.congr` and the exact fixed density
isometry's `apply_symm_apply` identity. This proves continuity of the same
literal original centre; it introduces neither a modified residual nor a new
continuity assumption. An explicit local inequality
`ha₀ : (0 : ℝ) < a₀.val` is obtained directly from the existing positive-scale
subtype property and supplied to the interval and base-membership arithmetic.
It is a proof step, not an additional theorem hypothesis.

The three ordinary modules parenthesize the local notation `D` before field
access, so `(D).gauge`, `(D).source`, and `(D).exists_local_window` elaborate to
the already selected `ordinaryFrames W hw stage c node a₀`. These changes do not
choose another gauge, source map, parameter space, or regional window. The
background and exact-model statements explicitly qualify `Floer.closedStrip`,
preserving the intended complete closed-strip readback.

`Main.lean` adds `set_option quotPrecheck false` for notation elaboration. The
joint contract, all quantified carriers, the same-W attachment, closed-ball
radius, actual derivative expression, and theorem premises are unchanged.

No mathematical weakening, new geometric or analytic premise, changed witness,
or paper mismatch was found in this increment. The previous original-contract
conclusion remains valid for the newly identified ordinary/Main source bytes.

### Status and boundaries

This is a source-contract delta review. It does not turn the earlier failed CI
run into a passing run or claim that the repaired modules have compiled. Fresh
strict checking, exhaustive audit execution, and independent review of their
exact-source evidence remain separate requirements. It does not independently
review the author's own `Trine*.lean` implementation or grant mathematical
acceptance of the separate positive-scale-frame prerequisite. The shared
`Readers.lean` and `Generic.lean` repairs are outside this four-file addendum.

## Independent ordinary-model elaboration review at `742ca426`

Reviewer: `/root/trine_equation`, 8 December 2026. The reviewed source is
`JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean` at immutable
published head `742ca4265502e8bf353f3b6602fc0a1cd6baf5d3`, with SHA256
`44a246bde51d0b4412e7bc1865c089242db29a5b145dd407283e5be75931f86a`.
That Git object was fetched and its source bytes matched the recovered working
copy. The reviewed delta is against
`edb9b55027e4efe829962f9b9860fa31cb00df36`.

The only changes in this file make the four original readers' implicit ambient
fibre, retained section family, and positive reference scale explicit. Each
reader is assigned its original continuous-linear-map type in a local `let`,
and the original parameter product is written with fully nested constructors.
The continuity proof instantiates `continuous_readers` with the same explicit
arguments. Unfolding these local bindings yields exactly the preceding
background, physical-value reader, three measured-jet readers, and original
nonzero centre tuple, in the same order.

The repair does not introduce a new reader, frame, norm, section, coefficient,
domain premise, source ball, public API, or mathematical hypothesis. It leaves
the literal equation readback and all theorem statements unchanged. Its purpose
is to constrain type inference before Lean compares the specialized completed
source-space instances; the previous hosted compiler had timed out at the first
reader in the compact tuple expression. No heartbeat or proof-checking option
was increased or relaxed by this change.

The source-contract conclusion remains favorable. This review does not claim
that the elaboration timeout is resolved until the new exact-source compiler
run succeeds, and it does not review the reviewer's own analogous Trine repair.

## Independent ordinary-model parser and explicit-type review after run 48178301904

Reviewed the working OrdinaryModel.lean delta against published mathematical source `742ca4265502e8bf353f3b6602fc0a1cd6baf5d3`, after the authenticated run-5 diagnostics. The reviewed repaired source SHA-256 is `bcbeb06df5de2f9a1bd46c978863f40cc910b8fb42b2a6218bfacd5b144870bb`. No acceptance of a later compiler run is implied.

The private `Q a` notation has been renamed consistently to `SectionAt a`. Its expansion is unchanged: the same retained `W.ordinaryMeasured` section at the same stage, full carrier, node, scale and positivity proof. This prevents the private notation from capturing the generic reader's named argument `(Q := ...)`; it introduces no new section or witness.

Both `restoredParameterDomain` applications and both `restoredBanachEquation` applications now explicitly supply `X := X₀`, `Z := Bkg` and `V := Fibre`. I checked these binder names and the definitions in `JainFirst/Pairwise/NativeOrdinaryTwistedEquationBanach.lean`. They select precisely the types already determined by the unchanged parameter and state. No hypothesis, domain, coefficient, reader, original centre, frame, norm, target or conclusion changes. Public declaration names, strict controls, axiom audit and heartbeat settings are unchanged.

Source-contract review remains favorable. Compilation and exhaustive actual-origin audit are still separate required gates. This independent addendum does not review my own analogous trine explicit-type repair.

## Independent ordinary closed-ball derivative review after run 48180290456

Reviewed the Ordinary.lean repair against the exact source exported by run `48180290456`, attempt 1, corresponding to mathematical head `baaa01458d82bf5462be384573518f2f0a6db2e6`. The repaired source SHA-256 is `51a304b580f1084c83e2ff281c30ca2734feb7a17db92f113ae4fc1cdc10751f`. This is a source-contract review; the next compiler result remains pending.

The two `fderiv` occurrences in `exists_ordinary_closed_uniformC1` now explicitly identify their domain as the original fixed completed source `X₀` and their codomain as `Lp Fibre 4 (faceConformalMeasure c.2.1 node a₀.val)`, given the private abbreviation `Y₀`. I checked this target against the `pulledEquation` definition in Readers.lean and the retained frame target in DiscScaleFrames/LocalChart.lean. It is the original target at the positive base scale, with its original conformal measure and norm. It is not replaced by a flat or scale-dependent target.

The differentiated function is eta-expanded as `fun w : X₀ ↦ pulledEquation ... D a w` (and similarly at `a₁`), with the original fibre, actual `W.ordinaryMeasured` family, and base scale explicitly supplied. This is the identical transported equation. The private section notation is consistently renamed from `Q` to `SectionAt` solely to permit the generic named argument `(Q := ...)`. The notation expansion is unchanged.

All closed-ball quantifiers, radii, neighborhoods, regional conditions, smoothness assertions, value bounds and derivative bounds are unchanged, as is the entire proof body. The shrinking radius remains `r/2`; the derivative remains the actual state Fréchet derivative, controlled in the operator norm of the original source and target. No new hypothesis, witness, public declaration, heartbeat setting or audit change is introduced. I mechanically reversed only this notation rename, private target abbreviation and the two explicit eta-expanded derivative terms; the result exactly matched the previous exported file bytes.

The independent mathematical contract finding is favorable. The repair does not weaken the original equation-continuity action or its uniformity. This addendum does not review my own trine parser repair and does not claim successful compilation of this revision.

## Exact published source binding at `2817737b`

The preceding independent ordinary-source reviews are now bound to published source commit `2817737b05e53ce329d1b6d0672c6894d84675dd`, tree `33f5767ed18cf154729dd6f9c34f235aeb08ea4a`, whose parent is `baaa01458d82bf5462be384573518f2f0a6db2e6`. I read the actual Git blobs at this published commit and compared them byte-for-byte with the reviewed files. The review text through the preceding addendum is itself included in that commit.

| Reviewed ordinary source | SHA-256 at the published head |
|---|---|
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean` | `6a8d7f1ed13f5b97a7f27916f541f2115b321def0a369e7753afdeff6186802d` |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean` | `bcbeb06df5de2f9a1bd46c978863f40cc910b8fb42b2a6218bfacd5b144870bb` |
| `JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean` | `51a304b580f1084c83e2ff281c30ca2734feb7a17db92f113ae4fc1cdc10751f` |

The closed-ball derivative repair is exactly the `51a304b5…` source assessed above. No additional ordinary mathematical delta is hidden by the publication step. Compilation, exhaustive actual-origin audit, and final original-contract acceptance remain pending their own completed evidence; this binding is not a new Lean execution or an approval of my own trine source.
