# Independent physical residual source review

Reviewer: agent `/root/norm_transfer`, session `39a2a626808e`.

Action: `continuation-maps--breaking-preglue-error`.

Status: independent mathematical and original-contract **source review** of
`Core.lean`, `Compact.lean`, and `Moving.lean`. Their author is the separate
agent `/root/gap_scout`. This reviewer authored the window/frame/norm transfer
and final assembly; this report does not count as independent review of those
components. Kernel elaboration, exhaustive axiom checks, imported cache
qualification and final acceptance remain separate requirements.

## The original geometric equation

`ambient_residual_eq_chart_derivatives` starts with the actual
`continuationNativeResidual K m z`, read through the given ambient embedding.
It does not replace `K` by a separately chosen datum. The input exact-collar
identity identifies the actual coefficients at the source point with the
original endpoint datum `P`.

The coordinate tube is literally the retained chart inverse followed by the
retained Hamiltonian flow. The chain rule splits the transverse derivative
into its flow-time term and the derivative of the coordinate field. The
Hamiltonian-flow identity makes the first term equal to the ambient image of
the original Hamiltonian vector field. Subtraction in the physical residual
cancels this term. The remaining longitudinal and transverse terms involve
only the derivative of the same coordinate field, with the original almost
complex structure in the latter term.

The auxiliary ambient almost-complex map is constructed using the existing
smooth retraction theorem. Its application to the embedded actual tangent is
proved to equal the embedded original almost-complex tangent action. The
extension is used only to obtain a coefficient norm bound; it changes no
physical coefficient or equation.

`exists_ambient_residual_chart_bound` takes its uniform constants on the
compact set `[0,1] × closedBall 0 r` in the finite-dimensional retained
coordinate space. This is a fixed coordinate ball, not a compactness
assumption on the target manifold. The radius and the comparison constant
precede every map, coordinate field and neck length. The resulting estimate
is an estimate of the actual ambient physical residual.

## The literal two splice formulas

Reviewed `negativeCoordinate` and `positiveCoordinate` against the original
`ChordFlowCoordinates.negativeSplice` / `positiveSplice` definitions. The
negative formula centres the cutoff at `-R/2` and translates only the
autonomous strip by `+R`. The positive formula centres it at `R/2` and
translates only the autonomous strip by `-R`. The continuation component
stays at its original source coordinate in both cases.

The germ theorems use the original `NegativeBreakingPreglueAtLength` and
`PositiveBreakingPreglueAtLength` records. Their `neck_chart` field has the
buffered width-two hypothesis. This supplies a genuine open neighborhood of
every point in the closed width-one splice window, including its two seam
endpoints. It proves that the actual physical preglue has the asserted
literal chart formula there. Differentiability is then recovered from the
actual smooth physical preglue and the inverse-flow/chart identity.

The reused `preglue_C1_of_within_tails` theorem was checked against its source
in `Native/BlockG2NeckLinearization.lean`. Its assumptions control the actual
within-strip first jets of the opposite matched tails, and its conclusion
controls the ordinary derivative on the open strip. Its interpolation
parameter is `R/2` in the present formulas. Exact translation identities for
the Fréchet derivative preserve its derivative norm. Thus the bound is
`B * exp(-rate * R/2)` at the actual splice, with the same tail rate.

The coordinate field eventually lies in the fixed compact ball because the
positive-rate exponential tends to zero. The actual `splice_exact` field
then supplies the exact coefficient identity used in the physical estimate.
Every radius, coefficient bound and interpolation constant is chosen before
the neck length. The proof does not assume the desired physical estimate.

## Same retained sections and unchanged weight

`Moving.lean` applies these estimates to any original
`NegativeBreakingFrames` or `PositiveBreakingFrames` value. The preglue and
off-window equation identity come from that supplied value's `preglue_at`
field. There is no new choice of a frame family and no continuity assumption
on the per-neck choices.

The generic norm transfer receives the two literal centres `-R/2` and
`R/2`, with the original weight `delta`. It is given the actual residual on
the width-one window and the original residual's exact vanishing outside
that window. It returns the norm of the same retained
`(T.frames R hR).sectionMap 0`. Its positive exponent is
`(rate - delta)/2`, justified by the original strict end-weight gap.

Consequently the physical estimates and their connectors apply to both the
compact sphere-product targets and the moving selected endpoint target.
No target compactness, altered weight, shortened chord, replacement
coordinate chart, replacement preglue, or assumed residual conclusion was
found in these statements or proofs. No mathematical mismatch with the
original action contract was identified in this review.

## Reviewed source snapshots

| File in `JainFirst/Unconditional/ContinuationPreglueResidual/` | SHA-256 |
| --- | --- |
| `Core.lean` | `218b4156d8138d98a05f690613d37447b3e8e23f082607790bd8964a6d22d4f9` |
| `Compact.lean` | `75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497` |
| `Moving.lean` | `a87145c7bf3ddcd2ef3319dc1578ee1e052b7f9f5cccbe02a412a975b3a1b051` |

The revised Core proof was re-reviewed after its typed model-space derivative
transports were made explicit. Its centre transport and the local model
almost-complex endomorphism preserve the original Hamiltonian cancellation
and introduce no new mathematical premise.

The revised Compact proof was re-reviewed after exposing the same product
band, the strict buffered-window inequality and the exact derivative
translation equalities. Its splice support, original positive/negative
translations, radius and rate are unchanged.

These are source identifiers, not build receipts. Later changes require
review against this checkpoint. The original action remains Open until its
separate compilation, axiom-audit and acceptance gates are satisfied.

The final Compact sequencing edit was independently checked by reversing
exactly the two `; ring` substitutions and recovering the prior reviewed
source digest. It fixes warning-as-error lint without disabling any linter
or changing the mathematical proof. A successful strict rerun remains
required.

The Moving name-resolution repair was independently verified by reversing
exactly the targeted canonical BraneData namespace open and the two
nonnegative-division lemma substitutions, recovering the prior reviewed
source digest. Its statement, original frame family and estimate are
unchanged. Final strict compilation remains a separate gate.
