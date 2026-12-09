# Independent source review: continuation preglue residual

Reviewer: agent `/root/gap_scout`, session `39a2a626808e`.

Action: `continuation-maps--breaking-preglue-error`, compared with the original
action record preserved in `original-action.json`.

Status: scoped source review, with final compiled-contract observations below.
This report does not independently certify all cache/dependency provenance or
constitute whole-contribution acceptance. The reviewer authored `Core.lean`, `Compact.lean` and
`Moving.lean`; this report does **not** represent independent review of those
three files.

## Coordinate transfer

Independently reviewed `CoordinateJets.lean` and its invoked first-jet and
cutoff APIs against their source definitions.

The input is the established end-jet statement for the complete Hamiltonian
chord. Orders zero and one provide the value discrepancy and the discrepancy
of actual within-strip derivatives. The proof does not treat the chord as a
constant path. In particular, its frozen time derivative is retained.

The auxiliary ambient map is `(t, inclusion(map(s,t)))`, and the frozen curve
is `(t, inclusion(chord(t)))`. The time coordinates cancel in their value and
derivative differences. The existing relative first-jet composition theorem
therefore applies with precisely the given rate. There is no halving or other
loss of that rate in this transfer.

The inverse-flow/chart readout is smoothly extended from a neighborhood of the
compact graph of the whole chord. The proof constructs a cutoff that is one
near that graph. It proves that the global extension agrees with the literal
original chart composed with the original inverse flow at sufficiently late
tail points. The resulting equality is a germ within the original closed
strip, so it identifies both the values and the actual within-strip first
derivatives, including at the two boundary edges.

The frozen readout is zero on the whole closed width by `C.back_chord` and
`C.center_zero`. Its within-strip derivative is then zero by equality on the
closed strip and the standard within-derivative congruence theorem. This is
the required cancellation of the full frozen first jet.

The argument assumes only the smoothness of the full chord already contained
in `HamiltonianChord.property.2.2.1`; this was checked directly against
`Floer/StripCore.lean`. The actual chord-flow identity comes from the same
retained `ChordFlowCoordinates`. No additional chord, flow, chart, map or
rate is selected. The auxiliary extension changes none of them.

The inspected APIs have the required shapes: the cutoff supplies an open
neighborhood on which it is one, its support lies in the readout domain, the
cutoff multiplication globalizes the smooth map, `opNorm_prod` gives the
product norm of the derivative pair, and `fderivWithin_congr'` and
`EventuallyEq.fderivWithin_eq_of_mem` identify the frozen and actual jets.
No concrete API mismatch was found by this source inspection. Fresh
elaboration outcomes are recorded in the final receipt observations below.

## Original-weight suppliers

Independently reviewed `EndJets.lean` and `Paper.lean`.

`EndpointRateSupplier` applies to a strip for an arbitrary continuation datum
that is exactly the original endpoint datum on the specified collar. Thus it
also applies to the autonomous component viewed through `Strip.toContinuation`.
For a negative breaking it pairs the continuation output end with the
autonomous input end; for a positive breaking it pairs the continuation input
end with the autonomous output end. These are the correct opposite ends for
the original splice conventions.

The two supplied rates are replaced by their minimum. The proof shows that
the minimum is still positive and strictly larger than the original weight.
The end-jet inequalities weaken to this common rate using `|s| >= 0`. The
maps, endpoint data and full chord paths remain unchanged.

The paper supplier enumerates precisely the nine existing constructors:
ordinary, compact physical, compact final, ordinary-to-incoming,
incoming-to-ordinary, selected compact, ordinary-to-selected-incoming,
selected-incoming-to-ordinary, and selected moving. The ordinary all-stage
supplier includes the protected empty stage. The selected compact suppliers
use the original `Q.data pm i` and `Q.data pp i`.

For the moving constructor the datum is literally `retainedData hQ W p s b`.
The outgoing and incoming rate witnesses use the two original buffered
profiles, and the original family collar identities assign them to the two
ends according to the actual `forward` flag. The incoming admissibility
condition is taken from the constructor's own `he`. The original
`OriginalPacketCylindricalWeight` supplies all these witnesses, at the same
weight. There is no extra residual-decay premise.

## Retained frame and norm transfer

Independently reviewed `Frame.lean`, `Norm.lean`, `Window.lean`, and the relevant original
`FramedSectionAt` / `BreakingFrameFamily` fields.

The ambient comparison differentiates the actual retained readout identity
in the fibre variable. `tube_frame_symm` identifies that fibre derivative
with the inverse of the actual native frame. Compactness of the fixed
feature set and injectivity of the vertical readout derivative give one
inverse norm bound before the neck, centre map or per-neck frame is chosen.
This does not require an equality between two different nonlinear tubes.

`section_zero_norm_le` uses `sectionMap_zero_ae` for the same retained
`sectionMap`. Its weight remains `exp(delta * |s|)`, centred at the original
source coordinate. The ambient-to-frame comparison does not select another
frame family. The final generic norm theorem quantifies over the supplied
`T` and every proof that `R >= T.start`.

The window calculation uses exactly the closed longitudinal interval of
width two and the open transverse interval of width one. Its measure for
the restricted original strip measure is two, independent of the window
centre. On this window `|s| <= R/2 + 1`; the original weight contributes
`exp(delta) * exp(delta*R/2)`. The unweighted rate `exp(-rate*R/2)` therefore
leaves precisely `exp(-(rate-delta)*R/2)`, with the fixed additional norm
factor `2^(1/4)`. No translated weight or enlarged support is used.

Consequently this leg of the proof concerns the original restored completed
equation, rather than only an auxiliary coordinate residual. It also remains
applicable to a later admissible retained family selected for neck continuity.
It does not assume or establish the separate full-fibre naturality contract
needed by the phase-slice work.

## Final all-nine statement

Independently reviewed the completed `Main.lean` against
`ContinuationBreakingFrames/Paper.lean`, the exact moving-collar declarations,
and the original action record.

`ResidualDecay` has the required order of quantifiers: there exist a positive
exponent and a positive constant, followed by an eventual assertion over the
neck length, followed by every proof of admissibility of that neck. The norm
is literally the `StripLp 4` norm of `(T.frames R hR).sectionMap 0`. Its positive
constant is stronger than the original nonnegative-constant requirement.
The eventual assertion is nonvacuous for sufficiently large necks because
`T.start` is one fixed real number.

The negative generic theorem uses the continuation component's output tail
at negative infinity and the autonomous component's input tail at positive
infinity. The positive theorem uses the opposite pair. Each reads the same
full matched chord `x` and its original smoothness property. The coordinate
constants are enlarged to their sum, while the actual common rate is retained.
Passing from `exp(-rate*|s|)` to its two signed forms uses only eventual
`s >= 0` or `s <= 0`. The final exponent is `(rate - delta)/2` and is strictly
positive by the original surplus rate.

`CompactResidualBounds` and `MovingResidualBounds` each quantify both signs,
all outer and matched chords, and all continuation/autonomous component pairs.
They refer to the sections of the supplied retained family. The compact and
moving generic proofs require finite-dimensional chart targets explicitly;
the actual paper targets are the canonical finite-dimensional coordinate
spaces in the existing `RetainedPaperFrames` definition.

`PaperResidualBounds` enumerates all nine original constructors and quantifies
every member of each stored continuation family. `paperResidualBounds` takes
only the original packet weight, original problem, and given retained family.
It discharges the rate suppliers with `paperRateSuppliers`, and the two exact
collars with the actual stored family collar identities. The moving branch
uses the original buffered window and its exact tracks, with the original
forward flag. The nested positivity projection was checked against the
definitions: `OriginalPacketCylindricalWeight` contains `EndTupleWeight`,
whose false-end component begins with `0 < delta`.

The theorem does not retain coordinate-tail, physical-residual, frame-bound,
or new weight hypotheses. Its universal quantifier over the given original
family also covers admissible families subsequently selected for continuity.
`retainedPaperResidualBounds` specializes it to the literal existing
`retainedPaperFrames` expression, rather than choosing a replacement family.

No original-contract mismatch was identified in this independent source
review of `Main.lean`. Kernel and executable-audit observations appear below.
The physical cancellation and splice estimates in the reviewer's
own three modules require a different reviewer.

## Explicit thresholds and audit source

Independently reviewed `Consumer.lean`. `CentreEstimate` fixes the positive
exponent, nonnegative constant, and a threshold at least `T.start` before
quantifying the neck. `ResidualDecay.centreEstimate` takes the maximum of
the original start and the eventual-bound threshold. The original section
and every proof of its validity remain unchanged. `ResidualDecay.mono`
uses the original `BreakingFrameFamily.mono`, which changes only the start
and feeds the composed validity proof to exactly the original frames. The
same exponent and constant survive that allowed threshold increase.

The audit source was also inspected. Its inventory includes all eleven
implementation origins and all fifty-eight required named public heads. It
checks public visibility, actual owner, declaration kind and closed types,
and enumerates every actual-origin declaration, including private and
generated declarations, for recursive standard-three axiom checking.
It prints public types and origin/axiom records, and also the bodies of the
five contract definitions (`ResidualDecay`, the compact/moving/paper bounds,
and `CentreEstimate`) so their actual quantifiers can be inspected. Five
copied diagnostic messages were corrected to name the current lane. This
paragraph records inspection of the gate's source. Its fresh execution is
reported separately below; final repository attachment and independent
whole-contribution acceptance remain separate requirements.

No manuscript mismatch was found in the independently reviewed components.
This statement is limited to the source components listed here and does not
itself determine the action's final status.

## Reviewed source snapshots

The first elaboration amendments were also inspected. The coordinate
transfer changes give explicit types to the original derivative difference
and the two projections, and spell the Boolean tail condition as
`out = true`; they preserve its functions, germs and rate. The generic
coordinate proof's subsequent shape fixes expand only the local names of
the actual and frozen ambient maps, and state their frozen value and
readout value at the identical source point explicitly before rewriting.
The closed-strip derivative germ and its rate are unchanged. The generic
matched-end suppliers now explicitly carry the boundaryless model instance
required to regard the autonomous strip as a continuation strip. That
instance is already present in both generic final residual theorems and
in every original paper target, so this does not add a premise to the
all-nine paper statement. The paper suppliers rename an inner upper-track
hypothesis to avoid shadowing the original ambient upper-brane hypothesis.
The actual endpoint supplier arguments and original data are unchanged.
The next paper-supplier amendments were checked against the original lower
brane definition: its model is precisely the fully qualified
`GraphCoefficients.NativeVertexSupport.nativeVertexModel`. Parentheses
only disambiguate projections from the buffered-window notation. The two
moving endpoint suppliers are now elaborated after the original collar
rewrites, with the same incoming/outgoing profiles in each Boolean case.
The four ordinary/incoming bridges rewrite the original support identity
in the goal before applying the same ordinary endpoint supplier. These
changes preserve all nine branches and introduce no new weight or endpoint.
The subsequent moving-track repair uses the published `track_start_eq`
and `track_finish_eq` lemmas from `ContinuationBreakingPreglue.ClassesMoving`,
as the original paper preglue and frame constructors do. Their assumptions
are exactly the same stored negative and positive collar fields. Their
Boolean cases give the same buffered incoming/outgoing lower branes; they
bridge the two namespace presentations of the original track without
changing the theorem's track expressions or selecting a new track.
The first norm-transfer amendments were also inspected: the two actual
zero-section frame identities now explicitly prove that evaluation of the
zero vector is zero, then transport the dependent `tube_frame` through that
equality. Transport of the actual centre through `mfderiv` is
expressed using congruence of an explicitly ambient-valued function. These
are the same original centre equalities, with no change to the frame,
uniform constant or physical norm hypotheses.
The next norm-transfer join replaces simplification through derivative
coercions by explicit congruence of readout evaluation and of the native
frame norm. It uses precisely the same established frame equality, then
the original generic frame theorem, followed by the same centre equality.
The first final-assembly repair explicitly names `Floer.closedStrip` in
the four raw-tail bounds, matching the already proved coordinate and
physical APIs. It expands the moving model and target in the variable
declarations to the identical product model and cylindrical target used
by `ContinuationBreakingFrames.Paper`. Removing the two captured-variable
notations does not change those types. Every bound predicate, both signs,
the nine cases, original frame witnesses and all hypotheses are unchanged.
The consumer's linter repair removes only the unused boundaryless-model
and finite-dimensional-ambient instances from its section variables. Both
corollary proof bodies and conclusions are unchanged; their logical
threshold operations do not require those extra geometric assumptions.
This does not strengthen any premise of the original paper statement.

The authenticated hosted `5b234` packet was inspected for the final
assembly: `Main.lean` at the hash below passed with stable inputs. The
then-current consumer failed only those unused-instance lints; their
subsequent successful repair is included in the final receipt below.

SHA-256 values at this checkpoint:

| File in `JainFirst/Unconditional/ContinuationPreglueResidual/` | SHA-256 |
| --- | --- |
| `CoordinateJets.lean` | `9ef4dc957964e6c9efb5e7d45ad25d0ff3a711bd2b0457d8bc8009badb868d39` |
| `EndJets.lean` | `c8a58ad18132973a2a678137fad0df31b5eec81e3cc32e399bcba6a150dc4bf3` |
| `Paper.lean` | `8a5bd38ee35f08fbc8b3d7d666bf3d462347c4a84f02fefb0425d4e82acff972` |
| `Frame.lean` | `5658396fe1c8bf1f8ceb1fb912111bd4bd885113e173c2bcb9a1e58f00ad8458` |
| `Norm.lean` | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` |
| `Main.lean` | `0dd114746ea21f9bf57e8de8d90a397a4bbbd79bdfcceb1bcceb4a2fe98e0374` |
| `Consumer.lean` | `cf8cd20786a0f597a3d40748d25919b49fcfa8336e00421115a7cd07f66695c6` |
| `Window.lean` | `6d39e20838bb1d0615b0a7e5fcbd53b16ec1e733ec39de7260b529b6fc4be209` |

Subsequent source changes need review against this checkpoint; these hashes
are source identifiers, not build receipts.

## Final compiled-contract observations

The retrieved hosted packet for proof checkpoint
`f02f13163d0743de61a7ad85c40cfc55db97dc4c` was inspected through its
`evidence/run/strict-results.json` and
`evidence/run/logs/JainFirst.Unconditional.ContinuationPreglueResidual.Audit.log`.
All twelve strict records pass,
each records stable inputs and all six output companions, and the twelve
recorded source hashes match the current checkout. The receipt correctly
labels compiler results as still requiring independent audit review.

The executed audit reports 243 actual-origin declarations across the eleven
implementation modules: 119 exported and 124 private. It checks all 58
required public heads, and the only reported recursive axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The actual printed types of `paperResidualBounds` and
`retainedPaperResidualBounds` were compared with the source review and the
original action. They retain the original graph/end-family context and
packet weight, quantify the original paper problem and supplied retained
family, and expose no new coordinate-tail or residual-bound premise. The
specialization uses the literal original `retainedPaperFrames` expression.

The five actual printed contract bodies were also inspected. The compact
and moving predicates quantify both signs and every matched pair. The
paper predicate contains all nine original constructors and every family
member. `ResidualDecay` fixes positive constants before the eventual neck
bound, while `CentreEstimate` fixes an admissible threshold before all
larger necks and all validity proofs. Both use exactly
`(T.frames R hR).sectionMap 0`. The printed consumer types confirm the
threshold extraction and the original `T.mono` transport.

These observations support the reviewed Main/Consumer contract correspondence.
They do not replace the fresh referee's whole-contribution acceptance, and
they do not make this author an independent reviewer of Core/Compact/Moving.
