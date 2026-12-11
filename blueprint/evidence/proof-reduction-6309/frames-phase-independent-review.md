# Independent review of the homotopy frame, source and phase deductions

Reviewer: `literature_paper`, 11 December 2026. Source baseline:
`87902d293203e075fdf8d377aa7db3c0acc51da7`.

## Decision

**Mathematical/source-interface review: PASS** for the five deductions in
`homotopy-frames-source-review.md`, with its explicit fixed-anchor composition
choice. This review covers both neck-continuity actions, both source-identification
actions, and the end-breaking phase-slice action. It does not assert that a new
H-specific wrapper has compiled or that either original uniform-frame producer
has been completed.

The reduction is valid for one common natural tube/readout chosen at the two
still-unconstructed original frame producers. It is not a theorem about arbitrary
independently chosen neckwise frames. The original completed sources, positive
weight, full trace planes, physical maps, perturbation parameter, original
corrections and every analytic supplier must remain attached to that choice.

## 1. The changing composition anchor was a real issue and is resolved

`ContinuationBreakingFrames/MovingFrame.lean` proves
`contDiff_movingAssemble p` with **fixed** `p`. Its `movingAmbientFrame` uses
the sphere value at the physical midpoint as its anchor. For an end-breaking
preglue, the midpoint is exactly the unchanged central strip value once the
splice has moved away. For a composition preglue, the midpoint generally varies.
Smoothness of its normalized rotation matrices alone therefore would not justify
smoothness of the assembled native frame. A tangent-chart model cast cannot
silently be treated as globally continuous in a changing anchor.

The revised choice repairs this at the original unconstructed composition frame:
use the fixed complete matching chord's sphere point `c` and the raw canonical
matrix `B_tau(z)` before midpoint normalization. The generic declarations
`spliceFrame_mem` and `spliceFrame_mulVec` in
`StageGluing/Frames/Transport/SpliceFunction.lean` prove that this matrix is special
orthogonal and takes `c` to the actual sphere position. Thus
`actualFrameFeature_movingFeature c`, `frameOfActual`, and
`contDiff_movingAssemble c` give the required actual smooth tangent frame.

There is no new derivative estimate hidden in this choice. If the previously
bounded normalized matrix is

`Q_tau(z) = B_tau(z) * B_tau(z_*)^T`,

then `B_tau(z) = Q_tau(z) * B_tau(z_*)`. The last factor is orthogonal and
constant in the physical source variable. Hence differentiation in either
source direction transfers the existing bound by right multiplication by a
constant isometry. The exact exterior transport formulas transfer by the same
algebra. The original frame contract did not require a moving midpoint
normalization; all later objects are built once from this permitted fixed-anchor
witness.

## 2. Full feature-jet continuity is derived, not assumed

The generic `exists_neckRotationFields_formula` quantifies arbitrary smooth
component maps and a neck-splice family. Its hypotheses are component derivative
bounds, the actual splice identity, closeness in the splice window and a bound
for the preglue derivative. These are the original frame/preglue requirements;
there is no fixed continuation-equation premise. The substitutions are literal:
composition uses generic length `2*tau` and centre zero; the negative and
positive end cases use length `R` and centres `-R/2` and `R/2`.

On finite windows, `contDiffOn_chartPreglue_varying`,
`contDiffOn_jointSpliceInput`, `contDiffOn_spliceFrame` and the normalized
`contDiffOn_jointSplicedMatrix` prove joint smoothness of the appropriate actual
formula. `JointStripJets` identifies its physical first derivative, including
both boundary lines, and gives uniform convergence on compact windows.

The unbounded exteriors require more. I checked that
`MovingJetsFixed.zeroHChord_readoutProfile` accepts an arbitrary
`ContinuationStrip`, not only an autonomous strip. The original selected
endpoint data have zero Hamiltonian: the actual-family readback declarations
`NativeCylindricalAdmissible.ActualFamily.hamiltonian_zero` and its aligned
counterpart provide that fact for the chosen endpoint data. Their original full
end jets therefore control the entire physical derivative toward the actual
constant endpoint chord. The fixed certified transport theorem
`exists_certified_end_C1` gives the corresponding matrix derivative tails.

`FramesJetsFixed.featureJet_translation_of_derivative_tails` applies to each of
the two comparison strips in composition. It supplies translation continuity
of values and the full physical derivative in uniform norm. Its separate bound
theorem supplies a global first-jet bound. The generic exterior readout theorems
and `FramesJetsCompact.tendstoUniformlyOn_of_exteriors` combine these facts with
the finite-window result. Thus the `hj` premise in the source-gauge constructor
has an actual proof; it is not added as a new Open hypothesis.

The round-trip clock is the original H clock. Its compact range, exact exterior
identities and joint smoothness are provided by the original moving-track
declarations. The Hilbert perturbation remains the selected `c*`. None of this
changes or recentres the exponential weight. The source-gauge theorem only uses
the actual base feature in the auxiliary feature tuple; its otherwise unused
source/clock slots can be constant. Consequently no identification of a fixed
physical compactification coordinate with a translated one is necessary.

## 3. Source planes and norms are the original ones

`MovingSourceGauge.nonempty_sourceGauge_ofMovingTrace` requires the full
`MovingTraceFamily`: the source planes are literally the inverse images of the
full tangent spaces of the two original embedded branes under the same frame.
It also requires compact boundary carriers and an actual-frame certificate.
These are supplied by the common natural frame construction after the actual
planar pullback; mere plane dimensions would not suffice.

The theorem constructs smooth projector readouts and invokes
`FramesProjectionProfiles.sourceGaugeFromFeatureJets`. Its conclusion is the
actual `ContinuousWeightedSourceGaugeFamily`, with continuity of the forward
and inverse coefficient profiles and their physical derivatives. It acts on the
original weighted completion and is the identity at the base neck. The result
is stronger than pointwise coefficient continuity, and no small weighted norm
is inferred from a small uniform map distance.

## 4. The phase comparison holds on the entire original fibre ball

I checked the exact contract of `OriginalReferencePhase.pullback`. It requires
the same tube radius and equality of the two tubes for **every** fibre vector
in the original ball throughout the phase-test window. Zero-section agreement,
derivative agreement, or sigma-independence alone would not meet it.

The revised proof meets that contract. On the fixed autonomous window, the
canonical matrices have the same component transport times a source-constant
orthogonal alignment. Cancelling those alignments gives the ratio hypothesis of
`ambient_rotationModelComparison_of_ratio`. The resulting constant sphere-fibre
isometry lifts by `movingAssemble_sphereLift` to an identity of the complete
ambient displacements, with planar component unchanged. Width and pulled-back
centre also agree because the original round-trip clock has the same exact
endpoint value throughout this window.

`FullFibreReadoutNatural` is an equality on the entire fibre, depending only on
width, centre and ambient displacement. It converts the frame identity into the
required nonlinear tube identity. The same readout and radius were chosen before
the neck. The reference tube can therefore be one original sufficiently late
neck, without reducing the original ball.

For all admitted sigma, `sectionGaugeMotion_local_tails` states identity of the
relative shear for **every target point** beyond its fixed source threshold.
`relativeMovingTube_compactTube` then gives the same whole-ball equality at
sigma. Its radius and region equalities retain every original regional state.

The generic normalized reference-component test and augmented tube chart supply
one compactly supported smooth physical covector and its normalized integral.
`OriginalReferencePhase.pullback` gives the exact state-linear functional with
no sigma term. `functional_nonzero` supplies nonvanishing and the existing
kernel theorem gives a closed codimension-one slice. The central continuation
component and sigma are not normalized by a phase.

Finally, `continuous_alignment_of_readout_eq` derives operator-norm continuity
of the same isometry from the whole-ball identity and the injective reference
vertical derivative. `continuous_pulled_functional` then uses the **same** source
gauges already constructed. This avoids an unjustified continuity claim about
varying tangent-chart model casts and supplies the required dual-norm continuity.

## Accounting

These five actions can be retired as independent unfinished applications once
their complete original records, dependencies and the initial witness choices
are transferred as prescribed. The two coordinate actions have a separate
review. This review counts no extra analytic construction as proved and no
external theorem as imported. The original uniform-frame, native-section,
inverse, remainder, equation-continuity, compactness, energy and class obligations
remain. The mathematical simplification removes repeated frame/source/phase
application work by deriving it from the generic constructions already present.
