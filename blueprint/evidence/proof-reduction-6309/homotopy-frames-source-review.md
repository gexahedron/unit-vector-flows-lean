# Independent review: native neck continuity and source gauges

## Proposed accounting

The following five Open actions can be replaced by deductions from accepted
generic geometric statements and the original uniform-frame and preglue
producers:

1. `continuation-homotopies--composition-neck-continuous-frames`;
2. `continuation-homotopies--composition-source-identifications`;
3. `continuation-homotopies--end-breaking-neck-continuous-frames`;
4. `continuation-homotopies--end-breaking-source-identifications`.
5. `continuation-homotopies--end-breaking-phase-slice`.

This proposal is separate from the two coordinate deductions. It does not
retire the original uniform-frame producers, the composition preglue, the
parameter sections, or any inverse, Fredholm, regularity, nonlinear estimate,
equation-continuity supplier. It adds no independent analytic or
geometric existence premise. No new H-specific Lean wrapper or compiler
acceptance is asserted by this review.

The essential witness choice must be recorded at the two still-Open
uniform-frame constructors: use the existing certified canonical splice
constructor and retain its exact formula. For end breaking retain
`NeckRotationFormula` with its fixed central midpoint; for composition
use the raw canonical splice frame with its fixed common-chord anchor,
as specified below. This is a choice of
the witness of an unconstructed existential. It does not identify an
arbitrary supplied frame with a canonical one, and it does not reselect an
already retained physical strip, chord, relative perturbation, weight or
source. Once chosen, the same frames, tubes, planes, readers, completions and
equations are used by every subsequent action.

## The actual issue that the deduction must resolve

The old neck-continuity statements mention uniform convergence of the
transport matrices and of the first jets of the straightened preglue core.
Matrix-value convergence alone does not give convergence of the derivatives
of those matrices. The generic source-gauge constructor needs the full
feature first jet: it must include both physical first derivatives of the
actual frame matrix. Therefore simply citing the old terse neck-continuity
statement and `sourceGaugeFromFeatureJets` would be insufficient.

The deduction below produces this stronger full-jet statement from the exact
canonical matrix formula. It does not insert it as a new hypothesis into an
old supplier. In fact the same argument produces the old neck-continuity
statement itself, so the four frame/source actions can be retired together.

## 1. Canonical frames are already available for arbitrary neck splices

`ContinuationEquationContinuity/MovingSpliceFormula.lean` defines
`NeckRotationFormula` with the following information:

- the two fixed certified component transports;
- their fixed common-end compatibility;
- the literal `NeckSplice` certificate;
- the good-domain certificate for the finite splice formula;
- equality of every actual rotation matrix with `splicedMatrix`;
- equality of both original exterior alignments with `leftAlign` and
  `rightAlign` of that same formula.

Its theorem `exists_neckRotationFields_formula` is generic in the family
`Y`, the neck and its centre. It does not require either component to solve
one fixed continuation equation. Its inputs are precisely fixed smooth
components, their matching constant sphere end, first-derivative bounds,
the actual neck-splice identity, closeness on the splice window and a bound
for the derivative of the preglue. It constructs the certified fixed
transports, the literal formula, the original off-window identities and
the neck-independent frame bound simultaneously.

Use this constructor when choosing the frames in each original uniform-frame
action. The uniform estimates remain obligations of that same action. The
choice creates no extra estimate: the generic theorem returns the formula
with the same estimates. The sphere part of the planar moving-boundary
gauge is unchanged, so this is the same sphere splice underlying the native
moving tube.

There is a necessary distinction between the two frame anchors. In end
breaking the original preglue at the physical midpoint is the fixed central
strip value `w(0,1/2)` once the neck is large. Thus the original normalized
frame has a fixed model anchor. In composition the preglue midpoint varies
with the neck. The theorem `contDiff_movingAssemble p` is only a theorem for
fixed `p`; it must not be used as if it asserted smooth dependence on an
arbitrary changing tangent-chart anchor.

At the unconstructed composition frame producer choose instead the fixed
sphere point `c` of the original complete matching chord as its model
anchor. With generic neck `L=2*tau` and splice centre zero, set

`B_tau(z) = spliceFrame (rawPt c) (unitOrtho c)
  (jointSpliceInput Y 0 Tu Tv c (2*tau,z))`

componentwise. This is the raw canonical splice before midpoint
normalization. `spliceFrame_mem` and `spliceFrame_mulVec` show that each
matrix is special orthogonal and sends the fixed anchor `c` to the actual
sphere component of the preglue. Consequently
`actualFrameFeature_movingFeature c` supplies an actual native tangent
frame and `contDiff_movingAssemble c` supplies the exact smooth ambient
readout of its matrices. The compact carrier is `movingFeatures c Kc`.

The original composition contract requires fixed certified component
transports and uniform bounds, not normalization at a changing midpoint.
The choice therefore does not change an already retained frame. The raw
frame differs from `SpliceData.matrixFun` by the inverse of `align`, or
from the normalized rotation field by a single orthogonal matrix constant
in the physical source variable. The original spatial first-derivative
bound transfers through this constant isometry. This is matrix algebra,
not an additional uniform estimate or a new full-jet premise. Its two
exterior matrices are exactly the original component transports multiplied
by their fixed end alignments. All subsequent source planes and equations
are constructed from this one initial fixed-anchor choice.

The instantiations are explicit:

| Family | Generic frame neck | Generic splice centre | Left/right physical shifts |
| --- | --- | --- | --- |
| Composition at `tau` | `2*tau` | `0` | `+tau`, `-tau` |
| Negative end breaking at `R` | `R` | `-R/2` | `+R`, `0` |
| Positive end breaking at `R` | `R` | `R/2` | `0`, `-R` |

The end-breaking choices also follow from the accepted
`exists_negativeMovingRotationFormula` and
`exists_positiveMovingRotationFormula`, which are generic in the central
continuation datum `K`. At the fixed configuration this datum is the literal
`H_tau0`; no fixed-K taper is imposed by these sphere-frame constructors.

For end breaking retain the sigma-zero frame just described, and then use
the already prescribed `relativeMovingTube W forward S_R tau0 (tau0+sigma)`.
This retains its source, trace planes and original weight. It is the same
choice already fixed by the end-breaking uniform-frame contract.

## 2. Joint smoothness on finite windows is a generic chart-splice result

`PreglueJointSmooth.contMDiffOn_chartPreglue_varying` permits arbitrary
smooth parameter maps for both the half-neck and source point. For
composition set the half-neck to `tau` and the source point to `(s,t)`.
For the two end breakings use half-neck `R/2` and source points
`(s+R/2,t)` and `(s-R/2,t)`, respectively. These give exactly the three
rows of the table, not a change of physical source or a change of the
weight.

The chart conditions in this theorem are needed only on the buffered
window `abs(s) <= 2`. The complete common-chord limit puts both original
components in the same fixed chart on this buffer after increasing the
already allowed neck threshold. A closed small chart ball gives the chart
target condition for the convex splice. This is the original chart choice
and preglue; it is not a new local-coordinate existence theorem. A maximum
over the original finite configuration carrier gives the same permitted
common threshold. In particular there is no assertion of a common threshold
over an arbitrary infinite collection of strips.

The accepted generic compactification theorem
`PreglueCompactification.continuous_parametric_compactifyStrip` uses the
same exact exterior identities and the continuous source shifts. It gives
continuity of the full compactified preglue, including both complete ends.
Thus `Y` is continuous in the compactified-square function space.

The canonical matrix formula is jointly smooth on every finite physical
window. For end breaking the exact identities and smoothness are provided by
`FrameJointSmooth.jointSplicedMatrix_eq` and
`FrameJointSmooth.contDiffOn_jointSplicedMatrix`. Their hypotheses allow
arbitrary `Y` and smooth splice centre `kappa`; they impose no fixed
Hamiltonian. The two end-breaking choices use `kappa(R)=-R/2` and
`kappa(R)=R/2` directly. For composition the input theorem uses the
generic neck `L=2*tau` and `Y(L)=U_(L/2)`, composed with `L=2*tau`,
and the following raw-frame step is used.

For composition use the `hFrame` part of that same generic proof directly:
`contDiffOn_spliceFrame` composed with
`contDiffOn_jointSpliceInput`, with membership in `spliceOpen` supplied by
the retained good-domain certificate. This is the raw fixed-anchor matrix
just defined, followed by `movingAssemble c`. No smoothness of a changing
tangent-chart anchor is asserted.

For end breaking the frame theorem cancels the auxiliary alignment against its transpose
inside the original normalized matrix. It therefore proves smoothness of
the original matrix; it does not replace the normalization or assume the
smoothness of a newly selected alignment.

For any such joint smooth feature formula,
`JointStripJets.featureJet_eq_jointFeatureJet` identifies the literal
closed-strip derivative with the physical partial derivative of that
formula, including both boundary lines. Then
`JointStripJets.tendstoUniformlyOn_featureJet_window` gives uniform
convergence of the full first jet on each fixed finite window as the neck
tends to its base value. The closed-strip operator derivative, not merely
its two pointwise values, is controlled.

The full H clock and profile must be the actual ones.
`NativeRelativeContinuationMovingTracks.contDiff_compactClock_stripParameter`
and `profile_jointSmooth` provide their joint smoothness, while
`compactClock_left`, `compactClock_right` and `compactClock_middle` provide
their literal window identities. The accepted
`NativeRelativeContinuationMovingRelative.translatedData_jointSmooth_hamiltonian`
provides the coefficient continuity required by the composition
neck-continuity contract. The relative parameter remains the originally
selected `c*` throughout. No generic fixed-K theorem is claimed to have
already packaged the complete H family.

## 3. Complete first jets of both fixed continuation pieces can be translated

This point distinguishes composition from the already packaged fixed-K
breaking theorem. In composition both fixed comparison pieces are
translated. It is not sufficient to cite the packaged result that only
translates an autonomous piece.

The original selected endpoint data have zero Hamiltonian. For each of
the two comparison strips the accepted endpoint-jet supplier gives its
actual complete end jets at both ends. The theorem
`MovingJetsFixed.zeroHChord_readoutProfile` is generic in an arbitrary
`ContinuationStrip`, not only an autonomous strip. Applied to each actual
full endpoint chord and the ambient inclusion, it gives decay of the
complete physical derivative of that fixed comparison strip. The chord
is constant because its original endpoint Hamiltonian is zero; it is
not replaced by an arbitrarily selected constant path.

Apply the same theorem to each sphere-coordinate readout. The fixed
certified sphere transports then satisfy the hypotheses of
`StripProductTransport.exists_certified_end_C1`. This gives decay of the
derivatives of all those actual fixed transport matrices at both ends.
Finite products give vanishing derivative tails for the complete fixed
ambient-and-transport feature. Its smoothness follows from
`MovingJetsBound.contDiffOn_movingTransportFeatures`.

Now use the genuinely generic
`FramesJetsFixed.featureJet_translation_of_derivative_tails`. This
proves global uniform translation continuity of the complete first jet.
The accompanying bound follows from
`exists_featureJet_bound_of_derivative_tails`. Both statements cover the
two translated comparison pieces, and also the translated autonomous
piece in either end breaking. For the unshifted central H strip only
its actual global jet bound is needed; it follows from the same endpoint
jets and compactness of the remaining finite window.

This argument only uses positive end rates. It does not lower, recenter
or change the original positive Sobolev weight. The gauges subsequently
act on the source with exactly that retained weight.

## 4. Exterior formulas close the global derivative-continuity gap

`MovingContinuity.continuous_formulaRotationAlignments` is generic in the
parameter space, neck function and splice-centre function. For end
breaking the exact canonical certificates and compactified preglue
continuity from steps 1 and 2 give continuous left and right alignments.
For composition the raw fixed-anchor splice has the fixed component-end
alignments directly, so their continuity is constant. These are finite
matrices constant in the physical source variable, so their physical
derivatives are zero; no parameter derivative of an alignment is needed
for the source-gauge continuity conclusion.

On each open exterior the actual ambient/frame feature is a smooth
finite-dimensional readout of the translated fixed component feature,
the transverse variable and this same alignment. The accepted identities
`FramesJetsReadout.featureJet_eq_readoutFirstJet_of_eqOn` identify the
complete physical derivative of this exterior formula, not just its
value. The theorem
`tendstoUniformlyOn_readoutFirstJet_translated` supplies global uniform
convergence for each translated component, and
`tendstoUniformlyOn_readoutFirstJet_fixed` does so for an unshifted
central component.

For composition the round-trip clock exactly agrees with the original
forward moving clock on the left and the original reverse moving clock
on the right. Thus the original planar pullback centre and frame are
read from those same fixed component features on the two exteriors.
These are `compactClock_left/right`, not a comparison of approximate
clocks. For end breaking the round-trip clock at the fixed `tau0` is
fixed in `R`. On the sufficiently remote autonomous exterior it is the
constant endpoint clock; the central exterior retains the original
fixed central H strip. The prescribed relative sigma gauge is identity
outside its fixed compact source support. On that support its joint
smoothness and compactness apply directly. Hence it preserves the
same local neck-continuity conclusion, and its source planes remain
exactly the original sigma-zero planes.

The generic
`FramesJetsCompact.tendstoUniformlyOn_of_exteriors` now joins the two
global exterior estimates with step 2 on a finite middle window. Its
moving cut positions are continuous in the neck. For composition the
cuts may simply be the fixed `-1` and `1`; for end breaking they are
`-R/2 +/- 1` or `R/2 +/- 1`. It gives uniform convergence of the entire
first feature jet on the whole closed physical strip. It also gives
all the value and straightened-core convergence required by the two
old neck-continuity actions.

There is no uniform-in-neck bound on a neck derivative being assumed.
The conclusion is continuity at each original finite base neck.
The spatial derivative bound already provided by the original
uniform-frame construction is the one needed by the projector/gauge
constructor. These are distinct assertions.

## 5. The resulting source gauges have exactly the requested topology

Use the natural native tubes already prescribed for the two uniform-frame
producers. Their trace planes are the full tangent preimages of the
actual moving branes. Pulling back by the actual planar gauge gives
the same planes for the two original fixed smooth branes.

The compact feature carrier consists of the compactified images of
the two fixed component strips, the fixed closed chart-splice carrier,
the compact clock interval and the compact orthogonal matrix factors.
The original frame bounds give the global spatial first-derivative
bound. The original boundary positions belong to fixed compact
subsets of the actual brane images. This is the literal
`MovingTraceFamily` data of `MovingCanonical.lean`; its first clause
identifies the exact original planes, rather than merely their
dimension or an abstract isomorphic family. The actual tangent/frame
identities and compactness are the same ones already checked in the
coordinate review.

In `nonempty_sourceGauge_ofMovingTrace` only the Base component of its
larger feature tuple is used by the boundary projectors. Its unused
Point and scalar slots may be fixed constants. Thus the source-gauge
application need not identify a fixed compactified source coordinate
with a translated one on the exteriors. The actual H clock remains
inside the planar-pullback Base centre, where the exact clock/readout
arguments above apply.

`MovingSourceGauge.nonempty_sourceGauge_ofMovingTrace` is generic in
all of these geometric families. Given the full first-jet convergence
established above, it builds the actual smooth boundary projector
readouts using `exists_uniformTraceProjectorReadout` and then applies
`FramesProjectionProfiles.sourceGaugeFromFeatureJets`. The latter
constructs the requested `ContinuousWeightedSourceGaugeFamily`.

Consequently, around each base neck, the forward coefficient, inverse
coefficient, and each of their longitudinal and transverse derivatives
are continuous in the bounded-function norm. The gauge at the base
neck is the identity. It preserves the exact original trace planes,
and hence induces an isomorphism of the original completed weight-delta
sources. The already accepted source-gauge operator results give
continuity of the original weighted raw-jet readers in operator norm
and local boundedness of the inverse gauges. No pointwise-only
continuity argument is substituted for these six profiles.

All later consumers must use the single resulting gauge choice, just
as required by the original contracts. Do not select different gauges
independently in continuity, coherent-correction or collar consumers.

## 6. End breaking has one physical phase on the entire original tube region

The same initial end-frame and natural-readout choices also discharge
`continuation-homotopies--end-breaking-phase-slice`. The required statement
is nonlinear: agreement of the tubes only at their centres or first jets
would not suffice.

Fix the original nonstationary autonomous representative `v`.
`ReferenceComponentTest.exists_nonstationary_component_phase_window`
chooses a bounded interior window `abs(s)<B` containing a point with
nonzero longitudinal derivative. Choose one reference neck `R_*` larger
than the original frame threshold, `2*(B+1)` and `B+abs(tau0)+3`. The
original preglue is then exactly the recentered component `v` throughout
this window. At the reference tube use
`exists_smooth_normalized_shifted_reference_component_test` and
`NativeTrinePhysicalPhaseSlicesGraph.exists_augmentedTubeChart`. They
construct the compact smooth covector, its integral normalization and
the inverse of the augmented tube on the entire original fibre ball.
This makes one `OriginalReferencePhase` before any later neck or sigma
is chosen.

On the recentered autonomous window the original retained sphere-frame
matrices have the form `T_v(z) * L_R`, with the same fixed component
transport and an orthogonal alignment constant in `z`. Their relative
matrix ratio between `z` and a fixed anchor `z_*` is therefore independent
of `R`: the two copies of `L_R` cancel. The generic theorem
`RotationAlignment.ambient_rotationModelComparison_of_ratio` supplies
the one constant model-fibre isometry `e_R` which identifies the full
sphere ambient frames throughout this window. Its lift by the planar
identity uses `MovingAlignment.movingAssemble_sphereLift`. The physical
centres are the same actual `v(z)`. The actual round-trip clock is its
constant end clock there; after transverse tapering it is still the
same function of `t` at every neck. Thus the base centres and physical
ambient displacements also agree after planar pullback.

Now use the chosen `FullFibreReadoutNatural`, which states equality of
the nonlinear readout for equal width, centre and ambient displacement
for **all** fibre vectors. On the common original radius ball this gives

`T_(R_*,0)(z-shift(R_*), e_R a) = T_(R,0)(z-shift(R), a)`.

This is the same proof mechanism as
`MovingTube.negative_moving_end_tube_comparison` and its positive
counterpart. Those packaged theorems use the fixed-K taper, so the H
application uses their displayed generic matrix/naturality proof with
the actual constant round-trip end clock. No equality of the two
different clocks away from this window is asserted. The isometry
preserves the original radius; the identity is not obtained by
shrinking to a special small-state neighborhood.

For the relative parameter, the exact theorem
`sectionGaugeMotion_local_tails` quantifies every target point, not just
the centre strip. Its source threshold `abs(tau0)+2` is independent of
the gluing neck and of `abs(sigma)<eta<1`. Together with
`relativeMovingTube_compactTube`, it gives the same fibre identity for
`T_(R,sigma)` throughout the phase window, for every fibre vector in
the original ball. The equalities `relativeMovingTube_radius` and
`relativeMovingTube_region` retain that same ball and every regional
state. The maps of every completed state also agree there directly by
`relativeMovingTube_local_tails`.

`OriginalReferencePhase.pullback` now applies on the entire original
coordinate region and states exactly that the fixed physical phase
of the prescribed recentered map equals the continuous linear
functional `lambda_R(x)`. There is no sigma term. The theorem
`OriginalReferencePhase.functional_nonzero` supplies nonvanishing;
its normalized covector has integral one on the actual longitudinal
translation vector of `v`. Neither the central component nor sigma
is phase-normalized.

For dual-norm continuity of the same functional, use
`ComparisonContinuity.continuous_alignment_of_readout_eq`: the full-ball
readout identity just proved, continuous actual features and injective
reference vertical derivative imply operator-norm continuity of the
already selected `e_R`. This avoids assuming continuity of an arbitrary
tangent-chart model cast. Finally
`OriginalReferencePhase.continuous_pulled_functional` applies to the
exact source gauges from section 5 and the prescribed signed recentering.
It gives the required dual-norm continuity on those same weighted
sources. No additional gauge family, plateau premise, spectral
estimate or radius reduction is introduced.

## Contract and adapter assessment

The surviving uniform-frame producers must explicitly retain the
canonical formula supplied by the accepted constructor. The source
applications are substitutions, exact exterior rewrites, and products
of accepted jet/readout theorems. The only apparent special-case gap
(translation of a continuation piece instead of an autonomous piece)
is resolved by the already generic `zeroHChord_readoutProfile` and
`exists_certified_end_C1`, as detailed in step 3. No new spectral,
elliptic, Fredholm, compactness or infinite-dimensional inverse theorem
is required.

This remains a mathematical deduction on the original objects, not a
claim that the packaged `paperContinuousFrames_moving` theorem has
already been instantiated to H. The retained Open frame producers
still have to construct the H-native tubes and restored equations.
Their dependent consumers retain all those suppliers. The five
retirements remove independent duplicate actions; they do not erase
the work needed to build the actual uniform-frame family.

Before graph migration, archive the complete five original records,
rewire every consumer to the surviving uniform-frame/preglue and
endpoint suppliers, and preserve the original finite carriers and
weights. A graph change that merely deletes the nodes without these
transfers would not implement this deduction.
