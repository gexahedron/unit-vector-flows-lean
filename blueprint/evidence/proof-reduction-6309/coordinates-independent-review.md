# Independent mathematical review: original homotopy coordinates

Reviewer: `recover_review`, 11 December 2026.
Source baseline: `87902d293203e075fdf8d377aa7db3c0acc51da7`.

## Decision

The two original coordinate-recovery actions admit deductions from their
existing geometric suppliers and accepted generic theorems:

- `continuation-homotopies--composition-coordinates`;
- `continuation-homotopies--end-breaking-coordinates`.

The deduction uses the common natural tube/readout choice at the still-Open
uniform-frame constructions. It does not apply to arbitrary independent
neckwise tube choices. This is the same initial witness choice already
reviewed for the homotopy native-continuity reductions, and it must be
recorded when those original existential constructions are implemented.
It does not replace an already selected tube or correction.

**Reverse boundary traces must be derived explicitly.** They are not a
field of `SpatialStripTube`, and forward boundary compatibility alone is
not their proof. The accepted generic converse-trace theorem supplies
them from the same natural tube, its full tangent trace planes and the
original compact boundary carriers. The steps below discharge that input
without introducing a new geometric premise.

This review accepts the mathematical deduction and its scope. It does not
claim a new compiled full-homotopy Lean wrapper, that either frame producer
is complete, or that a native strip has small weighted Sobolev norm.

## 1. Preserve the exact coordinate problem

For composition, fix the retained pair and an admitted neck `tau`. The
physical centre is the literal preglue `U_(b,tau)`. For end breaking, fix
the retained configuration, gluing neck `R`, and the actual parameter
`sigma` of the candidate native strip. The physical centre and tube are
the prescribed

```
relativeMovingTube W forward S_R tau0 (tau0 + sigma).
```

The end-breaking construction retains `0 < eta <= min(1/2,tau0/2)`.
`NativeRelativeContinuationSectionMovingTube.lean` preserves the original
completion, trace planes, radius, value reader, core and region. Its
`relativeMovingTube_map` gives the literal physical map; the candidate's
sigma is never replaced by zero. The physical relative shear is exactly
the identity on the common exterior tails.

Only the radius of the neighbourhood in which native maps are recovered
and the allowed neck threshold are reduced. Neither the original source
norm nor its weight is recentered. In particular, membership in the
original completion is proved; it is not assumed from uniform closeness.

## 2. One native inverse before all necks

`ContinuationNearbyCoordinates/UniformInverse.lean` exports
`exists_uniformNativeRecovery` for an arbitrary smooth ambient readout
over a compact finite-dimensional feature set. Its geometric hypothesis
is an actual native centre and an isomorphism onto its tangent space at
every feature. It has no Floer-equation or fixed-datum hypothesis.

Use the common natural readout from
`ContinuationEquationContinuity/FramesNaturality.lean`,
`exists_uniformCompactNativeTube_natural`. Its centre and vertical
derivative identities identify the readout with the same actual centre
and frame. The compact carriers here are those required by the original
uniform-frame construction, not an additional compactness assumption on
the moduli space. For the edge-first ambient, the existing
`ContinuationBreakingFrames/MovingFrame.lean` supplies
`isCompact_movingFeatures` and `actualFrameFeature_movingFeatures` from
the compact planar carrier and the compact rotation families of the fixed
certified transports.

For composition, use the fixed common-chord sphere anchor and raw
canonical splice specified in `homotopy-frames-source-review.md`, so
the compact actual-frame carrier is literally `movingFeatures c Kc`.
Do not treat the varying composition midpoint as a fixed tangent-model
anchor. End breaking has the fixed central midpoint after increasing
the original neck threshold. These are initial choices at the still-Open
uniform-frame producers; all later tubes and equations retain them.

The centres have one compact carrier before the neck. Each fixed
component map has compact image because its domain is the compactified
square. Translations preserve its image. The literal preglue's remaining
part is the image of the fixed small closed chart ball used for the
common-chord splice. The round-trip clock has bounded range. Applying
the original smooth planar shear, or its inverse, to the product of
that compact interval and these compact carriers preserves compactness.
For end breaking the relative sigma interval is chosen with compact
closure inside its originally admitted interval. No uniform bound on
arbitrary solution images is used here.

`ContinuationNearbyCoordinates/MovingGeometry.lean`,
`continuationPhysicalReadout_actual_frame`, transports the actual centre
and tangent frame through a planar gauge at an arbitrary scalar clock.
Its proof uses the differential of the original gauge diffeomorphism;
it is not restricted to the fixed-K taper. Adjoining the actual H clock
to the finite feature gives the native tangent hypothesis for the same
physical readout. The clock's compact range preserves the uniformity.

Consequently one inverse `Q`, native-distance radius, and value constant
can be chosen before the neck and, at end breaking, before sigma. With
`a(z)` the actual feature and `e(z)` the embedded physical difference,

```
xi(z) = Q(a(z), e(z))
```

recovers the identical native point in the unchanged tube. The theorem
gives `|xi(z)| <= C |e(z)|`. Choosing the map-distance radius sufficiently
small puts every xi value inside any prescribed smaller original tube
ball. The accepted full ambient inclusion is isometric, so the resulting
bound uses exactly the original supremum distance of native maps.

## 3. Derive both reverse boundary traces

The actual source trace planes are the inverse images of the full brane
tangent spaces under the same retained tangent-frame isomorphisms.
Their dimensions are therefore the dimensions of the corresponding
branes. This is the argument exposed as `finrank_planes_false` and
`finrank_planes_true` in `ContinuationBreakingTraces/Fixed.lean`.
It does not hold for an arbitrary smaller subplane, and no such substitute
is permitted.

Apply `ContinuationBreakingTraces/Core.lean`,
`exists_uniform_traceRadius`, separately to the two original fixed
embedded branes after straightening the moving boundary by the actual
planar shear. It constructs one smaller positive radius from:

- the single smooth readout and its compact feature carrier;
- the compact carrier of boundary centres on the actual brane;
- the genuine injective vertical derivative of the same tube;
- the full dimension of the retained trace plane;
- the original forward inclusion of its plane ball into the brane.

All these inputs belong to the natural native-tube construction and its
original frame/tangent compatibility. The generic theorem proves the
converse, so a nearby native point on the brane has its recovered
coordinate in the retained plane. Its radius precedes the feature and
the fibre map, hence also the neck and sigma.

For moving boundaries, the lower-level
`ContinuationBreakingTraces/Moving.lean:gauged_side_iff` is applicable
pointwise with the actual scalar clock and the actual inverse-gauge
support identity. Its conclusion uses the original physical tube and
source plane. The packaged
`nonempty_boundaryTraces_of_movingBranes` is specialized to a fixed-K
taper and must **not** be quoted as a full H theorem. The pointwise
argument and the generic radius theorem have precisely the required
parameter-independent scope. The upper-edge clock is zero, so its
application is the unchanged fixed-brane case.

This establishes the genuine two boundary traces of xi. It neither
chooses a new phase nor claims phase-slice membership.

## 4. Weighted membership from the native ends

Freeze tau, or `(R,sigma)`, only for the membership argument. Every native
H strip in question has the prescribed full endpoint chords, and the
literal centre has those same chords. The original H datum and boundary
tracks agree exactly with their selected autonomous data outside a finite
interval. The same positive weight was chosen before these charts from
the original endpoint spectral gaps.

The accepted generic endpoint engine
`ContinuationEndJets/ZeroHTailEngine.lean` is formulated for the original
raw smooth map on a half-strip with the actual boundary conditions,
zero-H equation and finite tail area. Thus it applies to each frozen H
strip, even though the exported all-family K package is not itself an H
wrapper. The fixed component strips already have the same endpoint
certificates. Their literal translations and the exterior identities of
the preglue give decay for the centre toward the identical full chords.
At end breaking the relative shear is identity in the common exterior.

`ContinuationNearbyCoordinates/JetDifference.lean`,
`memLp_difference_of_common_profile_jets`, therefore proves that the
actual ambient difference has a first jet in the original weighted L4
space. The rate is the minimum of the finitely many rates used for that
map and centre, each strictly greater than the retained delta. It may
depend on the candidate solution. The length of the central interval
may depend on the frozen neck. Neither dependence is an obstacle to
membership, and no uniform weighted norm estimate is asserted.

The generic inverse-coordinate derivative estimate in
`Native/StripAnalysis/CoordinateJetControl.lean` uses the common compact
feature range and the original frame jet bound to control the coordinate
jet by that ambient difference jet. The zero identity `Q(a,0)=0`
is essential: it prevents a spurious nondecaying background derivative
term.

Now apply
`ContinuationNearbyCoordinates/CoordinateJets.lean`,
`exists_weighted_state_of_coordinates`. Smoothness, both actual boundary
traces, weighted jet integrability, small values and pointwise native
recovery give a state in the **original** completion, core and coordinate
region. Its tube map is the entire original compactified native map,
with the stated supremum bound on its continuous coordinate values.

This is the equation-independent proof underlying
`Main.nearbyCoordinates_of_ambientDifference`. That exported packaging
fixes K, so the reduction must use the generic steps above rather than
invent a claim that its declaration already quantifies over varying H.

## 5. Accounting and limits

Both coordinate actions are direct applications after their original
uniform-frame witnesses use the prescribed common natural readout.
Their original frame construction, full native parameter-section
attachment, exact endpoints, original weight, charts and analytic bounds
remain prerequisites. Transfer every original supplier and complete
assumption to surviving consumers when retiring these actions.

No new remainder estimate, source-identification estimate, phase
construction, full-family atlas, native zero correspondence, energy
identity, or compactness theorem is supplied here. In particular the
candidate's recovered state is not assumed small in W1,4, and its equation
zero readback remains the separate original deduction.

The proposed accounting is two fewer independent Open coordinate
applications, with no added Open premise, no status promotion and no
new Lean-compilation claim. The actual count and preservation of peer
reductions must be checked against the exact integration parent.
