# Independent original-contract review: continuation class addition

## Review boundary

This document records the independent contract and source-interface review for
claim #171, action `capped-weights--continuation-coherent-class-addition`.
It is a design review, not compiler acceptance or acceptance of an implementation
that has not yet been reviewed. The exact original action and source commit are
preserved in `original-action.json`. No mathematical blueprint record is edited.

## Required mathematical conclusion

For the same supplied coherent correction family, there is one later neck
threshold common to the supplied finite allowed carriers of all required
continuation problems. At every larger neck, the full original signed integral
labelled class of the literal recovered map is the sum of the classes of its
original continuation and autonomous components. This equality precedes every
coefficient-character evaluation. The original source, positive weight,
complete ordered chord paths, tracks, preglue, frames, phase and correction
states are retained. The only permitted new choice is the later threshold.

The original eight prerequisites remain in the captured action. In particular,
the correction producer, moving-label attachment and physical recovery
properties must not disappear merely because a universal implication is proved.
A theorem for supplied corrections is useful but does not construct those
corrections or close the open producer action.

## Paper correspondence

The authoritative manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.
The paragraph **Compatible weights for strips** defines a mapping-cone class
from the two triangles of the compactified square and the distinct labelled
sides. Its boundary records the full parametrized asymptotic ends. Sewing
matching ends adds these classes; a longitudinal reparametrization fixing both
ends preserves the class. Thus the intended result is an equality of signed
integral classes, not only an equality of areas, Maslov indices, evaluated
weights or an equality modulo two.

The cylindrical comparison paragraph gives the moving lower side the fixed
coefficient label `C × P'` throughout the isotopy. The analytic moving
Lagrangian boundary is retained; only its coefficient view is enlarged. The
later continuation boundary argument uses multiplication of weights at every
broken end. The proposed radial-homotopy and literal-sewing route fits these
statements. No manuscript amendment is indicated by this contract review.

The manuscript calls the negative end `x` and positive end `y`; the Lean
continuation API calls the negative compactified edge **output** and the
positive edge **input**. The different names must not reverse the sewing order.

## Source-interface map

### Native recovery

`ContinuationSmoothRecovery.RecoveredMap` in
`JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean` records
closed-strip smoothness, the full compactified boundary, complete chord paths
and uniform chord limits for the supplied literal map. It contains neither an
equation nor an energy conclusion.

`ContinuationJets.nativeRecovery` in
`JainFirst/Unconditional/ContinuationJets/CentralRecovery.lean` packages that
map with its original physical equation and integrable continuation density.
Its map is definitionally unchanged; `nativeRecovery_map` exposes this.
Native membership should be derived using these predecessor properties or
accepted as an explicitly supplied recovery with a literal-map equality.
It must not silently be an additional geometric existence assumption.

`ContinuationJets.NegativeFamilyPhysicalJets` and
`ContinuationJets.PositiveFamilyPhysicalJets` show the established pattern for
universal same-state consumers. They quantify the supplied frame family,
threshold, states, regionality, zero and exponential-bound clauses, and then
the three recovery predecessor conclusions. They do not select a replacement
family. No complete coherent-continuation producer record was found in the
inspected source; a new consumer must make this boundary explicit.

### Radial class preservation

The existing
`ContinuationNativeClassLocalConstancy.signedSquareClass_eq_of_regional_native_readout`
in `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/Class.lean`
already gives the exact class equality between the centre and a regional
state. Its underlying radial homotopy stays inside the same tube region and
completion. Every point on the homotopy has the original full ends and traces;
the points need not solve the equation. No energy or derivative convergence is
needed for this purely topological comparison.

For the original framed preglue, feed the exact `FramedSectionAt.centre_map`
and `full_ends`. The theorems
`NegativeBreakingFrames.full_boundary` and
`PositiveBreakingFrames.full_boundary` in
`JainFirst/Unconditional/ContinuationSmoothRecovery/Ends.lean`
give both closed compactified sides for every regional state. They include
the four corners and do not assume closedness of the moving tracks.

### Literal fixed-boundary sewing

The inherited modules
`ContinuationPreglueClass/NegativeCompactReadout.lean` and
`ContinuationPreglueClass/PositiveCompactReadout.lean` already provide eventual
signed-class equalities for the original compact preglues. They retain the
original ChordFlowCoordinates, matching chord, full outer paths and fixed
labels. Their actual geometric premises, including square-neighborhood
retracts and fixed-label closedness, must be discharged for every paper case;
they must not be added as unexplained final paper hypotheses.

The signed orders are:

| Breaking | Original class sum |
| --- | --- |
| Negative | `u.toContinuation.polygonClass + w.polygonClass` |
| Positive | `w.polygonClass + u.toContinuation.polygonClass` |

`sewClass_eq_add` in
`JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean`
proves addition for the literal concatenations. The preglue comparison and
radial comparison are the necessary geometric attachments; the algebraic
sewing identity alone is insufficient.

### Moving coefficient labels

The inherited namespace
`JainFirst/Unconditional/ContinuationMovingCoefficientLabels/` contains:

- `Geometry.lean`: original reassembly and lower-track containment in the fixed
  coefficient label, including selected and relative profiles.
- `NativeView.lean`: `coefficientView`, `movingStripCoefficientView`,
  `endpointStripCoefficientView`, and the corresponding native-map/class
  readbacks. These preserve the original map, equation, energy and endpoints.
- `Paper.lean`: retained original selected K and finite-neck H consumers.

`installedMovingCoefficientClass` and its readback identify the already
installed `commonLabels` with the native lower/upper support presentation.
This transport changes the class type only; it must not change the physical
map or use a different upper support. The final moving conclusion must keep
both directions and the actual selected original K member.

### All nine original paper constructors

`ContinuationJets.PaperPhysicalJets` and `paperPhysicalJets_of_nonnegative` in
`JainFirst/Unconditional/ContinuationJets/Paper.lean` give a current dispatch
template for `RetainedPaperFrames`. The class result must cover:

1. `ordinary`
2. `compactPhysical`
3. `compactFinal`
4. `ordinaryToIncoming`
5. `incomingToOrdinary`
6. `selectedCompact`
7. `ordinaryToSelectedIncoming`
8. `selectedIncomingToOrdinary`
9. `selectedMoving`, for both directions

The same supplied `T` should be passed through every branch. A theorem about
only a newly selected `retainedPaperFrames` value does not cover an arbitrary
coherent refinement of the original admissible choice unless its identity is
proved. Existing nondegenerate-end and actual-geometry APIs may discharge
the compact geometric premises; the literal original frame and state remain
fixed while doing so.

## Conditions for independent acceptance

The full eventual consumer must satisfy all of these conditions:

1. Its equality is in the original integral labelled-class group, with the
   proper complete end chain and signed sewing order.
2. Its native recovery is the literal original tube map of the supplied
   correction state; no alternative solution, cap or parametrization is
   silently selected.
3. The radial path preserves the complete original chord paths and both
   coefficient labels at every point, including all corners.
4. Both compact signs and the original moving directions are proved. Moving
   lower-label enlargement does not alter analytic boundary conditions.
5. Paper geometric hypotheses are proved or precisely identified as original
   predecessor outputs. The desired homotopy or class equality is never an
   assumed field of the final result.
6. One later threshold is chosen over the supplied finite allowed carriers.
   Pointwise eventual equalities for individual breakings are not themselves
   a uniform finite-carrier theorem. No uniformity over every value of an
   uncountable auxiliary parameter is inferred from finiteness of the actual
   selected carrier.
7. The original correction family, positive weight and coordinate region are
   preserved. A radial proof valid for every regional state can legitimately
   avoid using the correction decay bound; it cannot reselect the state.
8. Compiler evidence, exhaustive actual-origin/public-type/body/recursive-axiom
   audit and independent source/evidence review are required before promotion.
   Compilation or source review of a supporting implication alone does not
   establish the complete action.

## Current review outcome

The route is mathematically aligned with the manuscript and has reusable
source support for literal native recovery, radial preservation, both compact
sewings and fixed moving-label attachment. Acceptance of new implementation,
all-nine application, finite-carrier uniformity and executable evidence is
pending. The original action remains Open at this checkpoint.

## Moving-label geometric implementation guidance

The enlarged lower coefficient label is smooth but is not the analytic
Lagrangian boundary of an endpoint strip. Thus the original
`ChordFlowCoordinates` must remain attached to its original endpoint brane.
It cannot simply be retyped to the larger coefficient label to reuse a
fixed-boundary clock theorem. The physical clock comparison can instead be
generalized to the original variable lower track; the component maps are read
through `coefficientView` only in the sewn-square expression.

The exact lower coefficient embedding can be constructed from the existing
`CylindricalGraphBraneAttachment.movedLowerEmbedding G phi edge P`, with
`P = originalHeightData ... (empty, false)`, by taking its product with the
identity embedding of the entire complex plane and composing with the inverse
product associativity diffeomorphism. The recipe is the one in
`cobordismFixedBoundaryLowerEmbedding` from
`JainFirst/Pairwise/CobordismFixedBoundaryCarriers.lean`, replacing the planar
graph embedding by the identity of the complex plane. The exact support follows
from `movedLowerParam_range`, `originalMovedLower_eq_finalLower` and the literal
definition of `movingCoefficientLower`. The upper embedding remains
`(upperBrane edge hR s).embedding`.

`exists_squareNeighborhoodRetracts_of_ambientEmbedding` in
`JainFirst/Floer/CompactControlledEmbeddedRetracts.lean` then supplies the
three retractions using `cobordismFixedBoundary_fullAmbientInclusion`. This
theorem requires smooth embeddings, not Lagrangian labels or compact ambient
target. Nonempty carrier instances can be obtained from the supplied component
boundary points if necessary.

The generic theorems `exists_negative_compactImage` and
`exists_positive_compactImage` in
`JainFirst/Unconditional/ContinuationBreakingFrames/Neck.lean` provide one
compact target set containing every sufficiently long preglue, while preserving
the original variable tracks. Adjoin the compact range of the fixed sewn
square. Reparametrizing the preglue leaves its image inside this same set.
The theorem `exists_pos_fixed_end_homotopy_on_compact` then yields the required
uniform labelled homotopy on this compact set without assuming a compact
cylinder. The lower label is closed by `isClosed_movingCoefficientLower`; the
upper is closed because `upperEmbedding_isProperMap.isClosedMap.isClosed_range`.
All these are source-interface recommendations; their new application still
requires compilation and full type review.
