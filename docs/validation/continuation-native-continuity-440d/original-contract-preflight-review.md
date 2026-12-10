# Independent original-contract preflight review

Reviewer: `coordination_review`, separate from the implementation author.

Status: **design review only; implementation and executable evidence are not yet accepted.**

## Fixed inputs

The reviewed main baseline is `f733b04cb5f19babacbc90228efbb5179a9dc8e4`. The claimed action is `continuation-maps--breaking-native-continuity`, issue #188. Its three original prerequisites are unchanged:

1. `continuation-maps--breaking-coherent-corrections`;
2. `continuation-maps--breaking-equation-continuity`;
3. `continuation-maps--breaking-smooth-recovery`.

The target concerns the literal restored maps of the supplied coherent correction family, continuously in the original neck ray, with values in continuous maps from the entire compactified square. The weight, source spaces, preglues, frame family, phase, complete chord paths, boundary tracks, states and selected family are fixed. The proposed stronger result should preserve even the supplied threshold, rather than invoke the permission to increase it.

## What the predecessor contracts actually provide

The coherent-corrections action already states local continuity of the inverse-gauged correction states in the fixed source at each base neck. Its correction clause also gives regional membership. Those are legitimate projections of the original prerequisite, not new continuity or existence assumptions about the physical map. This action need not reconstruct Newton corrections, prove their uniqueness again, or assume continuous dependence of the final maps.

The ordinary template `NativeOrdinaryCoherentContinuity.continuous_physicalMap_of_fixedSource` uses precisely the geometry-to-map argument. The continuation target should preserve the original one-phase continuation family and its untranslated central component; the ordinary two-phase geometry must not be substituted.

Smooth recovery is already a universal implication for regional zeros of the same supplied frames. Its consumer `FamilySmoothRecovery.recover_coherent_states` retains the given states and threshold. The continuity conclusion itself is about their literal `tube.map`; no equation or energy premise is necessary to prove that map property. A later consumer may expose the same map of an actual native strip without changing the map.

## Pinned upstream equation-continuity interface

Live PR #134 remains draft and unmerged, at source `ce64be11f681e2d7f4a14d503af8c8fc723df174` on `codex/continuation-equation-continuity-20261209-830f`. Its published description records 57 fresh strict roots and mathematical/content review, but its original raw archive publication is blocked by its own pending explicit approval. This review does not authorize or perform that publication, copy those implementation sources into this contribution, merge the PR, or treat the unmerged result as current main.

The following exact source contracts were inspected at that pin:

- `EquationNativeContinuity.HasLocalGaugeNativeC1` retains `Continuous (equationJetBackground W)` and continuity of the original offset *before* its local-ball existential.
- `EquationNativeContinuity.continuous_features_of_equationJetBackground` derives continuity of the actual compactified feature maps from that retained background, using density of the finite strip.
- `EquationGaugeReaders.continuous_actualSourceGaugeValues` supplies operator-norm continuity of the actual weighted source value readers.
- `NativeTube.continuous_familyNativeMap` derives compact-open continuity of the literal physical tube maps for arbitrary continuous **regional** states from the two preceding geometric properties. Its compactification proof includes both full chord faces.
- `Retained.PaperRetainedIsContinuous` certifies the literal original `RetainedPaperFrames` value in all nine constructors. `continuousRetainedPaperFrames_continuous` certifies exactly `continuousRetainedPaperFrames`, not the old arbitrary frame selector.

These retained global geometric certificates permit a full-regional consumer. Merely applying the small-ball conclusion of `HasLocalGaugeNativeC1` would require fitting the supplied correction family to that same ball; this has not been supplied by the target's statement and must not be silently assumed. The full-regional route avoids the issue without changing the original radius or threshold.

There is a useful quantifier improvement: the retained background continuity does not depend on the existential gauge in the upstream local certificate, and the actual value-reader theorem applies to any supplied continuous weighted gauge with the same planes. The adapter can therefore extract the background certificate from one upstream witness and establish regional readout continuity for the correction family's own arbitrary supplied gauges. It need not choose new gauges or identify distinct existential witnesses.

## Proposed proof and independent conditions

A main-only local-to-global theorem may take a universal regional readout continuity property for the original source gauges and prove continuity for every supplied regional state family whose inverse-gauged coordinates are continuous at each base. This is a useful intermediate theorem: the premise concerns all regional states, and must be proved geometrically rather than assumed for the chosen correction states.

For acceptance of the original action, a separately pinned concrete adapter must discharge that universal geometric property from the exact upstream certificate above. The original action explicitly supplies physical readout continuity on one local source ball; a main-only theorem assuming a larger regional continuity property is not, by itself, the full original contract. The actual upstream retained-background result supplies the stronger property, but this adapter must be checked before the original action is promoted.

The final review will verify:

1. The source gauge used to read the corrections is the very same gauge used by the geometry certificate; no unrelated existential gauges are silently identified.
2. Each recovered map is definitionally or provably the literal original `tube.map` of the same state, rather than a new selected representative.
3. The global domain is the original subtype `Set.Ici N`, including its left endpoint with the induced topology. A theorem on a later ray, a punctured ray or only a neighborhood of each point in the larger ray is insufficient unless restricted correctly.
4. The target is `C(ChordInterval × ChordInterval, M)` with its native compact-open topology, rather than pointwise convergence or continuity on finite strip windows.
5. Local statements use only coordinate continuity near the current base, not an additional globally continuous choice of gauges or a new compactified-map continuity hypothesis.
6. All eight compact `PaperContinuation` branches and the selected-moving branch are attached to the original retained family; the moving direction is arbitrary, and both breaking signs are present.
7. All complete chord paths, endpoint carriers and moving boundary labels are inherited literally. No scalar endpoint substitution or translation of the continuation component occurs.
8. No extra physical-equation, finite-energy, regularity, source-smallness, ball-fitting or final-map-continuity hypothesis enters the original target theorem.
9. The original three action prerequisites, selected witnesses and all peer blueprint records remain unchanged.
10. Fresh owned-root compilation, exhaustive originating-declaration and recursive-axiom checks, concrete upstream-adapter validation, and independent executable-evidence review remain distinct acceptance gates.

## Manuscript correspondence

The current manuscript's fixed-boundary Floer discussion uses ordinary continuation and finite one-dimensional boundary identities; its moving comparison argument concludes from compactness, breaking and gluing that the selected comparisons are chain equivalences. The target supplies a specific finite-neck continuity step underlying that gluing argument. No proposed mathematical change to the manuscript is required by the reviewed design. This is not a proof of compactification, injectivity, coverage, a collar, or the final conjecture.

No implementation source or live blueprint status was changed by this reviewer.
