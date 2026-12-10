# Independent handoff review: newly merged moving sections and chart cover

Date: 2026-12-10.
Repository: gexahedron/unit-vector-flows-lean.
Reviewer: independent_review_resume.
Main examined: 66fd24c6e772ed443a11acc99ccca074eee4425a.
Previous examined main: 57f24704ded209067fedc2274e8fd002353759b1.
Chart-cover source examined: 203ca2dd67cac4e8751d1c4220a35699099dd5a7.
This is source/contract review only; the new eleven-root fresh gate remains pending.

## Result

Merged PR173 constructs a genuine same-data moving relative section and reference readout. It does not discharge either complete remaining prerequisite of the chart-cover action. It assumes the selected comparison families and members, and its completed-zero conclusion is a weak equation, not the required local native zero homeomorphism.

No manuscript mismatch or reason to change the original chart-cover statement was found. Do not replace its complete local chart requirement by smooth-core zero recognition or by completed weak recognition.

## Exact sources read

- NativeRelativeContinuationSectionMovingSelectedAttachment.lean, blob8cd59791d9e0cbe9bf058570efe23cba828a235b: full source, including RetainedMovingNativeSectionAt and exists_retainedMovingRelative_nativeContinuationSection.
- NativeRelativeContinuationSectionMovingAttachment.lean, blobef80048bcd57012e9fc7eff55fb47b3eced98017: full construction and complete theorem contract.
- NativeRelativeContinuationSectionMovingZero.lean, blob17ddc86d73000ddbe44e4f802d6795f051fe50ce: full core-zero iff and completed-zero weak-equation proofs.
- NativeRelativeContinuationSectionMovingReferenceSelected.lean, blob6f31073c71154ae43548fc1d2131dcb71d443e7a: selected retained readout, exact tangent/brane fields, and reference construction.
- NativeRelativeContinuationSectionMovingReference.lean, blob7d0c34c4d37c88e4560ad8f96c42da9d87fead75: all MovingReferenceReadout fields and its construction inputs.
- Current chart-cover Native, Selected, AllProblems and Reassociate source, including every OriginalZeroChart field.
- Existing SpatialStripTube structure/region/center fields, SpatialStripRepresentationTopology, and the relativeMovingTube map-at-reference supplier.

## What PR173 actually supplies

For the same retained cylindrical datum, Kplus and Kminus, bplus and bminus, center p0=(tau0,(cplus,cminus)), native solution u and weight delta, its selected theorem constructs C, Psi, L and Bparam.

The state and target are exactly StripW1p delta C.planes4 and StripLp4 over the complete fibre ((complex times two real two-planes) times RemainingDart-indexed real two-planes). The parameter is the full real neck times the pair of Hilbert parameter spaces. The datum is literally translatedData Kplus.family Kminus.family bplus bminus. The lower track is the original neck-dependent one, the upper brane is unchanged, and both full chord endpoints are on the same starting-graph carrier.

The theorem proves joint smoothness on C.tube.region times the full parameter space, Psi(0,p0)=0, the state and full joint derivatives, and the original map/inverse-frame contribution to the parameter derivative. On C.tube.core it identifies zeros with the pointwise native equation. On the full completed C.tube.region it obtains only the coordinate weak equation.

Its inputs still include Kplus/Kminus and the two selected member parameters. The selected construction also requires nonnegative delta and the outgoing and incoming EdgeMemberSpectralRateWeight certificates at that same delta. These original-rate inputs may be supplied by their existing upstream work; they must not be erased or silently added as a new premise to the more general countability theorem.

## What the chart-cover input still requires

OriginalZeroChart is externally indexed by the fixed original section, readout and source domain. It requires:

1. An open original source domain.
2. An open native-domain subset in the original (tau,c,compactified-map) topology.
3. A homeomorphism from every completed zero in that source domain onto that native-domain subset.
4. Literal preservation of tau, c and physical map.

The complete MovingReferenceReadout fields contain pointwise tube injectivity and finite geometric readout data through SpatialStripTube, exact central map, endpoints, boundary support and tangent data, compact feature, original frame and raw tube identities. They contain no joint native zero-domain homeomorphism or inverse-continuity assertion.

Core zero equivalence does not cover arbitrary completed source zeros. The weak equation alone does not produce the complete ContinuationStrip certificate, local surjectivity onto an open native neighborhood, or the continuous inverse in the original native topology. The existing SpatialStripRepresentationTopology theorem supplies only forward continuous injective representation for fixed ordinary strips once a full representation is already supplied; it cannot be substituted for this joint homeomorphism.

Thus PR173 supplies real constituent data for parameter-sections, but not its full native-zero correspondence or relative-boundary contract. It also does not construct the selected relative family/face data required by parameter-data.

## A possible small adapter and its exact limit

A future moving-specific adapter can use each solution's supplied C and Psi to fix the literal original section and the readout

    (b,q) |-> (relativeMovingTube WB forward C.tube tau0 q.1).map b

on C.tube.region times movingNeckNeighborhood tau0. The source is open; its center belongs by zero_mem_region and movingNeckNeighborhood_mem_nhds. Psi(0,p0)=0 and relativeMovingTube_map_reference together with C.map_zero identify the center with the original native solution.

If a genuine OriginalZeroChart for these exact objects is supplied for every native center, its time/parameter/map readouts force the represented center to be the original nativePoint. Therefore a centered-index adapter can derive the separate LocalChartsAtPositiveSolutions coverage bookkeeping rather than asking for it again.

This is a useful future supplier/consumer interface, but it still quantifies over the complete per-center zero homeomorphisms. It does not prove that analytic premise, does not discharge either remaining action, and does not justify a stronger status. No such new adapter was written or claimed compiled here. Adding it now would expand the fresh source/audit scope while leaving the same analytic frontier; preserving the current exact eleven-root gate is appropriate.

## Latest-main and coordination preservation

The GitHub compare response was file-capped. I instead compared immutable nonrecursive Git trees recursively for JainFirst, tools, .github, ci and blueprint, skipping only byte-identical subtrees and genuinely new subtrees.

From57f24704 to66fd24c6, every pre-existing Lean source, toolchain/Lake configuration, common build controller and workflow, AGENTS and manuscript tree remains byte-identical. PR173 adds twelve moving-section files (eleven implementations and audit); the other Lean addition is the separate ContinuationPhysicalPhase subtree. New validator/helper workflows and contribution manifests are uniquely named. Existing chart-cover dependencies were not changed.

In both complete blueprint/milestones.json and blueprint/atomic/catalogue.json, the entire four action objects for parameter-chart-cover, parameter-data, parameter-sections and member-chords-finite are structurally identical before and after the new main commits. The chart-cover title, statement, assumptions and exact three needs remain unchanged. The first two prerequisite statuses are Open; finite chords remains proved.

Current primary totals at66fd24c6 are608 proved,169 Open and14 Conditional,791 total. The peer physical-phase promotion must be preserved by any later chart-cover metadata publication. Open-to-Conditional does not reduce the combined unfinished count.

The exact-action open issue search still returns our claim207 and neighboring universal-surjectivity claim209, which explicitly respects chart-cover. Remote cb1-to203ca2 comparison contains only the independently reviewed Carriers import/proof reduction, exact blob525d7ed8c296812f838e32bad6d2e8ae5f6b2dfe.

## Acceptance remains separate

This report does not approve current compiler receipts, artifacts, recursive axiom output, a blueprint status change, or a merge. Those require the actual new-source whole-contribution evidence and final diff review.
