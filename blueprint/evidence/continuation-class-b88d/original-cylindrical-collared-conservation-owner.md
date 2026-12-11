# Actual same-extraction collared conservation: owner checkpoint

Source: 540c7308410668280a6b7f9bc132902e021200e2.
Proposed implementation path: JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCollaredConservation.lean.
Status: complete source-only draft; independent review requested; compilation pending.
One public theorem, no new definitions or structures.

## Exact contract

The complete theorem input block is mechanically byte-identical to the corresponding block of OriginalCylindricalForestClassConservation 51c241eb79cf3938e570eb190689355200d625f1 (PASS). Thus its inputs are the original manuscript family, nonexcluded edge, original energy bound, same all-site level packet A, same chosen maximum packing P, and supplied same matched chain C with C.Matched. No coefficient identity, profile identity, endpoint-clock identity, nearest-row assumption or cut-state premise is added.

The output retains the coefficient producer's exact X, X.chosen=P, NativeForestNearestRows X.trees.forest, dependent HEq of the complete payload family to P.payload.terminal, and both strictness witnesses for the SAME selector. No selector is chosen in this specialization. Its class target is the literal outgoing graph of the actual buffered window WB.

The left side is actualCollaredClass of the actual original u along X.chosen.packing.subsequence composed with that selector. The level summands are actualCollaredClass of A.matchedLevelContinuationPiece C j with the exact continuous real profile clock A.matchedLevelProfileClock C j. The node summands are originalOutgoingGraphNodeClass of the same X.trees and same node indices, with:
- datum A.siteDatum r.1;
- physical frozen point r.2.val;
- literal movingProfile WB forward at cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign r.1 r.2.val;
- filled value A.filledLevel r.1 r.2.val.

Unfolding A.roots, A.siteLower, movingLowerTrack and movingProfile makes this root family definitionally identical to the family already stored by X.trees. There is no payload substitution or ambient deformation of the upper label.

## Proof composition

1. The coefficient identity is constructed by 51c241's selectedMoving_original_forest_coefficient_conservation.
2. All actual real clock continuity and adjacent/outer clock equalities come from OriginalMatchedLevelClocks 5d983f63cee95d0fa5e231d6f83f58399e64f695. These are movingBoundaryClock forward composed with the correct central/escaping compactified coordinate; backward orientation is retained.
3. The three complete path equalities come literally from C.Matched, with the exterior equalities reversed to match the actual collar transfer interface.
4. ActualCollaredForestClassTransfer 37325955c7c6b12248d62dc8d831564965c86adb cancels both signed endpoint corrections using those six full path/clock conditions and exact same-node coefficient readback.
5. The final coefficient-view normalization uses coefficientView_class_readback and matchedLevelContinuationPiece_map. The alternative lower-membership proofs are proofs of the same propositions, hence proof irrelevant. No scalar class invariant is used.

The real profile regularity is the existing contDiff_movingProfile_at_boundary theorem, directly imported from NativeSelectedContinuationSectionSelectedTangents. At executed source d8347a99b316ba28743dcffa0cdb74a1311b5b6e its defining blob is 5f7e82f709db1788158609d41e96d10b21655dcb. The literal movingProfile/movingLowerTrack definitions are in NativeCylindricalSelectedComparisonGeometry e1b3f82a3b3585f94ee2426461fcb57e0479ca19.

## Scope and next wrapper

This is the requested same-A/P/C consumer. The supplied C.Matched is not a newly assumed analytic bridge: the separate actual same-A producer c459ca2d566741323d0c97f65170dac035041f58 has already been independently reviewed at 417dbff2c199ff5c72d295de3c984e17a3ad0330. The parent agent is composing that existence producer and the actual maximum-packing producer in the family-level wrapper.

This source remains outside all previously executed batches. No public action is closed, and no compiler acceptance is claimed here.

UTF-8 bytes: 8710.
SHA256: 542c14d0315f02a635c805fd260a20efeb48548cbb3aaced2b1afc20c8159348.
