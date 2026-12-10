# Same frozen payload, explicit outgoing graph class

Status: implemented source only; strict compilation and exhaustive declaration auditing remain pending.

## Exact new source and direct dependencies

- Proposed source: JainFirst/Unconditional/ContinuationLevelClass/FrozenGraphClassTransport.lean.
- Source Git blob: 54fed01b465a169acf3f42bd85df19e9dcc1c518.
- Actual coefficient node transport: OriginalFrozenCoefficientLabels.lean, blob24cd545910a56b6228ff47cd43a1a2e63e9101d9.
- Actual graph inclusion injectivity: MovingCoefficientClassInclusion.lean, blobb6b0344cefb875843724487d19e015d966cdff1f.
- NativeFrozenBubblePayload.lean: bb89ef1fc3329b5706a106cf8f4b340461d60140.
- ContinuationBubblePaperClassData.lean: 470b5c5f1cf9d9d20485f7a59e3097f08ae13e39.
- Existing exact ordinary-disc naturality: Floer/Cards/PolygonMapDisc.lean, blob1d3d9b8a84ab9fd29fb6178e1c57fafb23ba9232.
- Existing original sphere orientation/readback: InteriorNativeSpherePayloadClass.lean, blobc50d39cbc0b6dffb7fa24c6c051497a74c5565c1.
- Pinned TauCeti commit aa3cfad1274c06cff25f2b58848498b3c3f68d0f, Topology/Category/TopPair.lean blob13891a648f691c15a67c6375fc618c86b2046489 and AlgebraicTopology/Singular/Homotopy/Invariance.lean blob0c76b6a8cc284230194abc41df7a48ac7009191d.

## Concrete transport and exact identity

The explicit ambient continuous map changes only the planar imaginary coordinate by reference(real) minus original(real). It is applied as a map of the lower relative pair. The interpolation from the ambient identity to that map keeps every original lower-boundary point in the actual common lower coefficient support, because its real coordinate and all compact factors are fixed.

The induced relative-homology equation is

    inclusion(reference -> coefficient) o lowerPairShear
      = inclusion(original -> coefficient)

on the original relative class. This follows from the explicit homotopy of pairs and the pinned relative homology homotopy-invariance theorem.

A lower disc contributes the pushforward of its same original relative class to the reference graph. An upper disc contributes its unchanged original relative class. A sphere contributes its same original oriented absolute sphere class, using the already proved exact sphere insertion readback. No claim that the ambient shear preserves the upper brane is used.

The coefficient readback is the precise original payload's coefficientLabels.frozenLabelledClass. The forest adapter applies it to T.forest.bubble i and concludes equality to T.coefficientNodeClass for the same T and same i. No alternative frozen payload, map satisfying a replacement PDE, abstract free class, or replacement almost-complex structure is selected.

The reference-graph inclusion is injective on the complete PolygonClass, so the exact coefficient identity characterizes this same outgoing representative in both directions. No scalar area/Maslov identification and no zero-end-boundary restriction occurs.

## Actual all-site substitution

The existing CylindricalBubbleAllSiteLevels.lean blob8c1401d42603575d29767fb9e886c591de6cbfab defines A.siteLower j q literally as movingLowerTrack on the buffered window, at cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign j q. Thus the forest-level source is specialized without replacing its root datum by taking

    profiles r = movingProfile (bufferedWindow W) forward
      (cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign r.1 r.2.val)
    data r = A.siteDatum r.1
    point r = r.2.val
    filled r = A.filledLevel r.1 r.2.val
    reference = (bufferedWindow W).outgoingProfile.

The original root datum is definitionally the tuple already expected by the adapter. Continuity of each profile is supplied by contDiff_cylindricalTestProfiles_moving at that original clock, as in the already reviewed selected-track homotopy theorem. Reference continuity is the existing outgoing-profile smoothness proof. No new analytic premise is required for this actual substitution.

## Scope

The module supplies the missing explicit frozen-node-to-outgoing-graph integral representative and its exact coefficient readback. Actual whole-forest conservation and its strip/collar endpoint cancellation must still be composed with the corresponding actual proofs. The full level-class-conservation action remains Open.
