# Explicit derivative-conjugacy import

Status: **UNCOMPILED, source-only amendment** to f79f96f91a86ad989c3a7d679ef84f5c6de0024d. No compiler diagnostic is claimed, and the frozen original remains unchanged.

Independent source review by evidence_review identified that the caller invokes `continuationReadout_originalDerivative_surjective_iff` without directly importing its primary owner. The explicitly inspected StateCoefficient / GeometricJet / CompletedEquiv / RelativeStateDerivative and original Universal / ZeroCharts direct imports did not provide that named dependency.

The successor adds exactly:

    public import JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy

This accepted production owner is pinned at main916 to 7,495 bytes, SHA256 `33b53522b6740dcaa2a73e0f0f9fde13b7a0c5d69ec6d210e18a4b38965691f3`. Its public theorem is the precise same-C,x original derivative onto equivalence used by the caller.

Removing the one added import recovers every original f79 source byte (SHA8356217c38aa6bd69c01ffccb2d270f7db517ebe765e4f71a10d0e260efd9139). All theorem statements, proofs, instance commands, options, witnesses, radii, weights and raw symbol identifications are unchanged.

Revised source: 19021 bytes / 351 LF; SHA256 `0f86968a8ec811e2234b5c1935c43dbc6e48c586222ff63a546390daf26158cb`; Git blob `bcad289709b9220a968c3ea2cb293c764e01490a`.

The full mathematical scope and remaining initial-selection/named-brane qualifications remain the original f79 REVIEW.md. This amendment is a bounded source/API correction, not successful compiler acceptance. The entire action remains Open.
