# Independent review of the geometric support modules

Reviewer: root integrator, independent of the author of the support modules below.
Date: 2026-12-10.
Source checkpoint: PR #245, `1e547293846edf7aecce2a67cecc0bdcbbaf6048`.

This records a mathematical source review. It does not certify fresh compilation or the exhaustive declaration audit; those results require separate, exact-source build evidence.

## Compact reference comparison

Reviewed `CompactReferenceSquareHomotopy.lean`, blob `4a8eb620dd1c7252ff785d420f6aeb5744568fe6`.

For a compact reference image K, local compactness produces a compact K' containing K in its interior. Compactness of K then supplies a positive thickening radius contained in that interior. Taking the minimum of this radius and the existing uniform comparison tolerance forces the nearby map into K'. The old compact-carrier homotopy theorem applies to these derived image containments.

The square theorem preserves the actual two closed labels and every full column where the two maps agree. The reference square is its first argument. The ambient theorem uses the reference as its second argument and retains each exactly shared point. Both distance orientations were checked against the thickening witnesses. Neither theorem assumes confinement of the surgically modified map.

The ambient helper changes the requirements of the previous standalone cap comparison: it uses local compactness while eliminating the cap-image hypothesis. The downstream three spherical excision statements have the genuinely weaker ambient assumption of local compactness instead of compactness.

## Contraction preserving the actual embedded boundary

Reviewed `EmbeddedBoundaryNodeContraction.lean`, blob `2742f31c6a308012f27b8936f7d3cff7047195c0`.

The proof uses the local flat chart of the supplied smooth embedding at the actual node. The chart image of that node and every point of the embedded support have zero transverse coordinate. The affine contraction about this chart image therefore preserves the same support. The norm bound keeps the entire segment inside the chart target, and continuity of the inverse chart gives the requested target-neighborhood bound. The chosen ambient source radius is positive and at most the requested tolerance. Both endpoints are literal equalities.

This is the needed topological pair contraction. It requires no symplectic, tameness, holomorphicity, or class-conservation premise. Its applicability to the wider moving coefficient lower support does not assert that this support is Lagrangian.

## Actual moving coefficient retractions

Reviewed `MovingCoefficientRetracts.lean`, blob `654c92e53da01b741958b04a8f5957678007f44d`, together with the existing ambient-embedding retraction construction.

The new lower embedding is the full complex plane times the original moved vertex embedding, followed only by the explicit reassociation of the ambient product. Its range proof establishes equality with the installed coefficient lower label, including the original Hamiltonian time-one image. The upper embedding remains the original full trace times the remaining stage. The tubular construction uses the original full ambient inclusion; its equality is part of the output.

Nonemptiness is an explicit geometric requirement of this standalone constructor and is supplied from actual chord endpoints by the moving consumer. Neither compactness of the target nor a compactness or Lagrangian assertion about the enlarged lower label is introduced.

## Minimal changes to the spherical consumers

Reviewed the exact diffs of `InteriorLeafHomotopy.lean` (`11de49c1d4047469a1731484024d384ed7fda7e5`), `InteriorLeafActualSurgery.lean` (`b50138467234c73af91b59a3e180e3a50f2a53a9`), `InteriorFixedSphericalLeaf.lean` (`4828c0682e741dd59a223a185197656f4e285439`), and `InteriorActualForestSphericalLeaf.lean` (`cb7b4afbce378e61cb14a1db5972c1a231b830c3`).

The local surgery selects K as the range of the original continuous sphere. This set is compact without any compactness hypothesis on the ambient target. The actual signed normalization, marked infinity, complete end paths, exterior equality, cap class, and stored original forest class are unchanged. Only the unnecessary cap-confinement input is removed at the homotopy call; the two payload consumers replace compactness by local compactness.

No mathematical mismatch was found in these source changes. The full continuation class-conservation action remains Open: these results do not construct the uniform attachment-neighborhood cover, the complete bottom-up excision, or the final moving collar and endpoint-cap transport.
