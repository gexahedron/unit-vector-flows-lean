# Independent continuous original-node excision review

Reviewed source: 158318fbaee9a6f9c658baa838eddedc5ebc22d6.
Proposed path: JainFirst/Unconditional/ContinuationLevelClass/NativeContinuousNodeExcision.lean.
Reviewer: claims_audit.
Status: source-level mathematical and original-contract review passes; no correction requested.

## Sources compared

I read the complete candidate and checked its exact calls and coordinate/class conversions against the previously accepted source710923956d1daf71755b34d132931872e7fbaf4d:
- NativeBoundaryGraphLeafExcision.lean e18379f63a861119900914107f76db1fb4031344.
- BoundaryDiscContinuousExcision.lean c2d4afec38870928706cfe49fb3a46e19f85661e.
- BoundaryDiscUpperExcision.lean 97ff81f54ee456d67cdbdf4ef37e9d7f3f587cc9.
- InteriorLeafActualSurgery.lean b50138467234c73af91b59a3e180e3a50f2a53a9.
- InteriorActualForestSphericalLeaf.lean cb7b4afbce378e61cb14a1db5972c1a231b830c3.
I also checked the accepted native disc adapter852a8999a67929d458d4749c597bbb7bb15b274d and the actual shape/forest definitions already used in the original graph-leaf review.

The candidate has three public theorem heads:
fixed_matched_forest_continuous_lower_node_excision,
fixed_matched_forest_continuous_upper_node_excision,
fixed_matched_forest_continuous_sphere_node_excision.
Each retains its own Std3 guard; no public definition is added.

## Original node and arbitrary continuous complement

The square sequence w is explicitly a sequence of continuous maps with both boundary labels. It need not solve a continuation equation. The actual original packing, forest, node, frozen payload and fixed integral node class remain unchanged. A supplied strict sigma only reindexes the original centers/scales.

The hRead hypothesis is whole native-domain locally uniform value convergence of this continuous sequence to the same P.map i. It is the exact restoration result that must be established before applying this adapter to an internal postorder node. It is not asserted here to follow automatically from continuity, and no empty attachment set, graph-leaf predicate, modified-map maximality, or modified-map PDE is introduced.

## Lower and upper discs

The original actual shape supplies literal edge membership, the correct eventual scale sign and scale convergence. The exact original forest payload supplies both P.domain i = boundaryHalfPlane and agreement of P.map i with the actual disc's Cayley readback.

For the lower case, the original scale is eventually positive. Literal center height zero identifies the same signed affine chart with lowerSeamSquareRead. The narrow import-all of the defining rectangular-seam module retains the known required readback visibility.

For the upper case, the original scale is eventually negative and the positive cut width is its negation. Literal center height one identifies the affine chart with the genuine upperSeamSquareRead. The call is to the existing upper continuous excision theorem, which already carries the positive complex orientation and the correct upper labelled class; no reflection sign is silently discarded.

Both conclusions preserve the exact full closed cut rectangle, constant cap at d.val 1, equality to the controlled intermediate square on the full exterior, the protected normalized core, both complete vertical end paths, and the unchanged opposite horizontal side. The exterior perturbation and global intermediate-square perturbation remain bounded by the requested tolerance. The algebraic rearrangement converts the existing class-difference identity into class(w) = class(k) + the literal original T.fixedPairNodeClass i.

## Sphere

The exact spherical payload gives the full-plane domain. The actual shape cannot be a half-plane branch, so its original two-sided plane clearance is available without an additional clearance hypothesis. Eventual nonzero signed scales are transported along the supplied strict clock.

The original whole-domain hRead is converted to the literal continuous map on the one-point compactification, then passed to the accepted continuous signed-square sphere excision theorem. Local compactness is derived from the finite-dimensional target manifold, as in the accepted noncompact sphere generalization; there is no compact-target assumption and no assumed compact confinement of a manufactured cap.

The conclusion preserves both complete end paths, exact equality with w on the full physical circular exterior, and uniform cap closeness to the actual sphere mark. The absolute integral class is converted through nativeFrozenSphereLabelledClass_eq_literal_absolute to the same original forest node operand. It is not replaced by area, Maslov index or a scalar invariant.

## Acceptance boundary

This is the needed topological adapter for applying the same original-node excision after descendants have already been cut. Its applicability still requires the preceding restoration theorem to furnish hRead for that particular continuous complement and the retained boundary labels. The finite cutting construction and final forest/level sum remain separate obligations; this source alone does not close class conservation.

No mathematical or interface mismatch was found. All three original-node class operands and signed coordinate choices are faithful to the accepted generic surgery theorems. Strict compilation, exact-origin declaration enumeration and recursive type/body/axiom verification remain pending for this follow-on source. No source or branch mutation was made during this review.
