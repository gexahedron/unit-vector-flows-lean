# Read-only audit: filling an unrepresented attachment of the original packing

This is a source-interface audit and a proposed bounded proof route, not a compilation receipt or a claim that full class conservation has been proved. It follows the new geometric bridge in OriginalMaximalAttachmentCoverage.lean, source blob 04a5a3cdf9964a8f562900c36a693bd55be6528c. That bridge has an independent source review (eeecb1de0ac54aa558bb6fd467aa852f16d7000c); its executable acceptance remains pending.

## What must be proved on the original clock

Fix an actual parent chart of P, a point z in its closed native domain, and its finite exceptional set Z. The useful native no-atom conclusion is:

For every theta > 0, there is r > 0 such that, eventually on the original P clock, the integral of the original continuation density on the full physical image of the relative closed ball (or closed half-ball) centered at z with radius r is less than theta.

The ball includes z. Off-Z compact-test convergence does not establish this conclusion, since such a ball is not an allowed off-Z test. Nor does a claim concerning each fixed test in a complement automatically control all shrinking neighborhoods of z.

The original-clock quantifier matters. The new geometric bridge applies to a genuine terminal chart extracted on any strict original refinement and returns an old descendant at the exact same point on the unrefined P clock. Thus a no-old-descendant hypothesis at z rules out the corresponding persistent positive atom on every strict refinement, once the original charge-to-terminal producer is connected.

To get the displayed no-atom conclusion from that exclusion, argue by contradiction. If some fixed theta remains frequently present in every sufficiently small relative ball, choose a strict subsequence with charged radii tending to zero. Monotonicity of the integral of the nonnegative original density then gives eventual charge of every fixed larger radius on that one strict subsequence. This supplies the persistent-atom premise of the existing normalization/extraction chain. Monotonicity is required here; merely changing the quantifier order would not be valid.

## The boundary fill uses an existing original-map estimate

The theorem exists_original_native_signed_half_disc_whole_mark_control, in OriginalNativeSignedHalfDiscWholeMark.lean, already has the needed complete relative half-disc conclusion. It accepts actual local continuation maps, their original local equation, confinement, the exact gauged Lagrangian trace, one image sample close to the desired marked value, and small native density plus literal source area. Its conclusion controls the entire smaller relative half-disc, including the real boundary. It does not require the rescaled map to be homogeneous or a post-surgery map to solve a PDE.

For an old boundary parent, let its limit be f = P.map parent and choose the desired mark f z. Given a target neighborhood of f z, the existing estimate supplies a positive sample tolerance and an energy threshold. Choose the relative radius small enough for the native no-atom bound and the continuity of the completed limit. Then choose one fixed good point y in the smaller relative half-ball outside the finite set Z. Such points exist arbitrarily close to any point of the closed half-plane, including its boundary.

The original readback at y tends to f y. By choosing y sufficiently close to z, continuity of the completed terminal map makes f y close to f z in the actual graph embedding. The shifted source point tends to the retained original root by the genuine root anchor. These facts give the required marked sample for the original graph map. This argument needs only one fixed good point for each chosen neighborhood, not an assumed uniform limit through the bad point.

The physical source area tends to zero because the parent scale tends to zero and the fixed relative compact half-ball has finite volume. Therefore native no-atom smallness, with a threshold split between the two summands, gives the original estimate's source-area-plus-density premise. Integrability and nonnegativity are those of the original continuation density, restricted to the same actual physical test.

The resulting whole-neighborhood assertion has exactly the hWhole form required by original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform. That existing topological theorem combines it with the original locally uniform readback off the closed finite exceptional set and continuity of f, yielding locally uniform convergence through the filled points. Neither its hypothesis nor the desired final regularity should be inserted as a new independent analytic assumption.

## Producer mapping and signed charts

The actual scale limit is not a field of PhysicalAffinePacking. MaximalPhysicalPacking.lean gives eventual nonzero scales, pair alternatives and native tests, but no scale-zero field. The relevant limit is (oldActual.shapes.anchors.anchor parent).2. Its first component is the center-minus-retained-level-shift limit to the exact original root. Both components refine by composition with the same strict selector.

NativePhysicalChartShape.signedEdge gives eventual positivity at the lower edge and eventual negativity at the upper edge. Its plane branch gives clearance using absolute scales and no sign restriction. A literal seed constructor has a chosen sign at every index, but that stronger fact must not be assigned to an arbitrary accepted maximal plane chart.

For a boundary parent, use the actual boundarySourceAffine for its stored edge. The normalized translating center is real eventually by literalEdge. After this signed boundary change of coordinates, the dilation is |P.scale parent| and is positive eventually. The positive affine half-ball identity can therefore be used on the eventual good indices, while the actual original physical chart itself remains unchanged. One does not replace the packed signed scale or silently reflect the limiting map.

The existing positive_signed_affine_relative_half_balls theorem identifies both the full closed relative test and its smaller open relative neighborhood exactly. The source-area formula is quadratic in the scale, so absolute value introduces no new area hypothesis. OriginalMovingOccupiedUniform.lean already demonstrates the analogous exact density transport, original-gauge source control and marked-sample mechanism on clean occupied lenses. Filling z differs because the marked limit may be nonconstant and the mass bound must include z.

## Terminal continuity and confinement are whole-domain facts

FrozenPayloadOnChart in FrozenPayloadGapRebase.lean stores the actual terminal sphere or disc, whole-payload confinement, equality of native domains, and EqOn of its literal affine map with P.map on that entire domain. The readback equality is not restricted away from Z. Consequently the completed terminal map supplies continuity at z and its value in the compact target carrier.

The public theorem FrozenPayloadOnChart.continuousOn_affine in BoundaryNeckBypassPackedRays.lean already derives the required whole-domain continuity. Its sphere case uses the continuous compactified sphere map composed with the finite complex inclusion. Its disc case composes the smooth closed-disc map with the Cayley map on the closed half-plane, where the denominator has no zero. These are consequences of the recorded terminal object, not of convergence off Z. An implementation can call (Q.terminal parent).continuousOn_affine directly, rather than treating oldActual.maps.smooth (which only covers the good domain) as sufficient at z.

The current actual original readback is NativePhysicalAffineMapReadback.values. It concerns nativeOriginalPhysicalAffineMap of the original strip sequence at the literal stored signed affine chart. Its refinement operation composes exactly that sequence and both affine parameters; it does not select a different limit curve or change the exceptional labels.

## Interior plane branch

The boundary whole-half-disc theorem requires a genuine boundary root and its actual Lagrangian trace. It cannot be applied to an interior-root plane chart by inventing a boundary condition.

The existing theorem exists_interior_small_scaled_gradient in InteriorNeckAttachmentSmallGradient.lean already supplies the necessary interior estimate: for a compactly confined genuine pseudoholomorphic map on an open set, sufficiently small actual symplectic area on a ball makes the radius-scaled derivative arbitrarily small. Convex-ball integration and one marked sample yield a corresponding whole smaller disc image bound, as in the already implemented boundary proof.

For original continuation maps, InteriorNeckAttachmentContinuation.lean supplies the precise existing graph preparation: the actual continuation graph, its tame open neighborhood and compact lifted carrier, the original equation after the open graph lift, and graph area bounded by original native density plus literal source area. NativePlaneClearance supplies eventual inclusion of any fixed relative parent ball in the original open strip. This gives a bounded interior whole-disc adapter route with no new analytic premise, but the inspected sources do not yet package that exact whole-disc marked-image theorem. It should remain an explicit implementation task rather than being reported as already discharged.

If a plane lies over a boundary root, one can also investigate using the genuine boundary data on that root; this still requires exact source-domain and sign bookkeeping. It is not necessary to force that route when the interior gradient estimate already applies to the actual ball.

## Scope of the conclusion

The proposed route establishes regularity at an extra attachment that has no represented smaller descendant there. It does not prove that every declared attachment is a child: harmless extra exceptional points are permitted by the current producer structures and are filled by this regularity argument.

At a point supporting a represented descendant, this argument does not remove its bubble class. Finite cutting, node/cap comparison, class accounting, and recursion still require the appropriate actual branch/attachment and neck data. No scalar area or Maslov invariant is asserted to determine the relative homology class. The full continuation level-class-conservation action remains open.

## Source bindings inspected

All paths below are under JainFirst/Unconditional, except where explicitly stated.

| Source | Blob | Relevant interface |
| --- | --- | --- |
| ContinuationLevelClass/OriginalMaximalAttachmentCoverage.lean (draft) | 04a5a3cdf9964a8f562900c36a693bd55be6528c | Genuine smaller original chart forces an old exact-point descendant |
| ContinuationBubbles/MaximalPhysicalPacking.lean | f786122df317a8ca136240d0016b4fe7271f362f | Actual packing fields, including only eventual scale nonzero |
| ContinuationBubbles/FrozenPayloadAnchoredMaximalGeometry.lean | 49cbb287acf959d7723d7c7dce930cd62330900e | Exact root anchor and scale-zero limit |
| ContinuationBubbles/FrozenPayloadChartShapes.lean | 0ff7aa0f5b92e4f0b31611eaa0a4ed4b25815993 | Eventual boundary sign, literal edge and plane clearance |
| ContinuationBubbles/FrozenPayloadGapRebase.lean | b2f22258c72bdc6fc4568ff683efb997a4f196a3 | Whole terminal affine map/domain equality and confinement |
| ContinuationBubbles/BoundaryNeckBypassPackedRays.lean | 1b7fa2c8212272f0d9d9e3088506650af1297f4e | Public completed-terminal continuousOn_affine theorem |
| ContinuationBubbles/FrozenPayloadActualMapMaximalReadback.lean | c6b3515027abf9e3ee7d6961810a8a539fbba229 | Literal original signed chart values and good-domain convergence |
| ContinuationLevelClass/OriginalNativeSignedHalfDiscWholeMark.lean | 29934a1befb3649716806f1001ccc015fc5ccfc7 | Original native mass plus source area gives whole relative half-disc image control |
| ContinuationLevelClass/OriginalSmallAreaBoundaryHalfDiscWholeMark.lean | 495bcb0ce805af7fe684d1f1f07198b2293d94fc | Existing compact confined gradient-to-whole-image proof |
| ContinuationLevelClass/OriginalRelativeHalfBallsAffine.lean | 40db8f26d4b474c4d2ac2cc730117103c1dc1327 | Exact closed and open relative half-ball images |
| ContinuationLevelClass/OriginalWholeMarkConvergence.lean | f13454b619414efa254301de70dd3a593c0a773c | Whole-neighborhood plus good-domain convergence restores locally uniform convergence |
| ContinuationLevelClass/OriginalMovingOccupiedUniform.lean (current contribution) | 14f53eb0878662667ed9d62cd36023be36fd5f69 | Original moving clean-lens density transport and marked-sample consumer |
| ContinuationBubbles/InteriorNeckAttachmentSmallGradient.lean | a1a96dabd9d8ac9613e1090a2c48f5554da443af | Existing interior small-area scaled-gradient estimate |
| ContinuationBubbles/InteriorNeckAttachmentContinuation.lean | 4c1f612f3c405bff5ac2aae7b5e8dda903601368 | Actual original continuation graph, confinement and density preparation |

No repository branch, implementation file, or workflow was changed by this read-only audit. The proposed analytic adapters still require implementation, independent review, compilation and exhaustive origin/axiom acceptance before being counted as proved.
