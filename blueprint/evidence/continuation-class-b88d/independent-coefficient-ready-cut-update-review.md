# Independent review: actual ready-node coefficient cut update

Reviewed source: OriginalCoefficientReadyCutUpdate.lean d780913068ac39d4685efb473facb55907217b34 (562 lines, three public theorem heads).
Supporting geometry: OriginalCoefficientCutStateGeometry.lean 6438421d7c30a04fc27c23ede896a7ab9f55c412, extending reviewed06976 with full-ball containment.
State: b90be5eec8878408a1147674c8a132bc7b6806da.
Status: full mathematical/source-contract review passes. Compilation and exhaustive actual-origin acceptance remain pending.

I read the complete private update and all three public sphere/lower-disc/upper-disc implementations, and compared them with the actual scheduled primitives c9317acffa1f5b30f488f4a95eb0bcac5c337dbb and growing-frontier geometry6ae5e426286349311c1a1d7d5201506ede8d6abc.

Each public theorem calls the actual scheduled primitive internally and chooses its continuous maps and radii. The conclusion is existence of a strict refinement and a concrete next construction state at insert node done. No caller-supplied cut, separation conclusion, next-state class identity or modified-map PDE is assumed.

The private bookkeeping helper is instantiated with those actual cuts. It derives direct-child absorption from original parent rows, old parent-relative widths and growth of the new radius. Full ball containment, including signed boundary rectangles, converts that statement to containment in the actual new cut. The additional geometry theorem uses the existing lower/upper ball-containment results, literal center identities and displayed width in [0,1]; it adds no new geometric premise to the state.

Every retained frontier cut is path-incomparable with the ready node by the original forest classification. Both old and new weighted widths tend to zero. The proved growing-frontier separation therefore makes the full new cut disjoint from every retained full cut. The factor-two support bounds are retained on both sides.

The new frontier is exactly the old frontier with direct children removed and the ready parent inserted. Radius growth and all three slow-width properties are propagated on this precise set. A retained cap is outside the new cut, so its new error is bounded by the old error plus the new exterior error. Outside the new frontier union, absorption implies avoidance of every removed child cut; the same triangle inequality gives the exterior bound. The new nonnegative error is S.error + kappa and tends to zero. The sphere case legitimately uses this common larger bound despite having exact exterior equality.

All full end paths are preserved pointwise. The exact original coefficient sum is updated by substitution of the actual node class equation and Finset.sum_insert; no scalar evaluation or positivity-to-class inference occurs. Upper and lower signs use the original chart's signed-edge data, and the sphere's plane shape is derived from its actual domain.

The remaining public hRead input is exactly whole-parent locally uniform convergence for the current modified continuous square. It is not established in this module; the actual common-clock consumer must supply it from OriginalReadyParentConvergence5e97 and the state geometry. Full finite induction must also retain factorization through that common clock. This review does not mark the overall level-class action complete.
