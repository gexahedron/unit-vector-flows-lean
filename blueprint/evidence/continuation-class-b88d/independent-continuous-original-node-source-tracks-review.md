# Independent continuous-node source-label generalization addendum

Final reviewed source: NativeContinuousNodeExcision.lean bb687a5d2b8e74a7da22b783e3033c5fb40a83f2.
Previous complete source review: 94938060548c95e1512b91684d04c19d8e9b433b, bound to158318fbaee9a6f9c658baa838eddedc5ebc22d6.

I fetched both complete sources and mechanically verified the exact two-line header replacement. The original source sequence u now has arbitrary original lower and upper tracks, instead of requiring those tracks to be constant lo and hi. All bytes after section Boundary, including the three theorem/proof blocks and guards, are unchanged.

This is a genuine generalization of the original-source label parameters, not a change to the topological pair used for the surgery. The frozen roots, payload packing Q, original trees T, arbitrary continuous square w and its boundary witnesses still use exactly lo and hi. The local hRead still concerns the same P.map and the same original centers/scales.

I reread ContinuationBubblePaperClassData.lean: OriginalRescaledMatchedBubbleTrees and fixedPairNodeClass are already declared with arbitrary original lower/upper tracks. Their fixed-pair conversion is controlled by the root-support equalities, which remain literal here. The proofs do not use the original u boundary labels or assert equality of w with a moving-boundary strip outside the separate restoration/excision contracts.

All conclusions from the complete review carry over. The strengthened three-head interface now admits an original moving source when its frozen coefficient pair is the supplied fixed pair. It still requires that fixed root-pair data and the restored whole-domain readback; it does not by itself supply the moving-label transport or final class conservation.

Independent approval passes; no further changes requested. Strict compilation and origin/type/body/axiom verification remain pending. No branch or inventory mutation by this reviewer.
