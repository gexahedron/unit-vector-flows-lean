# Independent source review: continuation physical-density attachment

Status: **source-level GO for validation; UNCOMPILED**.

Reviewer: `paper_gap_review`. This review is pinned by `density-review-inventory.json` and covers only `Density.lean` at that hash.

The module discharges the physical `DensityReading` interface used by the end-accounting argument. It retains the actual original continuation datum, density, literal maps, source centres and endpoint data. The central result applies the existing original first-jet density theorem with centre zero and reads the limit density as the original central continuation density.

For escaping ends, the private intrinsic-density lemma applies to arbitrary differentiable maps using canonical chart values and first jets. It has no equation, native autonomous-strip membership, finite-energy or compactness premise. Thus the literal translated continuation maps are used correctly without declaring them global solutions of the autonomous endpoint equation.

The proof combines the retained first jets with continuity of the original chart density, then applies `ContinuationStrip.compactStripShift_density_onEnd` on each eventual exact endpoint evaluation. The endpoint density is exactly `stripDensity` of the supplied original autonomous strip. The signed wrappers obtain eventual membership in the original negative or positive half-line directly from signed escape; they do not choose a new endpoint, centre sequence or continuation datum.

During review the initial chart-target openness argument was identified as potentially requiring an unstated boundaryless-model assumption. The author replaced it by convergence within the actual chart target, using eventual chart membership. The reviewed final source therefore adds no boundaryless assumption and remains valid for the displayed finite-dimensional manifold model. This was an implementation correction before compilation, not a change to the original action or its prerequisites.

No mathematical blocker was found. The four public theorem types and three source-written private helper declarations are listed in the adjacent inventory. All private/generated declarations must still be included by actual module ownership in the exhaustive recursive-axiom audit. Fresh compilation, complete elaborated-type review and original-artifact validation remain outstanding.
