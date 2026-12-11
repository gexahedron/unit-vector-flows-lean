# Independent FrozenLabels constructor-reduction repair review

Verdict: PASS as a bounded source repair. Hosted elaboration/runtime and fresh exhaustive acceptance remain pending.

Executed OriginalFrozenCoefficientLabels blob:
dc528f4c74a21d41a6dfc9df4ac973e133bcb681.

Proposed replacement:
7b5f474ae593177da8dc81b867f040f594eb62b5.

Complete diagnostic:
fa54be012eff6b114777c007a6279cf5a8b13dca, from source aa26f07f0d19d5f2ac0de7a98772a54b0e7180a1, run48699954065/job149696741863; full raw SHA256876d1e79368f2862bc3a7a5df4d934f5dff453cea1139b456a7b89caa3e13fc2.

Mechanical full-file/reverse comparison:
714290bd01d4a1d4fcf113ffc01f16bd81eb3e5f.

I fetched both complete source files and read the full owner diagnostic. The observed timeout occurs in the old disc-case change expression at line165 while synthesizing/unfolding the large relative-class goal; it precedes the existing composition/map_disc rewrite. The other timeout messages are at that same case and pending metavariable synthesis. The printed sorryAx dependencies are consequences of the failed proof, not accepted declarations.

The entire difference is exactly:
1. Replace the lower disc change expression by dsimp only on NativeFrozenBubblePayload.coefficientLabels and NativeFrozenBubblePayload.frozenLabelledClass.
2. Make the same replacement in the upper disc case.
3. Add the explicit existing ambient type (X := TopCat.of M) to the two congrArg PolygonClass.disc maps.

No imports, options, heartbeat limit, declaration statements, source/material definition bodies, sphere branch, subsequent map_disc rewrite or axiom-print command changed. Reverse substitution recovers the complete old source bytes.

I independently fetched the actual defining primaries at the executed source:
- ContinuationBubblePaperClassData.lean, blob470b5c5f1cf9d9d20485f7a59e3097f08ae13e39.
- PolygonMapDisc.lean, blob1d3d9b8a84ab9fd29fb6178e1c57fafb23ba9232.

The former exposes frozenLabelledClass as the constructor match; its disc branch is the same original PolygonClass.disc at the actual Boolean side, applied to d.val.relClass. The local coefficientLabels definition retains the same original disc and changes only its boundary-membership proof. After cases top, reducing these two definitions therefore gives the same lower/upper targets the old change expressions attempted to reconstruct.

The latter proves the exact naturality equality used by the unchanged map_disc rewrite. The final coefficientBoundary_relClass equality is still passed through the same disc inclusion. Explicit ambient typing selects the already declared TopCat.of M; it introduces no different class space or representative.

This repair avoids reconstructing the inferred large target before the rewrite, but source review cannot certify its running time or elaboration. No heartbeat increase, new hypothesis, manufactured class equality, material-body replacement or proof-control change is involved. No branch was changed during review.
