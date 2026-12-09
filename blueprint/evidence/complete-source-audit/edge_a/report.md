# Edge A complete source audit

Audited all 81 assigned nodes against the snapshot and current source. The ledger contains 46 pass, 34 fix and 1 prune verdicts; “pass” for an open action means its open status and scope are honest, not that the construction exists. All incoming arrows and direct consumers are enumerated and reviewed. No canonical files, Lean files, archive records or generated blueprint files were changed.

## Confirmed repairs

- **Composition order:** `sphere-isotopy` must state shear(−1) ∘ rotation(1), with 0 < R and 4R < 1/2. The exact theorem is `SphereEndHamiltonianIdentification.lean:321–325`.
- **Coordinate in confinement:** `horizontal-end-barrier` bounds **Re(u) ≤ R**, not projection height. The finite imaginary boundary-height set is an input (`NativeHorizontalConfinement.lean:163–171`). The exterior-fibre lemma also needs an unequal asymptotic value at an interior chord parameter (`NativePlanarBarrier.lean:173–179`).
- **Actual flow domain:** `zero-h-final-frame` requires a finite-dimensional compact boundaryless smooth symplectic ambient (`HamiltonianImageStripData.lean:33–37,184–216`). The generic simultaneous height selector requires a finite sphere-product target, compact boundaryless smooth sources, countability and complementary dimensions (`SimultaneousHamiltonianImage.lean:30–54`). These restrictions do not assert that a full noncompact cylindrical frame change has been built.
- **Controlled shear:** the moving trajectory identity is on (−1,2), its quantitative confinement is on [−1,2], and both retain the same small controlled shear scale and exclude the two stationary longitudes. Stationary cases are proved separately. The actual flow fixed-point source needs to be added to the stationary node (`SphereEndHamiltonianTrajectories.lean:126–150`; `SphereEndShearConfinement.lean:80–104`; `SphereEndHamiltonianFlows.lean:98–108`).
- **Complete trace and collar domains:** positive small R is needed for the global planeHandle atlas and overlap (`PlaneHandle.lean:189,360`). The round embedding needs R > 0 and a unit rotation (`NativeRoundedSurgeryHandle.lean:236`). The generating-function and isotropy identities need σ²=1 and |q|<R/4; unchanged cutoff needs 0<δ<|q|<R/4, and switching agreement needs R/8<|q|<R/4 (`ConcreteGraphTrace.lean:43–65`; `ConcreteFlattenedGraph.lean:156–159`; `NativeCollarOverlap.lean:64–68`). The collar formula must define its signed circle coordinate, rather than leave s undeclared.
- **Character normalization:** the incoming full-group formula uses one common λ for all four hemispheres, at q>5R with 0<R<1/8; it is not a theorem about four unrelated weights (`NativeCylindricalTraceCharacters.lean:87–123`).

## Dependencies and chosen witnesses

Prune only `lifted-collar-family` from the active graph, preserving its original record and all code/history. The full trace proof uses the global planeHandle surface lift plus polar products (`NativeCylindricalTraceAtlas.lean:31–57`), not this local circle collar. Keep `embedded-trace-lift`: `PlaneHandleIncomingLiftHomology.lean:99,103` explicitly uses it. The cross-shard `actual-incoming-nonpolar-homology` edge should be changed from `surface-circle-lift` to `embedded-trace-lift`; this was sent to the edge_b owner and root.

The form-pullback node uses pointwise antidiagonal isotropy, not `antidiagonal-area`’s relative homology area character. Remove that incidental dependency. Similarly, `pair-supports` now says only that the empty stage is the Clifford torus; it does not supply full compact-end geometry or countable transversality. Coefficient transport is not an input of the Cayley reference construction or final-frame construction. Proposals remove those incidental arrows and spell out their actual theorem hypotheses. The actual common-height application receives the genuine lower/upper branes.

Compact-end nondegeneracy and finiteness must consume the already selected `common-height-family`, with the complete original Finset E × Bool chord carriers. The aligned-reference theorem supplies hEnd and hFinite at its one a (`NativeCylindricalEndsAlignedReferences.lean:50–82`). Do not invoke the generic selector a second time. Full noncompact-cylinder chord finiteness remains open and should use those same compact-end carriers.

The spectral-weight node needs special care in source attribution. `exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences` selects a again at `NativeCylindricalEndsSpectral.lean:155–156`. Its inspected finite-realization/minimum argument at168–194 works from already-selected hEnd/hFinite without altering P_i, so the mathematical same-family consequence is supported. For a strict exported Lean certificate, expose that argument for arbitrary retained P_i,hEnd,hFinite, or expose one combined selector. No new compiled wrapper is claimed by this audit.

## Scope findings without status promotion

The accepted zero-H construction is on the literal ℂ × M only. Actual ambient extension, analytic-brane attachment, the permitted perturbation family, preservation under perturbation, full cylindrical Fredholmness/regularity and full noncompact chord finiteness remain open. The compact-end spectral gap supplies no nonlinear all-strip Fredholm or surjectivity conclusion.

`strip-fredholm` is an ordinary same-height locally-round theorem; `mixed-regularity` is for the single ordinary-stage P; `strip-compactness` is ordinary-stage isolated-fibre finiteness. They must not be used as completed proofs for arbitrary cylindrical or independently selected continuation data. In this partition the consuming actions are already open; the ledger explicitly records the missing actual operator/family/endpoint attachments. Likewise interpolation and sewing weights do not construct a counted chain map, and `ChainRetract`/`EdgeComparison` define algebraic targets, not the actual geometric maps.

## Targeted regression checks

Use checks tied to these concrete applications rather than treating every hypothesis of every generic theorem as an unmet task:

1. Require the actual noncompact cylindrical extension/brane/admissibility/readback actions before any application node can claim that the literal split datum is the selected actual geometric datum.
2. Require the compact-end/spectral/gauge/split chain to name the same reference-family selector; reject a fresh selector when an existing chosen a is required. Check exact original chord carriers, not finite surrogate intersections.
3. Keep source-scope tags for ordinary same-height, compact-end, literal product and actual cylindrical/independent-continuation applications, with an explicit open attachment when crossing those scopes.
4. Check only the known finite-count and ChainRetract application contracts for complete carriers and same coefficient/label witnesses; generic proved implications should remain proved with their hypotheses visible.
5. Enforce the pruned-collar/source-preservation rule and ensure no consumer loses its actual `embedded-trace-lift` prerequisite.

## Deliverables and validation limits

`ledger.json` has one row per assigned ID, concrete source bases, material hypotheses, every incoming edge and every direct consumer. `proposals.json` contains exact record updates, dependency rewrites, one removal, preservation instructions, and the spectral evidence-handle action. No new nodes are proposed.

This was a static source/signature/proof-body audit. No Lean compilation, build, heavy job, network access, new kernel verification, commit or canonical edit was performed. Existing verification evidence is preserved; no status is promoted. Open actions were audited as contracts with limited precursor sources, not certified as proved. The coordinator must independently check and integrate proposals, including cross-shard interactions.
