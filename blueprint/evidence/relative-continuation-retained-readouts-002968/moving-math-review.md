# Independent mathematical review: moving relative-continuation readout

## Identity and status

- Repository: `gexahedron/unit-vector-flows-lean`.
- Reviewed proof commit: `e32d736400572813916f868c33f96934c3c654a7`.
- Reviewed source: `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReadout.lean`.
- Reviewed source SHA-256: `2fc05c6fe3eab019a624eff94d7ce9c770a9ed345079196a06cfc459292c9fa0`.
- Review result: **PASS for the stated geometric supporting scope.**

This report was re-authored on 2026-12-07 from the same-session independent source review after the earlier executor files became unavailable. It is a new document; it does not claim byte identity with an earlier local report. It records a mathematical and source-level review only. Exact-source strict compilation, exhaustive axiom audit, and authenticated artifact acceptance are separate gates, and this document does not certify them.

The original review inspected the complete MovingReadout source and the definitions used from `NativeRelativeContinuationSectionMovingTube.lean`, `NativeRelativeContinuationSectionMovingClock.lean`, `NativeSelectedContinuationSectionReadout.lean`, and `NativeSelectedContinuationSectionCoefficients.lean`. The later revisions were inspected as exact diffs.

## Mathematical checks

1. **Actual ambient motion.** The motion is the original complex planar shear and leaves every sphere coordinate fixed. The opposite-time map is a smooth inverse. Its derivative is therefore injective for every real shear time; no small-time hypothesis is introduced.

2. **Vertical derivative.** The shear clock depends on the external parameter and the retained finite source feature, but not on the displaced state. The proved vertical chain rule consequently differentiates the reference readout in the state direction, followed by the derivative of the shear. There is no missing clock derivative in this particular direction. Joint smoothness retains the source and parameter dependencies needed for future horizontal and total derivatives; this module does not claim those full nonlinear coefficients.

3. **Whole coefficient domain.** `ambientSphereOpen` is the region in which all embedded sphere vectors are nonzero. The shear preserves this membership literally. The two-direction vertical-injectivity equivalence then proves equality of the complete coefficient domains, for every parameter and every displacement. This is stronger than an assertion restricted to the zero state. Domain transport does not require replacing the original background neighborhood or shrinking the original tube radius.

4. **Exact finite clock.** `relativeFiniteClock` uses the difference of the original `compactClock` values and the full transverse taper. On the common finite-neck neighborhood, truncation of the longitudinal source coordinate either fixes it or leaves it in the same exact tail, where both clocks agree. `sectionGaugeClock_at_boundedLength` is consequently an equality throughout the closed physical strip, including both time boundaries.

5. **Same-tube readback.** `relativePhysicalReadout_eq_tube` consumes the retained reference readout, source feature, tube and radius. It uses the ambient-inclusion intertwining identity and the literal definition of `relativeMovingTube`. `relativePhysicalReadout_reference` gives exact identity with the original readout at the reference parameter. No independently selected tube, altered weight or changed source feature is substituted.

6. **Physical source domain.** Every physical closed-strip occurrence in the module is explicitly `Floer.closedStrip`, avoiding accidental use of the distinct `Pairwise.closedStrip`.

## Compiler-driven revisions reviewed

The first repair, published at `c9b8fdb0a48e5c48e7501fd3ae01e8916fbed664`, made the inclusion-membership proof simplify the public inclusion and coercion formulas explicitly. Three `omit` blocks removed section typeclasses genuinely unused in the pointwise membership, reference-parameter identity and literal tube-readback theorems. The sphere coordinates, domain, clocks, theorem conclusions and physical data were unchanged; no linter or proof option was weakened.

The subsequent MovingReadout diff at the current proof commit consists of exactly two lines:

- The proof uses `Set.mem_ofPred_eq` instead of the deprecated name `Set.mem_setOf_eq`.
- It adds `import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm` to make the existing body of `sphereProductInclusion` available to the same simplification proof.

Direct inspection of the defining source showed that body to be the original coordinatewise inclusion `fun p i ↦ p i`. The second repair is a lemma-name update and an import-visibility repair. It changes no definition, theorem statement, clock, domain, parameter dependency or mathematical proof strategy. The current source SHA-256 above was independently checked after this repair.

The concurrently reviewed CompactAttachment diff at the same proof commit consists only of two qualifications of the existing `SpatialStripTube.coordinateWeakDerivative`. Its checked source SHA-256 is `22a71ce267e226263a57b8c8a189929e29bdd049e2694add7d60da284f37080b`. These qualifications do not change the mathematical contract.

## Scope and manuscript correspondence

The module proves smooth geometric transport, the vertical chain rule, exact preservation of the original coefficient domain, the reference identity, and exact native readback for a **supplied actual reference readout**. It does not construct that reference readout for cylindrical families, construct the complete moving `G/F` coefficients or completed section, prove Fredholmness, determine the index, select regular members, or establish a Floer count identity. The broad `continuation-analysis--parameter-sections` action remains Open.

The source motion corresponds to the relative lower-boundary Hamiltonian shear in the manuscript's proof of Proposition `prop:cone`, subsection `subsec:cobordism`, following equation `eq:planar-collar-area`. The transverse taper fixes the upper boundary; sphere coordinates are unchanged; and the relative clock compares the retained member to the reference neck. The formal construction is a relative reconstruction from the reference, so no claim is made that its direction literally equals the manuscript's displayed straightening map. No manuscript correction was indicated by this scoped review.

**Conclusion:** the reviewed repair preserves the previous six mathematical checks and the explicitly limited supporting scope. Compilation and artifact acceptance must be established independently for the exact proof commit.
