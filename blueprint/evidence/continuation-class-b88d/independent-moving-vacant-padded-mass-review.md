# Independent review: original moving vacant padded native mass

Reviewer: claims_audit, independently of implementation author paper_audit.
Review date: 2026-12-10.
Review mode: read-only source and contract review. This document does not assert successful elaboration, a fresh build, or executable audit acceptance.

## Exact source and scope

Reviewed implementation:

- Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingVacantPaddedMass.lean`.
- Final reviewed blob: `2d79cdadd9fefda8b777d82400d7baf62a1fd8ad`.
- Earlier fully read draft: `d16e037926bceb46d01516f95f35f5e6e5c45e4d`.
- Exact whole-string comparison verifies that the final source differs only by replacing the adjacent Fin inequality proof `(Fin.castSucc_lt_succ)` with `(by change k.val < k.val+1; omega)`. No statement or substantive argument changed.
- Two public theorems and two private producer steps occur in this source. The declarations live in namespace `JainFirst.Unconditional.ContinuationBubbles`, although their actual module owner is the ContinuationLevelClass path above.

Public heads:

1. `cylindrical_selected_vacant_padded_half_annuli_small_mass`.
2. `cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass`.

Source-contract verdict: approved. This is a genuine whole padded native-mass consequence of the existing arbitrary strict-intermediate zero-ring tests. It does not merely repackage a premise already asserting the conclusion. It remains a local vacant-band contribution to the open action `continuation-maps--level-class-conservation`.

## What the public statements retain

Both statements keep the literal original continuation sequence `u`, its selected original clock, the physical horizontal shifts, the same local datum `D'`, the actual graph gauge `g`, and the selected original native continuation density. Their conclusion integrates `continuationDensity D (u (σ n)).map` over the exact `originalNeckProbeFootprint`. No replacement solution, gauge-area surrogate, arbitrary polygon class, or invented common boundary label occurs.

The first theorem assumes:

- the existing selected graph equation and native density identity through `SelectedBubbleGraphInput`;
- the original compact confinement set `K`, which is not global compactness of the cylindrical target;
- the actual smooth Lagrangian frozen boundary embedding `j`, its closed range, the eventual gauge trace, and an outer anchor in that same trace;
- a real centered boundary chart with positive inner and outer widths, outer width tending to zero, and inner/outer ratio tending to zero;
- actual pointwise outer-ray convergence to a parent trace whose limit is the anchor;
- the already established zero-ring test for every strict selected clock and every positive strict-intermediate width, with a further strict refinement permitted.

These are explicit hypotheses. In particular, the theorem does not prove that every arbitrary collection of widths satisfies the actual maximality certificate. The later application must supply the existing producer hypotheses. The original source's stronger analytic hypotheses, including any branch-specific actual map maximality or bubble-closure input required by the chosen zero-ring producer, are not silently discharged here.

The Lagrangian label here is the actual frozen analytic label of the selected graph. This proof does not assert that the enlarged moving coefficient lower support is Lagrangian. That enlarged support belongs to the separate homotopy/retraction and class-sewing construction.

## Analytic and geometric producer check

The first private step specializes `exists_native_boundary_neck_small_area_or_charged_ball` to the actual cylindrical graph. Its graph tameness comes directly from `hData.tame_neighborhood`. This is also the route already used by `cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass`; omitting additional horizontal/vertical tame-structure hypotheses does not create an unproved premise.

The product graph boundary label is constructed from the same `j` and the real source boundary line. The proof uses the first-coordinate identity of `g` to identify its gauge trace. The compact set passed to the generic graph estimate is the actual gauge image of the compact source window times `K`. The finite Euclidean embedding is the existing cylindrical graph readback.

For any fixed positive cuts, eventual wide-annulus containment is proved from center convergence and shrinking outer width. It is not assumed as an all-scales certificate. On the resulting fixed local window, the proof obtains:

- smoothness from the actual original strip's shifted smooth map;
- confinement from the literal selected map's confinement;
- the local continuation equation and native density identity from `hData.native`;
- boundary membership from the actual eventual trace;
- integrability from the existing selected original density control and the measure-preserving signed coordinate change.

The density identity is used almost everywhere off the real axis. The source invokes the already established zero area of the real axis, so boundary values do not require an unjustified PDE extension across the signed boundary.

The upper and lower boundaries both use the same signed source affine map. The original physical footprint incorporates that map and the original horizontal shift. The measure-preserving conversion returns equality with original native mass; graph area is used internally in the estimate, not substituted for the final native integral.

## Uniform constants, geometric area, and the diagonal

The generic boundary alternative chooses an anchor tolerance and a positive charge before the cuts and individual maps are chosen. For each fixed prescribed mass tolerance, those constants remain available when progressively deeper cuts are negated and diagonalized.

The generic alternative initially gives a lower bound for geometric source area plus native probe mass. The proof explicitly calls `exists_native_boundary_neck_charge_subsequence`, using the fact that the outer probe radius tends to zero. That helper bounds every possible probe's source area by the enclosing Euclidean ball area and obtains a fixed positive native mass of at least half the charge on a strict subsequence. Thus the later contradiction is not incorrectly treating geometric area as original continuation energy.

The second private step uses the continuous map

`y ↦ cylindricalNeckEuclideanReadback (g.symm y)`

for the anchor. It does not apply the Euclidean embedding to an ungauged point. Parent convergence near zero first provides a fixed small ray interval; convergence on each chosen ray then yields the necessary eventual anchor. No uniform convergence over a continuum of ray parameters is asserted or used.

If the desired fixed-cut conclusion fails, for each integer accuracy index the proof chooses a fixed pair of bad cuts. The resulting charged probes lie between a lower radius growing relative to the inner width and an upper radius shrinking relative to the outer width. The existing strict diagonal theorem then produces an actual positive width `d` with

`inner / d → 0`, `d / outer → 0`, and `d → 0`.

This is exactly the quantifier strength required by the zero-ring premise. The proof does not attempt to infer arbitrary intermediate-scale vanishing from just one fixed compact test.

The public contradiction applies that premise on the same strict selected clock. Each charged half-ball is contained in the fixed rescaled native ring at its own intermediate width. On the ring's exact original footprint, original continuation density is nonnegative almost everywhere and integrable. Monotonicity transfers the fixed positive native charge to the ring; this contradicts its native mass tending to zero.

## Quantifier audit

The output has the order:

- for each positive tolerance;
- there are positive lower and upper cut thresholds;
- for every fixed sufficiently deep cut pair;
- the bound holds eventually along the original selected sequence.

The eventual index may depend on both cuts. The source documentation expressly states this, and the proof respects that order. There is no replacement by a single eventual index uniform over all cuts.

The first theorem needs only an outer anchor. It does not assume equality of inner and outer attaching values, small image diameter, whole-neck residual vanishing, or class conservation. Consequently, it does not use a conclusion from the desired neck argument to prove the mass estimate.

## Exact ordered-readout consumer

The second public theorem calls the existing `cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass` once. It returns that same readout `R`, its same strict refinement `τ`, and the existing strictness of `σ ∘ τ`.

For the band between `k.castSucc` and `k.succ`:

- `R.confined k.succ` supplies the outer anchor's membership in `K`.
- `R.label k.succ` supplies its literal gauge boundary label. The required nonzero index follows from `Fin.succ_ne_zero`.
- `R.outer k.succ` supplies the actual parent ray map, its limit, its positive ray interval, and every fixed outer-ray limit.
- Width positivity, convergence, and strict radial separation are inherited from the same finite ordered width family.
- Graph input is transported with `hData.refineOriginalForPackedPlane hτ`.
- The eventual original trace is pulled back along the same strict refinement.
- The arbitrary strict-intermediate zero-ring premise is applied at the composite clock `τ ∘ ψ`, keeping the same additional `κ`.

All maps, centers, widths, original density indices, and physical shifts consequently have the same composite clock. The theorem does not select a different readout for each band or tolerance. The separate eventual thresholds may vary with the band, tolerance, and cuts, which is the claimed and sufficient local statement.

## Applicability to existing actual producers

The producer signatures were checked against the released base sources:

- `PhysicalForestCylindricalOriginalRootOrderedGeometry.lean`, blob `ebbe6a2cca9bf1a6275a23c4dcb48f673310ec7c`: `PhysicalAffinePacking.exists_original_moving_root_ordered_bands` constructs the finite positive separated widths, preserves literal end widths, and provides actual occupied-site and vacant-gap fences on a common strict refinement.
- `PhysicalForestCylindricalOriginalRootOrderedBoundaryTests.lean`, blob `01bba679aa5d85d6169fbab6dd0d6fa2c6c4783a`: `OriginalMovingRootOrderedBands.boundary_compact_tests_of_mass_exclusion` returns the occupied fixed compact-test vanishing and the exact arbitrary strict-intermediate native zero-ring test used by the new consumer.
- `PhysicalForestCylindricalOriginalRootOrderedBoundaryActual.lean`, blob `03246abf521ccd17a91a01c06040a16ca6185e4e`: the actual maximality adapter produces the original moving signed native mass-exclusion contract under its explicit existing actual-packing and analytic hypotheses.
- `CylindricalBubbleResidualActualMixedOuterCleanMass.lean`, blob `42b98a7fb506a7c892404007788a8d19f831ec06`: positive original compact-test mass is excluded using the same actual maximal packing, retaining the existing chart payload and fences.
- `PhysicalForestCylindricalPackedDiscOrderedZero.lean`, blob `0c2bcd56d9be08364bb1f56c1d11b65ff56e5412`: the existing ordered mark readout has the exact confinement, label and outer-ray fields used above.
- `CompactBubbleAttachmentResidualSubsequence.lean`, blob `cbd759b8c364c2384a566a2201f6c722d4693dfe`: removes the shrinking geometric source area before the native charge contradiction.
- `BoundaryNeckResidualUniformDiagonal.lean`, blob `dfa1bb5a9fe3fa669221127084baad9cfef914bd`: supplies the strict intermediate-scale diagonal with genuine positive widths.
- `CompactBoundaryPaddedChoice.lean`, blob `18ccb6faa933d92b29e7f06fdf882662c7477fea`, and `CompactBoundaryVacantPaddedMass.lean`, blob `a453a592f6aed68f07907723b94c1317bf848665`: contain the existing compact-target pattern which the new source transports to the actual noncompact cylindrical target via explicit compact confinement and the genuine gauge.

For the root ordered-band producer, specialize the new sequence to `P.subsequence ∘ B.select`, shift to `a ∘ B.select`, center to the producer's literal signed center composed with `B.select`, and widths to `B.width`. The producer's displayed native footprints and density clocks then coincide with the new theorem's hypotheses. Further refinement by the returned readout clock remains literal function composition. No new finite all-scale separation or whole-residual-mass premise is needed.

This checked applicability is a statement-level producer/consumer match. The new file does not itself add a full actual-maximal-packing wrapper that manufactures all these inputs, nor does it discharge every prerequisite of the existing producer chain.

## Exhaustive audit and manifest delta

Reviewed audit blob: `ad1a10459a5360789c4c690a0839cebcc6a83ce5`.
Reviewed manifest blob: `302742a10684fc51dc5664bb64f7aa54056cdc23`.

Compared with previously independently reviewed audit `56f77ef5ffa87c9e74e282c1da8bcc0b45456823`, the only changes are the new direct public/import-all imports, the new actual owner, its two exact public theorem names, inventory counts, and scope comments. The actual-origin enumeration, private/generated declaration coverage, recursive Std3 restriction, closed elaborated type checks, full public contract printing, coefficient embedding definition-body printing, and omission guards are unchanged.

The new inventory contains exactly 15 implementation owners and 28 required public heads: 27 theorems and one definition. The manifest's 15 roots equal the audit owner list in exact order. The new source contains exactly the two required public theorem declarations and two private theorem helpers; the latter are captured by actual module origin, despite their declaration namespace being ContinuationBubbles rather than ContinuationLevelClass.

Audit-mechanism source verdict: approved. This is not a report of an executed audit. Final evidence must still bind the checked source tree to successful strict builds and the emitted actual-origin inventory/recursive axiom reports.

## Remaining action and manuscript fidelity

The implementation follows the expected no-residual-charge neck argument: compact graph geometry gives a small-mass-or-probe alternative, failure on deeper cuts produces a strict intermediate native charge, and actual maximality excludes that charge on its exact original footprint. No mathematical mismatch with that argument was found, and no manuscript edit is justified by this review.

This result alone does not produce a relative polygon-class identity. In particular, scalar native mass is not treated as an injective invariant of the integral polygon class. Full finite-forest class conservation still needs the applicable seam/cap and patch control across original attachments, recursive continuous surgery using the actual payloads and labels, and final fixed-full-end sewing. Existing leaf theorems also retain their explicit attachment hypotheses. The action must remain Open until the original full contract is actually derived.

No additional code change was requested by this review.
