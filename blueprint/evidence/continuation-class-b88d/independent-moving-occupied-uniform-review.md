# Independent review: occupied moving boundary lenses

Reviewer: claims_audit, independently of implementation author paper_audit.
Date: 2026-12-10.
Review mode: read-only source and original-contract review, without a claim of successful elaboration or fresh executable acceptance.

## Reviewed source and decision

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingOccupiedUniform.lean`.
Exact reviewed Git blob: `14f53eb0878662667ed9d62cd36023be36fd5f69`.

Public theorems:

- `JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_occupied_boundary_lens_locally_uniform`.
- `JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_ghosts_locally_uniform`.

Source-contract verdict: approved. This is a genuine upgrade from original pointwise occupied ghost readback and original compact-test mass vanishing to local uniform convergence of the same original maps on the same clean relative half-plane. It includes the real boundary edge but excludes the supplied finite set throughout.

No new selector, chosen ghost, modified map, uniform image-bound premise, total residual vanishing premise, or whole-forest conservation conclusion is introduced.

## Inputs and exact identity retained

The first theorem retains the original continuation sequence `u`, original selected clock `σ`, horizontal shifts, local datum `D'`, actual gauge `g`, genuine frozen Lagrangian trace `j`, and compact confinement `K`. It assumes the existing selected graph input and eventual actual boundary trace on the same physical source window.

For a real centered positive dilation `planeRescale (c n) (d n)`, it uses two explicit original producer outputs:

1. Every fixed compact test contained in `HP \\ Z` has original native continuation mass tending to zero on its literal signed and shifted physical footprint.
2. At every point of that same clean relative half-plane, the original rescaled selected map converges to the same point `x ∈ K`.

The result is `TendstoLocallyUniformlyOn` for exactly that original map family and constant limit on `HP \\ Z`. There is no alteration of the two input clocks in the conclusion.

## Full relative half-ball geometry

At a point `z₀ ∈ HP \\ Z`, finiteness of `Z` supplies an ordinary open ball avoiding `Z`. The proof takes a smaller radius `r > 0` and the compact test

`T = HP ∩ closedBall z₀ r`.

This is a complete relative closed half-ball. It is not just a punctured interior or a radial segment. Its containment in the clean set follows from the strict radius margin relative to the ball avoiding `Z`.

The exact existing theorem `positive_signed_affine_relative_half_balls` is used twice, once for closed balls and once for open balls. Its hypotheses are precisely `(c n).im = 0` and `0 < d n`. They imply

`planeRescale (c n) (d n) '' T = HP ∩ closedBall (planeRescale (c n) (d n) z₀) (d n * r)`,

and the corresponding equality for the smaller open half-ball. The signed upper/lower source transformation is applied afterward by `boundarySourceAffine`; it is not substituted into the positive-dilation lemma.

These image equalities cover both boundary and interior points, including a center lying above the edge. The original half-disc control theorem permits such a center; it does not require that center's imaginary part to be zero.

## Source area and original native mass

The proof derives the source-area equality

`volume.real (Tn n) = (d n)^2 * volume.real T`

from the existing `integral_affineFootprint` theorem with constant integrand one. This is the actual two-dimensional Jacobian. Compactness makes the fixed test's area finite, and `d → 0` gives vanishing source area.

The native mass hypothesis applies to this exact fixed compact `T`; its conclusion already concerns the exact physical footprint of `Tn n`. Adding the derived source-area limit yields the small total required by the existing original native half-disc estimate. The argument does not assume small graph area, nor infer native mass from a merely geometric area estimate.

The proof also establishes eventual containment of the entire moving compact image `Tn n` in the fixed original source neighborhood using the existing compact affine shrinking theorem. This containment is proved, not added as a family-of-scales hypothesis.

On that neighborhood:

- smoothness comes from the actual original strip;
- compact confinement comes from `hConf`;
- the local equation and native density identity come from `hData.native`;
- the actual graph boundary trace comes from `hTrace`;
- graph tameness comes from `hData.tame_neighborhood`.

Integrability and equality between local native mass and original physical mass are proved by the existing measure-preserving signed coordinate change. The almost-everywhere density identity uses the null real axis and the original equation in the open strip; it does not require extending the PDE across the boundary.

## Anchor and uniform convergence quantifiers

For each desired target ball around `x` and each clean source point `z₀`, the generic half-disc theorem provides its positive mass and anchor tolerances. The anchor uses the continuous actual gauged embedding

`(z,v) ↦ cylindricalNeckEuclideanReadback (g.symm (z,v))`.

The physical source center converges to the original boundary point `q`, and the pointwise hypothesis at `z₀` gives convergence of its original value to `x`. Their product therefore supplies precisely the generic half-disc anchor.

Eventually, source containment, actual PDE/trace, integrability, total smallness, and anchor proximity hold simultaneously. The existing half-disc control then bounds every original value on the smaller physical relative half-ball. The exact open-half-ball image identity pulls that bound back to `HP ∩ ball z₀ (r/2)`.

This is a fixed relative neighborhood of `z₀`, with one eventual bound for every point in that neighborhood. It is exactly the local uniform convergence quantifier order. No exchange of pointwise and uniform limits is made without the PDE small-mass estimate.

The chosen neighborhood is valid in the relative topology of `HP \\ Z`, including when `z₀` lies on the real axis. The larger compact test remains clean by construction. The result remains local; it does not claim uniform convergence on the entire noncompact clean half-plane with one global eventual threshold.

## Same-readout consumer

The second theorem receives an already chosen `NativeSignedBoundaryOrderedMarkReadout R` for the same maps, clocks, centers, widths, confinement set and gauge label.

For each middle occupied width, it applies the first theorem with:

- `d = width k.1`;
- `x = R.mark k.1`;
- compact membership from `R.confined k.1`;
- pointwise convergence from exactly `R.ghost k`;
- native compact-test vanishing from exactly `hVoid k`.

The result uses the same `R.mark`, original sequence, selected clock, physical shift, positive shrinking width, and finite exception set `Z k`. No new extraction is performed. Strict radial separation and endpoint matching are unnecessary for this local occupied-width conclusion and are not introduced as extra assumptions.

The earlier root ordered-band compact-test producer and same-clock mark readout can therefore supply the displayed inputs under their own explicit hypotheses. This theorem does not independently manufacture the actual packing or remove those producer hypotheses.

## Independently inspected source dependencies

- `OriginalRelativeHalfBallsAffine.lean`, blob `40db8f26d4b474c4d2ac2cc730117103c1dc1327`: positive real affine maps preserve full relative closed and open half-balls by exact image equalities.
- `JainFirst/StripBubble2Separation.lean`, blob `efb7ff963b980266a6d1325eaf5d2a88310c17d9`: `integral_affineFootprint` gives the squared real scale Jacobian and the exact affine map.
- `ContinuationBubbles/CompactBubbleComparableInterior.lean`, blob `dd071d70970ecfe197c4562038aae9c71bec091e`: `compact_comparable_affine_eventually_maps` gives whole compact-image containment from center and dilation convergence.
- `OriginalNativeSignedHalfDiscWholeMark.lean`, blob `29934a1befb3649716806f1001ccc015fc5ccfc7`: original native density plus literal source area and a gauged anchor control the entire smaller relative half-disc.
- Previously reviewed `PhysicalForestCylindricalPackedDiscOrderedZero.lean` and `BoundaryNeckBypassOrderedZero.lean`: the exact existing mark/confined/ghost fields used by the direct consumer.
- Previously reviewed `PhysicalForestCylindricalOriginalRootOrderedBoundaryTests.lean`: the original occupied fixed compact-test mass output.

## Audit and remaining scope

This file adds one actual implementation owner and two public theorem heads. If appended to the reviewed 15-owner contribution, the exhaustive audit and manifest must contain 16 actual implementation origins and 30 required public heads, namely 29 theorems and one definition. The owner is the ContinuationLevelClass path although the public names are in ContinuationBubbles. Actual-origin enumeration must continue to be used.

Source approval does not establish that the draft compiles under the strict warning gate, nor that its full transitive axiom report has executed successfully. Fresh exact-source compilation and exhaustive audit output are still required.

There is deliberately no assertion at the finite excluded sites, across a junction, on a cap altered by surgery, or for a whole finite forest. The result supplies a real original-map uniformity input on occupied clean lenses. The missing attachment-site and recursive class-sewing steps remain explicit, and the full level-class-conservation action must remain Open.

No manuscript mismatch or corrective code change was identified by this review.

## Exact 16-owner exhaustive audit expansion, subsequently reviewed

The proposed audit and manifest were then independently fetched and compared:

- Audit blob: `52187e481f55e63ae7619ef34c526f8c409d8d95`.
- Manifest blob: `9ef583cfa995dfa082a45a204b0526ba06adf3c8`.
- Prior approved audit: `ad1a10459a5360789c4c690a0839cebcc6a83ce5`.

An exact whole-string transformation confirms that the only audit changes are the two imports, the appended actual module owner, the two public names listed above with that owner, the 16/30 size assertion, and corresponding scope/count comments. All actual-origin, recursive axiom, closed type, public definition body and omission-checking code is byte-identical.

The audit contains exactly 16 unique implementation origins, 30 required public heads, 29 theorem entries, and one definition entry. Its owner array equals the manifest roots in exact order. Both new public heads agree with the source declarations and are assigned to `ContinuationLevelClass.OriginalMovingOccupiedUniform`, independent of their `ContinuationBubbles` namespace.

Audit/manifest source verdict: approved. This remains a source-mechanism check; actual successful fresh execution and full emitted declaration inventory must still be inspected before acceptance.
