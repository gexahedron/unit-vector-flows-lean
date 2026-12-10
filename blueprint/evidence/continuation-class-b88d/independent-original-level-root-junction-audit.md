# Original level-to-root junction audit

Status: read-only source audit. No source was changed, no new theorem was compiled, and no completion of the full level-class-conservation action is asserted.

## Scope and conclusion

The reviewed common-junction sources `32cb402fc560ace43df8f9ce8952cb7688434da2`, `e8b17837948a81a7a99e150aa18bd2cad4fbe134`, and `f7d1c9644b31ac2cbaededb8097000b8eafacdcd` concern recorded bubble-to-bubble edges of the original forest. Their conclusions do not include the separate junction from a selected filled strip level to an original root bubble.

I found substantial existing root-specific geometry, actual maximality-to-clean-mass producers, and mark matching. I did not find an exported whole original-probe convergence theorem in the audited root interfaces. The smallest genuinely useful next step is to retain the whole-annulus uniform witness already constructed by the existing outer-ray diagonal; fixed-ray convergence alone is insufficient to cover every later probe approaching a level puncture.

## Existing accepted geometry to reuse

1. `OriginalNearestProbeGeometry.lean`, blob `12371319f108e5f581fc12db9e3eeda8c8a12ea2`, already proves `OriginalMovingRootOrderedBands.nearest_root_probe_avoids_occupied_exceptions`. Its comparison family is every original forest root, `F.parent j = none`. It derives coverage of intrusive original charts through `F.reaches_original_root`, converts the upward path to equality or native ancestry, and uses the genuine nearest rows. It does not assume the desired exception-exclusion conclusion. A new copy of this root geometry is unnecessary.

2. `OriginalOccupiedExceptionSources.lean`, blob `874151f4cc44a71b2f41c8509501bc4f5d18ec55`, already constructs original moving root bands with their actual point roles and exact finite-exception membership. Its last producer is `PhysicalAffinePacking.exists_original_moving_root_ordered_bands_with_sources`. This is the appropriate replacement for an older constructor that discards provenance.

3. `OriginalSignedParentProbe.lean`, blob `696ef1f7ba86230b10c46d3a22b9bf5a879333a7`, is an exact signed-coordinate/readback adapter. It supplies positive width, real center, signed original-scale identity and original affine-source equality. It does not prove target convergence.

4. `OriginalMovingOccupiedUniform.lean`, blob `86dcb6a58ed290cbcd6151bfa2955c924345c541`, gives actual original-map locally uniform convergence on the clean occupied lens from the same readout and actual native mass. In combination with item 1 and retained provenance it supplies the occupied root branch, including boundary values. It cannot alone justify convergence at a discarded exception or throughout a junction.

These files are under `JainFirst/Unconditional/ContinuationLevelClass/`.

## A precise erased outer-annulus witness

In `ContinuationBubbles/CompactBubbleAttachmentOuterRay.lean`, blob `11383d0b0d273e63521a69ea22cbb924ce144a64`, the proof of `exists_compact_neck_outer_ray_refinement` already defines

- δ(n) = 1/(n+1);
- ρ(n) = (r/4)δ(n);
- κ(n) = ρ(n)δ(n)/4;
- K(n) = (closedBall q (r/2) ∩ H) ∩ (ball q κ(n))ᶜ.

The strict diagonal τ satisfies, for every n,

- dist(c(τ(n)),q) < κ(n);
- ε(τ(n)) < ρ(n)δ(n);
- for every z in K(n), dist(v(z),u(τ(n))(z)) < δ(n).

The last conjunct is a uniform statement on the actual shrinking-hole annulus. The public theorem currently returns only positive outer widths, ε/ρ → 0, and convergence on each fixed positive ray. Retaining the displayed conjunct, the same τ/ρ/κ, and κ/ρ → 0 is a bounded strengthening of an existing proof. It introduces no new analytic premise.

After transporting this witness through the existing native selected-level wrappers, continuity of the filled level controls any moving level-domain probe approaching q and eventually outside the κ-hole. Thus probes comparable to or larger than the chosen ρ are covered. The ordered root packet handles the complementary probes with distance to the chosen root center divided by ρ tending to zero.

This distinction is necessary. A fixed sequence ρ → 0, selected before every later probe, does not imply that every probe approaching q is o(ρ). An argument using the inner packet for all such probes would have a quantifier gap. Rechoosing ρ separately for each probe would also fail to provide the required common original clock. The retained uniform witness is a direct route around both problems.

Exact wrapper sources:

- `PhysicalForestRootLevelOuterRay.lean`, `af50a1c99334ac5ff250759a0f2d2ce20890b835`, `exists_native_filled_level_outer_neck_ray`;
- `PhysicalForestRootLevelOuterRaySelected.lean`, `9de177f14fa5e29a6a49d3ec5386f4b147e9c349`, the two selected filled-level outer-ray methods.

Both currently export fixed-ray convergence rather than the whole annular witness.

## Interior and same-edge boundary root packets

`PhysicalForestCylindricalOriginalRootOrderedRays.lean`, blob `165ce4ead4f1c9a4f3117c732b673fe3ad6c2ce8`, already constructs the actual root telescope: preselection, literal outer width, original moving root bands and the original inner/outer rays. Its private constructor uses the older band producer, so the accepted with-sources producer above can retain points without changing the original geometric/analytic assumptions.

The following current interfaces discard precisely the data needed by a whole-probe consumer:

- `PhysicalForestCylindricalOriginalRootOrderedInterior.lean`, `e7e48ff6f5dee63467b8c60ad36c693cacc55657`: `interior_chain_of_clean_tests` constructs a further strict selector, genuine source windows, and an ordered readout, proves adjacent mark equalities, then returns only a band chain.
- `PhysicalForestCylindricalOriginalRootOrderedBoundary.lean`, `da6a76a97eb6765e670afab852b02a97cd72a8b6`: `boundary_marks_of_clean_tests` already returns a selected actual signed boundary readout plus endpoint equality. Its outer consumers retain only the equality.
- `PhysicalForestCylindricalOriginalRootOrderedInteriorFinish.lean`, `79964d9258ecf8482bb7d9ee7fe9ad282f591065`, and `PhysicalForestCylindricalOriginalRootOrderedBoundaryFinish.lean`, `607004233a1073eb59db614808abf6cd29e0276e`, derive occupied tests and gap exclusion from the original native mass and root condition. No modified-map PDE is used.

The actual maximality producers are `OriginalRootOrderedInteriorActual` blob `34fa9b4eb0be4ea6cbe7cb720251b54f37159e1d` and `OriginalRootOrderedBoundaryActual` blob `03246abf521ccd17a91a01c06040a16ca6185e4e`.

A root packet should retain the same chosen bands, exact point roles, all native windows, the same readout, and all marks equal to the literal filled-level value. Then existing plane/boundary occupied estimates, whole-vacant-annulus localization, root nearest-probe exclusion, and radial classification can cover probes below the retained outer width. The newer generic bubble-parent packet consumers must not be applied unchanged: their original-bubble-parent hypotheses and true-parent endpoint differ from a filled strip level.

## Boundary-root sphere transition

I read the full actual mixed-root matching proof:

- `PhysicalForestCylindricalOriginalRootMixed.lean`, `e0dae28b11d180175326e70135fcbb4c20d951ca`;
- endpoints `40069854db2f6a6ae790feab50fc2f80cd544d5c`;
- clearance-lens producer `ce58c32e70fd1c84b6273c5146746e1217319fc5`;
- clearance fences `89f03d127467fe379a04e0f851c2c4863b3fb5b7`;
- actual clearance mass `c51fd7dc49f4dca7a9548835dbd8c4c07567cb13`.

The endpoint producer gives genuine clearance d, outer width ρ, |child scale| ≪ d/4 ≪ ρ, actual interior balls and literal original signed outer rays. The proof constructs a clearance constant, a narrow plane chain, and a wide signed boundary chain, then returns only equality of the original sphere mark and the filled level value.

The actual mass theorem has no artificial zero-membership requirement for the transformed signed exception set. Its old clearance-fence producer nevertheless inserts zero and discards point provenance. At true clearance a nonzero raw probe can have signed projected coordinate zero. The same issue addressed by the reviewed disc-parent mixed provenance work therefore remains relevant at a root. A root adaptation should retain the exact raw physical point roles and construct the true transformed finite set, rather than inherit the artificial zero or assume arbitrary finite sets are minimal.

The narrow/comparable/wide analytic estimates themselves are available for original windows. Their actual root packet, endpoint identification, source provenance and common outer-annulus witness still need to be retained and composed. None of the reviewed root mark theorems alone closes this whole-probe obligation.

## Root choice and clock obligations

The existing occupied root exclusion compares with all original roots. A later fixed-level puncture consumer may use that full finite family, then identify the selected nearest root with the same level/site using original anchor limits, level-shift separation, and uniqueness of the (level,site) label.

`FrozenPayloadAnchoredMaximalOrder.lean`, blob `79073f8cfc6c2763f8e5484ea544ce9033da1d90`, contains the relevant separation argument in `root_eq_of_relative`; that theorem itself additionally requires a relative scale limit and must not be applied to mere center convergence without proving its premises. A short same-root-label helper could reuse the argument.

All packet refinements must retain the original P/Q/R and the exact composed clocks. Finite common selection should happen before arbitrary later probes. The full action remains open until these root junctions and the continuous finite-cut accounting are assembled and audited.
