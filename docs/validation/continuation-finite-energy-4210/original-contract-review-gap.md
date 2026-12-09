# Original-contract source review: continuation finite energy

Reviewed by `/root/gap_review` on 2026-12-09T13:18:11.574389+00:00.

## Result and acceptance boundary

The six implementation sources below cover the complete original **energy implication** of `continuation-maps--breaking-finite-energy`. No mathematical mismatch with the original statement, assumptions, manuscript, complete continuation-family carrier, or retained data was found. The paper-facing theorem introduces no centre-energy, endpoint-rate, normalized-target, native-strip, replacement-family, smaller-radius, or altered-weight hypothesis.

This is a **source-level mathematical and original-contract review**, not executable acceptance. The sources still require actual Lean elaboration, the exhaustive complete-type/actual-origin axiom audit, an independent consumer, and original compiler-artifact acceptance. The original node remains Open at the reviewed snapshot. After all gates pass, its appropriate result is Conditional on the original correction-existence, smooth-recovery and physical-equation predecessors; this contribution alone does not make those predecessors or the final Jain theorem unconditional.

Reviewer independence is scoped explicitly: this reviewer authored `PreglueLp.lean` and `PreglueComponents.lean`. The review of `FramedEnergy.lean`, `Compact.lean`, `Moving.lean`, and `Paper.lean` is non-author review. The two authored files were checked here for their role and stated contracts, but this report does not replace another reviewer's independent examination of their proof bodies. Root or `/root/paper_review` must supply that cross-review.

## Exact source inventory

The observed repository HEAD while constructing this report was `4887eacd1391c59a4b2c3a1dd0751c7ba27a4489`. Hashes below pin the actual worktree bytes, including any not-yet-committed source. They are the authority for this review.

| Source | SHA256 | Bytes |
|---|---|---:|
| `JainFirst/Unconditional/ContinuationFiniteEnergy/FramedEnergy.lean` | `676cb9f71852199d617182da93b8438c36fa77b63ecfea31d66803e3c3f52200` | 6587 |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueLp.lean` | `c9192fbadb7a4efa1bc42d433b6a4e851bba8c469601eac8b4cfcbe358538589` | 8258 |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueComponents.lean` | `ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774` | 8924 |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Compact.lean` | `845d5bb6b35b0eff9f11d87451222a93483ca2976e49c0a95bdeb3da599e4ab4` | 8924 |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Moving.lean` | `b33efff4c0a7b7c68272ce538d4259abf84589abaf6821a2d46af083e4bd730f` | 9700 |
| `JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean` | `695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71` | 9306 |

Original baseline: `1c5e92e05923bd2a6dcca215fe2abad94387519b`.

The complete original target node record was compared structurally with `git show 1c5e92e05923bd2a6dcca215fe2abad94387519b:blueprint/milestones.json` and was identical. Its canonical sorted compact JSON SHA256 is `ddaccd74f0ffeb75fda96dee851941084ac46d190c7001778b35ba1b13c30ab3`. The current manuscript TeX SHA256 is `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`, agreeing with the R45 mathematical-reference metadata.

## Original obligation and its exact application

The original action fixes the same coherent correction family C, its original common constants and threshold N, each allowed breaking and each R >= N. The claimed conclusion is integrability on the open strip of the original continuation density of the literal restored map of that family's chosen zero.

The implementation proves the stronger regional statement. For every supplied original retained frame, every admitted neck, and every state of its **whole original coordinate region**, closed-strip physical smoothness and the original physical equation imply integrability of the original continuation density. To recover the original action, instantiate that universal state with the exact chosen zero of C. Region membership comes from the original correction clause (the retained closed correction ball lies in the coordinate region); physical smoothness and equation are exactly the two preceding recovery conclusions. Neither the zero, its chart nor its frame is selected again.

It is legitimate that the regional theorem does not consume the equation value `sectionMap b = 0`: the preceding physical-equation action already supplies the geometric equation for the chosen zero. Smoothness plus that physical equation, together with the original weighted-source membership and preglue geometry, suffice for the energy conclusion. No energy conclusion is built into the premises.

The action's three original direct dependencies remain:

1. `continuation-maps--breaking-coherent-corrections`.
2. `continuation-maps--breaking-smooth-recovery`.
3. `continuation-maps--breaking-physical-equation`.

The reused common-weight, end-jet, breaking-frame, and central-level chord-end results are already in the original target's transitive prerequisite closure. Their use does not require adding a new input to the mathematical statement or changing one of its dependency arrows.

## Complete original family coverage

`PaperFiniteEnergy` and `paperFiniteEnergy` have matching exhaustive cases for all nine constructors of `PaperContinuation`. Each of the eight compact cases invokes `CompactFiniteEnergy`, whose definition contains both signed breaking families. The moving case invokes `MovingFiniteEnergy`, also containing both signed families and retaining its original `forward` value.

| Original constructor | Retained member quantifier | Covered signed families |
|---|---|---|
| `ordinary Pm Pp s Kf` | Every stored parameter b; all original stages, including the empty stage | Negative and positive compact |
| `compactPhysical i Kf` | Every b | Negative and positive compact |
| `compactFinal i Kf` | Every b, with original final-frame data and moved lower brane | Negative and positive compact |
| `ordinaryToIncoming P s Kf` | Every b | Negative and positive compact |
| `incomingToOrdinary P s Kf` | Every b | Negative and positive compact |
| `selectedCompact pm pp i Kf` | Every b, with the supplied selected endpoints pm and pp | Negative and positive compact |
| `ordinaryToSelectedIncoming P s p Kf` | Every b, with the supplied selected endpoint p | Negative and positive compact |
| `selectedIncomingToOrdinary P s p Kf` | Every b, with the supplied selected endpoint p | Negative and positive compact |
| `selectedMoving s he p b forward Kf` | Every c, with original s, p, b and arbitrary forward direction | Negative and positive moving |

No energy, index, nonstationarity or finite-carrier cutoff removes allowed breakings from this result. The theorem covers all component strips admitted by the original frame type, which includes the original allowed breaking carrier. Covering a larger carrier causes no mismatch here.

The same `T : RetainedPaperFrames ... problem` supplied to `paperFiniteEnergy` appears in its conclusion. The proof never calls a frame selector. `retainedPaperFiniteEnergy` is a convenience corollary for the old named choice; consumers of a separately chosen neck-continuous refinement must use the stronger `paperFiniteEnergy` with that exact refinement. They must not substitute the convenience corollary's independently named default family.

## Weights, endpoints, regions and thresholds

The weight is the very same delta indexing `OriginalPacketCylindricalWeight`, the retained frame and `StripW1p`. Positivity is projected from the existing packet certificate. End rates are obtained from `paperRateSuppliers` at this same delta; no weight is reduced.

The negative compact/moving predicates quantify over the original continuous outer input path, original full matched chords x and y, original continuation component w, and original autonomous component u. The positive predicates do the corresponding original output-path quantification. Arbitrary continuous outer paths are not silently assumed smooth: `exists_endChords hLevels w` identifies them with their **same** Hamiltonian-chord paths, and the original endpoint suppliers then give full jets. This is path equality, not replacement of w or of its endpoints.

The negative preglue agrees with the literal endpoint map shifted by +R to the left of its splice and with w to the right. The positive preglue uses w on the left and the literal endpoint map shifted by -R on the right. These signs agree with the original `NegativeBreakingPreglueAtLength` and `PositiveBreakingPreglueAtLength` records.

Each conclusion is about `(T.frames R hR).tube.map b` at the same R and same state b. All hypotheses use the original `tube.region`; no weighted-ball or radius shrink is inserted. No threshold is increased in the new proofs: every R admitted by the supplied original frame start is covered, so every R admitted by the coherent correction family is covered.

For moving problems, the ambient embedding contains the planar factor and every sphere factor. No compactness of the entire noncompact moving target is assumed. The actual compactified map has compact image, which is exactly the compact set used by the density estimate.

## Analytic proof audit

### Original component and preglue estimate

`PreglueComponents` derives two-ended full jets for the same w from the original endpoint-rate suppliers and existing chord-end completeness. The autonomous strip u uses those same endpoint suppliers through its literal `toContinuation` map. The existing longitudinal L2 theorem subtracts the full time-dependent asymptotic chord before using its decay; it does not incorrectly assume that the full transverse derivative of a nonconstant chord tends to zero.

`PreglueLp` uses exact exterior equalities, invariance of the actual open-strip measure under longitudinal translation, and continuity on the compact middle window. The constant or cutoff needed to control the middle may depend on the fixed neck R; this is appropriate because the action asks for finite energy at every R, not a uniform quantitative energy bound over all R. The preglue is allowed to have its genuine nonzero centre residual. Neither the Floer equation nor a native finite-energy strip structure is imposed on the preglue.

### From the same preglue to the same restored map

`framedSection_physicalLongitudinal_memLp_two` first derives smoothness of the actual coordinate values from the inherited physical-map smoothness, using the original frame's full-fibre readout identity. It then invokes the existing reference-subtracted longitudinal estimate at the same positive weight and full tube radius. The fixed first-feature derivative bound is read from the actual retained frame's `features_deriv_le` certificate. The premise concerns L2 velocity only of the independently constructed preglue, and the conclusion concerns the literal current physical map.

`framedSection_finiteEnergy` uses the actual equation of K, the smooth physical map, and its newly derived L2 ambient longitudinal velocity. The existing `ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp` bounds the original density on the compact image of this map using the original exact end data. Thus its conclusion is `IntegrableOn (continuationDensity K ...) openStrip`, matching the original action exactly.

`framedSection_finiteEnergy_of_exactEnds` derives the needed ambient tubular normalization from the actual smooth embedding. This auxiliary normalization is a proof device; it changes no physical datum, selected frame, section, source norm, weight, tube or state. Nonemptiness needed for this auxiliary construction is supplied by the actual centre map's value.

### Signed and paper consumers

The four signed wrappers discharge centre L2 from the corresponding literal `T.preglue_at.at_length R hR` certificate and the exact fixed ambient inclusion. `compactFiniteEnergy` and `movingFiniteEnergy` simply quantify these results over the original retained negative and positive carriers. `paperFiniteEnergy` supplies the original endpoint-rate theorem, literal stored-family exact collars and actual limit-level completeness separately in all nine constructors.

## Manuscript correspondence

The R45 manuscript's proof of `prop:cone` uses breaking and gluing to produce continuation chain maps and inverse homotopies (the paragraph around lines 1427–1434 of `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`). The discussion around line 2913 explicitly obtains finite-energy strips from nearby zeros via elliptic regularity and weighted end estimates. This contribution formalizes precisely the finite-energy step of that standard mechanism for the already specified original continuation preglues.

No change to the manuscript is recommended. The construction of coherent correction zeros, their physical smoothness and their equation remain explicit predecessor obligations. This review gives no acceptance to uniform inverse construction, correction existence, energy convergence, index gluing, collars, compactification, finite counts, or the final graph theorem.

## Required completion checks

Before publishing the action as proved conditional on its predecessors:

- Compile all six exact implementation origins and the complete consumer/audit freshly under the required strict options.
- Check the complete elaborated types and literal `CompactFiniteEnergy`, `MovingFiniteEnergy`, and `PaperFiniteEnergy` definition bodies.
- Check every originating declaration, including generated/private instance declarations, and recursively restrict axioms to the standard three.
- Obtain non-author review of the two Preglue proof bodies and independent verification of the original compiler artifact and hashes.
- Preserve the original target's statement, assumptions and three dependency arrows; retain the Open status until those gates are met.
