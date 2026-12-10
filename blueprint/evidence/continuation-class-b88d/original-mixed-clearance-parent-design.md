# Same-readout mixed clearance mark: bounded composition check

Status: exact producer/consumer source review passed; no new Lean source was written in this check. This result is separate from the compiled 28-origin acceptance.

## Source bindings

- Retained true mixed exception sources: OriginalMixedClearanceSources, blob `9a34f17d4b943623883e6cab11b5537d0c92a199`.
- Actual same-clock locally uniform producer: OriginalMixedClearanceUniform, blob `1ea9683e30ac7b6fad85a5fa4e5e077e8d6914ea`.
- Existing actual mixed mark proof: PhysicalForestCylindricalPackedMixedZero, blob `cc4bfd30dd9b9695c001c4d059d5722c7610a8fe`.
- NativePackedMixedZeroSite definition: PhysicalForestCylindricalPackedMixedZeroRays, blob `cc0ba4ef9cae20bae5eb9182bf64b79bda083f77`.
- Intermediary ray consumer: PhysicalForestCylindricalOriginalRootMixedRays, blob `27603e915fae8c3c57382f09d073d7a7013f36a2`.
- Same-site endpoint producer: PhysicalForestCylindricalPackedMixedZeroEndpoints, blob `fad59cbe05f088a186ef611ae9c273ff38c30a3d`.
- Actual wide-chain consumer: PhysicalForestCylindricalPackedMixedZeroBands, blob `7c1a9d6eb501fc6195632857eb4c607c18595730`.

The five existing source modules were checked at contribution710923, in addition to the isolated proposed source blobs.

## Exact retained-set compatibility

Let Z, points, F, κ, middle be the witnesses returned by1ea968. Its hSigned states

w∈F iff w∈HP and signedOffset(top,w)+(if top then i else −i)∈Z.physical_excluded.

The existing Z.signed_off states that the same raw point is not in Z.physical_excluded when w∈HP\\Z.signed_excluded. Therefore F⊆Z.signed_excluded follows directly by contradiction. No minimality or constructor-specific equality of Z.signed_excluded is needed.

Hence the locally uniform convergence on HP\\F restricts to HP\\Z.signed_excluded. Taking its pointwise limit gives precisely the old hVal input, with the same original maps, Z.select∘κ and middle. This restriction is used only to identify the constant; the stronger original convergence domain HP\\F is retained in the final output.

## Concrete wide-half composition

Use σ₀=Z.select∘κ and the old definitions of shifted center c, root, q and shift. The retained Z.literal_clearance and Z.center_eq give the exact hD input of native_cylindrical_mixed_intermediary_rays. The same compact carrier and hUniform.tendsto_at provide its remaining inputs. The theorem may choose a strict ν and a completed real child ray, but that ray converges to the same middle supplied above.

Set ξ=Z.select∘κ∘ν. All actual data refine on this one internal clock:

- Z.clearance supplies positive d and d→0.
- The absolute parent scale supplies positive ρ on the selected clock and ρ→0.
- Z.sphere_lt_clearance and Z.clearance_lt_parent give the exact inner and wide separation limits.
- Z.literal_clearance gives the physical strip-height clearance after the original real shift is removed.
- immediateNativeAncestor_refineOriginal_iff retains the same nearest parent.
- Q, R and actual use their existing refineOriginal operations; original hMax is used on these actual refinements, not on patched maps.
- native_packed_mixed_zero_endpoints takes the same Z and κ∘ν, yielding the parent ray approaching P.map parent z, its actual label, and the required outer readback.
- The original_moving_root_native_boundary_test_of_actual_maximality call in cc4bfd gives exactly the wide-chain compact-mass input on Px/Qx/Rx.
- cylindrical_packed_mixed_wide_chain_of_native_tests then returns a PhysicalNeckBandChain whose inner endpoint is this middle and whose outer endpoint is P.map parent z.

Its mark_eq field therefore proves middle=P.map parent z. Although the ray and wide-chain arguments make auxiliary strict selections internally, this is an equality of two fixed target points. Rewriting the original κ locally uniform conclusion gives the desired parent-mark limit on the original stronger domain HP\\F. No extra selector is added to that conclusion, and no independent clearance constant or site witness is constructed.

## Adapter burden and scope

The wide half of cc4bfd already provides all genuine analytic inputs. The narrow chain, hNarrowRatio, the d/4 parent cap estimate and the child-infinity attachment equality are unnecessary for identifying the clearance constant with the parent mark. A bounded private consumer plus a strengthened actual producer is therefore feasible without a new analytic premise.

This check does not produce a total parent-junction theorem, classify all radial probe regimes or address every positive-height mixed branch. It identifies exactly the constant in an already constructed true clearance-lens readout. The stronger nearest-clearance exclusion consumer2ba803 can then use that identified value on the same retained witnesses.
