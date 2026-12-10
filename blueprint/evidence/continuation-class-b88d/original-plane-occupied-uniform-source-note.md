# Original moving full-plane occupied readback: source note

Source: `0ad1951e9285e1209fd9095ddd89306203bf81c7`.

Proposed repository path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingPlaneOccupiedUniform.lean`.

Owner: `/root/claims_audit`; independent source review: `adccf6417e957d6d1a79dfba76455b9e6fb4af19` by `/root/paper_audit`. Compilation is pending. This isolated source is outside the accepted 28-owner contribution and frozen 15-owner junction inventory.

## Public contracts

1. `JainFirst.Unconditional.ContinuationBubbles.native_selected_occupied_plane_lens_locally_uniform` consumes the actual `NativePackedPlaneOpenWindows D' u σ shift q K c ρ`, positive original widths `d, ρ`, `d → 0`, `d / ρ → 0`, compact confinement, and the same original scaled native-density mass on each complete compact test away from a finite set `Z`. The pointwise limit is a fixed `x ∈ K`. It proves locally uniform convergence of the literal original values
   `selectedBubbleWindowMap u σ shift n (L (planeRescale (c n) (d n) z))`
   to that same `x` on `Zᶜ`.

2. `JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_ghosts_locally_uniform` consumes a supplied `NativeInteriorOrderedMarkReadout` for the same original maps and clock. It constructs native windows from the existing selected graph, confinement, actual cleared outer ball, and radial order, then strengthens every middle ghost's pointwise field to locally uniform convergence to its same `R.mark`. It chooses no further selector or mark.

## Existing inputs reused

- Accepted native interior-disc oscillation: `OriginalNativeInteriorDiscWholeMark`, blob `e93dfc2cd16d54fabb033236c5ffebeab0ff7c31`.
- Actual native window producer: `PhysicalForestCylindricalPackedPlaneOrdered`, blob `f7e52edca689288a8bedbdf25651cc40148a615b`.
- Existing literal native Jacobian transport and ordered mark fields: `InteriorNeckBypassCommonOrdered`, blob `c5ee709ff244bf1d5c18708c3a429e2b04cb9dca`.
- The local metric anchor argument follows the accepted boundary occupied-readback mechanism, while using the original interior estimate and complete full discs.

For a fixed clean disc, positivity and `d / ρ → 0` put its entire affine image inside the actual outer window. The literal physical source area is `d²` times the fixed test area and tends to zero. The window's density field identifies the original shifted native density with the actual local continuation density throughout the disc; global original integrability is retained. The accepted interior estimate bounds oscillation on the smaller disc, and the already convergent center sample supplies its fixed limiting mark.

## Scope

This source removes no finite exception from the occupied domain and claims no parent-mark equality. It provides no full-plane vacant-annulus image bound. The original clean compact-test mass remains the existing producer output consumed by the theorem; no final regularity, whole-image smallness, class identity, boundary trace, or modified-map PDE is introduced.

All source-level contracts passed independent review. Fresh compilation, exhaustive actual-origin Std3 auditing, and compiled-statement review remain required for executable acceptance.
