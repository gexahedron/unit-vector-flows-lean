# Independent review: retained wide mixed readout and occupied probes

Reviewed candidate sources:
- OriginalMixedWideReadoutSources.lean:
  b21c6524538023398a7fe2d6b98f53bbdd1c4825.
- OriginalMixedWideOccupiedLimit.lean:
  387153061df0378fdc2751d4dd3d84eee79010ad.

The bounded source-level contracts pass. Neither candidate has a compiler
or exhaustive-origin acceptance in this review.

## Primary dependencies checked

The source-retaining band constructor61bcd5fc5e1fe7dcdd89942b8fad615baaaa3b99
was independently reviewed in df7c01400ebb1119c263ff903bac779e063bddd8.
I read the exact same-readout mark theorem in6de96117ca4a073e26f05c7c2954c990c4087c74.
I also read the relevant original producers/definitions, whose local Git
identities are:
- PhysicalForestCylindricalPackedMixedZeroBands:
  7c1a9d6eb501fc6195632857eb4c607c18595730.
- PhysicalForestCylindricalOriginalRootProjection:
  c0e55f592f2d647aee4d1664c0ac1817aa31ec7c.
- PhysicalForestCylindricalOriginalRootOrderedSignedTests:
  8d8a9374e65caac93473d1c62038d9add0f66aa7.

## Same packet and all marks

The readout producer calls the retained band constructor once and returns
that same B and its physical points. Its further tau is precisely the
existing native ordered readout selector. The source alternatives and
exact membership remain on B.select; the chosen readout lives on
B.select composed with tau. These clocks are stated distinctly.

The original compact-test exclusion supplies both occupied tests and
universally refinable clean rings. The latter is consumed at tau composed
with every proposed further selector. This is the exact clock needed by
the same-readout all-mark theorem. It identifies all marks with the
already supplied outer endpoint, including the last/first comparison.
The proof never chooses a second readout to identify the first.

The outer and inner rays are reindexed using the actual last and first
width identities. Original gauge, root coordinate, compact confinement
and boundary label are preserved. The clean-mass exclusion remains an
explicit producer input here; this source does not claim to derive it
from maximality by itself.

## Occupied nearest probes

The finite signed set is exactly the map of the retained physical set
by the signed involution, filtered to the closed half-plane. Thus signed
membership pulls back to membership in the actual physical F. Its
inserted zero is rejected by the raw nonzero direction. Every other
exception has a retained original chart. Refining its actual role by
the supplied tau produces the precise intrusive point and scale rates.

The child-to-middle rate is derived from the genuine clearance floor
and radial order. The middle-to-parent signed rate follows from the
existing true-nearest ancestor control, transported to B.select. These
are exactly the inputs of the retained nearest-forest intrusion
exclusion. The closest comparison is against every direct child at the
fixed parent attachment, including plane children; no covered-old-chart
or sibling-separation conclusion is taken as a hypothesis.

At an occupied width strictly above clearance, clearance divided by
that width tends to zero. The exact original projected-centre theorem
therefore gives zero normalized drift, with the original upper/lower
sign preserved. Subtracting that drift transfers the raw probe limit to
the projected frame. This use is restricted to widths above clearance;
it is not used at the comparable-clearance scale.

The actual physical strip and the projected centre's literal edge put
the moving signed probes in the closed half-plane. Closedness gives
the same property at the limit. The proved finite-set avoidance gives
eventual membership in the clean domain. The existing locally uniform
readout can therefore be evaluated at these moving probes, including
the real boundary. Its own clean rings identify the same mark with
P.map parent zParent.

The affine source recovery is exact: the signed involution is applied
twice, division uses the positive retained width, and the original
horizontal level shift is restored exactly once. The conclusion is the
literal original stripMap on P.subsequence composed with B.select
composed with tau. No new selector, target-image estimate, full annulus
mass assumption or modified-map PDE is introduced.

## Inventory and limits

One public theorem per module:
- cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests.
- cylindrical_packed_mixed_wide_nearest_occupied_probe_limit.

Both are in JainFirst.Unconditional.ContinuationBubbles, and their
single public guards name those exact heads. The occupied exception
exclusion is private and will require the usual actual-origin recursive
axiom review with the full module.

These are the wide readout and occupied branch. Vacant wide probes,
comparable clearance and narrow interior regimes remain separate
consumers. This review does not claim the full disc-parent junction,
class conservation, or acceptance of any expanded CI inventory.
