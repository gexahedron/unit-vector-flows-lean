# Independent review: mixed wide-band source retention

Reviewed implementation: OriginalMixedWideBandSources.lean, Git blob
61bcd5fc5e1fe7dcdd89942b8fad615baaaa3b99.

Original producer: PhysicalForestCylindricalPackedMixedZeroBandsGeometry.lean,
Git blob 04f3ca42789c0fda27cc589616a3b6fdb1c7cd5d.
Source-retaining finite-fence theorem: OriginalOccupiedExceptionSources.lean,
Git blob 874151f4cc44a71b2f41c8509501bc4f5d18ec55.

## Result

The source-level mathematical and original-clock contract passes. This is
independent static review, not a compiler or exhaustive-axiom acceptance.

The complete public input block is byte-identical to the original
exists_packed_mixed_ordered_bands_of_dominating_floor after replacing the
theorem name. The original signed child scale, dominating floor, actual
nearest-ancestor alternative, outer width, and packing P remain unchanged.

The proof retains the same literal radial-width extraction, first strict
selector, hierarchy transport, and signed inner-width estimate. Its sole
mathematical enhancement is to invoke the already accepted
exists_interior_common_finite_old_fences_with_sources at exactly the old
finite-fence call. This returns the actual finite alternatives and exact
membership alongside the same tests. Membership at zero supplies the old
packet's zero_mem field; no assertion of minimality for arbitrary packets
is introduced.

The final packet uses select = tau composed with kappa and widths
w_i composed with kappa. The returned old-chart alternatives are exactly
those of this selector, with every original chart retained. The final
gap proof is the original refinement argument, including its equality
between the selected native radial distance and the refined distance.
The extra existential points is outside the same constructed packet B;
it does not replace B or independently choose a second clock.

Exact output membership is
z in B.F i iff z = 0 or there is an original index j whose retained
point is some z. The intentionally inserted zero remains explicit.
There is no full-annulus mass, target-image, class-conservation, or
modified-map PDE premise.

## Public inventory

One public theorem in JainFirst.Unconditional.ContinuationBubbles:

PhysicalAffinePacking.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor.

No public definition is added. The single Std3 guard names that theorem.
The implementation imports the original mixed-zero geometry, accepted
old-source retention, and the original wide-geometry implementation for
the existing packet fields. No existing source is edited by this candidate.

Compiler validation and the corresponding origin audit remain required.
