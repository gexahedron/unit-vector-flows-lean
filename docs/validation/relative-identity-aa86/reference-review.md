# Independent source review: certified identity reference attachment

## Verdict and scope

**UNCOMPILED — static mathematical/source review only.**

Reviewer: the independent `claims_audit` subagent. The implementation author
was the `paper_audit` subagent. This review does not certify kernel acceptance,
fresh compilation, recursive axiom closure, imported-artifact provenance or
closure of `continuation-analysis--identity-face-regularity`.

The three reviewed sources give a coherent construction of finite reference
data on a deterministic local restriction of the supplied certified cylindrical
tube. I found no mathematical assumption hidden behind the construction, no
change of weight, no new regular cylindrical member and no use of target
Fredholmness or target surjectivity. The distinction between finite attachment
data and an actual completed joint section is stated honestly in the sources.

The worktree HEAD at this review was
`e5d072f1366cbc186c769c36c41118dc574dfb7f`. The reviewed source bytes are fixed
by the following SHA-256 values; the hashes, rather than HEAD membership, are
the precise scope of this review.

| Source under `JainFirst/Unconditional/RelativeIdentityRegularity/` | SHA-256 |
| --- | --- |
| `ReferenceReadout.lean` | `f3b841bc227dc8dc1c8f40e12002e099316fac2e2a445782bcc0ca2e06e7c49c` |
| `ReferenceRadius.lean` | `971169c4e0874f6a6ea9d5b6cdcedea2b1ed92876857a97928ea48d07e81c086` |
| `ReferenceMoving.lean` | `e411a9e606433d489a567455dba66e19b40b7f55e0c6e63e5ea634f9d9290f2f` |

## ReferenceReadout

The starting object is the supplied
`CobordismFixedBoundarySpatialSectionData C`. Its spatial tube `C.S`, compact
tube, center, frame, weight and original finite readout are inputs that remain
fixed. The constructor appends one bounded longitudinal clock to the original
compact finite feature map. The original feature is retained as the second
coordinate, and `certifiedReferenceFiniteReadout` ignores the appended clock in
its vertical displacement readout.

The first-jet estimate is derived from actual existing data: the second
coordinate of `C.background z` is the derivative of the original physical
feature map. The product-norm estimate and the bounded-continuous-function norm
give its bound. This uses `C.background_exact`; it does not posit a new decay,
regularity or end-jet hypothesis. Smoothness of the center follows from
`C.centre`, `C.S.zero_mem_core` and `C.S.map_smooth_on_core`.

The appended clock has an existing compactification and a bounded physical
first derivative. The existing product first-jet lemma then applies to the
actual product map. At every center point, the vertical derivative of the
appended readout is the vertical derivative of the original compact tube
readout, because those displacement functions are definitionally equal.
Consequently its injectivity and ambient-domain membership follow from the
original compact tube and the stated open ambient domain containing the
ambient inclusion.

The existing compact-range coefficient-radius theorem is applied with initial
radius `min C.S.radius T.radius`. It returns an open first-jet domain and one
positive radius bounded by both original radii. The readout equality uses the
original compact tube's exact readout and `C.compactTube_eq`. The clock equality
also retains the physical transverse coordinate on the entire closed strip.

I checked these steps against the declarations in:

- `CobordismFixedBoundarySpatialBackground.lean`;
- `CobordismFixedBoundaryNativeSectionData.lean`;
- `NativeSelectedContinuationSectionBackground.lean`;
- `NativeSelectedContinuationSectionFrameConstruct.lean`;
- `NativeRelativeContinuationSectionCompactReadout.lean`.

## ReferenceRadius

The local coefficient radius can be smaller than the original tube radius.
This file resolves the resulting API mismatch explicitly using the existing
`SpatialStripTube.shrink` construction, rather than asserting that the new
readout covers a larger radius than was proved.

The restricted tube has the same weighted completed state space, boundary
planes, value map, physical tube and compact tube. Its region is a subset of
the original region. Core membership is equivalent within that restricted
region. The complete compactified map and inverse physical frame agree there,
and the center map is the original center. The frame equality is asserted on
the closed strip, which is sufficient for the almost-everywhere residual
comparison on the open strip.

The full-radius readout and coefficient-domain conclusions are valid because
the radius of the restricted tube is definitionally the already proved local
radius. They do not enlarge the original finite-domain result. The supplied
certified object `C` and its original linearization remain unchanged.

The source relies on the existing checked-in radius APIs in
`Unconditional/ContinuationBreakingIndex/NativeRadius.lean`; its uses of
`shrink_region_subset`, `shrink_core_iff`, `shrink_map`, `shrink_map_zero` and
`shrink_frame` match those declarations.

## ReferenceMoving

The open ambient domain is specialized to the full product's sphere domain,
which contains the actual ambient inclusion and is invariant under the planar
shear. The existing domain-invariance theorem therefore keeps the entire
constructed finite coefficient domain at every neck parameter.

Physical readout equality is correctly restricted to a neighborhood
`T₀ - 1 < neck < T₀ + 1`. On that neighborhood, the bounded longitudinal clock
has the same exact tail effect as the original clock. This is the hypothesis
of the existing `sectionGaugeClock_at_boundedLength` theorem. The source does
not incorrectly infer physical equality at every neck from the stronger
all-neck domain-invariance statement.

Both forms of the physical readback are present: one on the original tube's
local value ball, and one on the entire radius of the deterministic restricted
tube. At the reference parameter, the finite readout and compactified chart
map are literally the original ones. The argument retains the full product
and complete source paths; it does not introduce a planar-only substitute.

The general `T₀` construction is finite geometric attachment data. A section
centered at a nonzero neck would still require an actual solution of that
neck's equation. No such solution is asserted here. For the requested
identity face, `T₀ = 0`, and the ordinary/identity solution correspondence is
handled separately.

I checked the moving-domain, finite-clock and readback calls against
`NativeRelativeContinuationSectionMovingReadout.lean` and
`NativeRelativeContinuationSectionMovingTube.lean`.

## Original-contract boundary

These sources do not yet construct the completed joint section `Ψ`, its
geometric/Hilbert parameter derivative or the full native local-zero atlas.
They also do not identify an arbitrary independently selected moving reference
chart with this certified cylindrical tube. The existing `#173` producer must
be instantiated with this supplied restricted reference, choosing its
coefficients and section once thereafter. A producer which first chooses a
different reference cannot be substituted without another proof.

The reviewed record is a finite readout record. It is not, merely by its type,
the full `RetainedMovingReferenceReadout` record with all its endpoint,
boundary and tangent clauses. Those clauses must be supplied by the existing
original-tube geometry or by an explicit construction-time attachment. The
same-tube derivative comparison can consume the actual local residual after
that attachment; it does not make the missing producer conclusion an axiom.

No change to the mathematical paper is justified by these three sources.
They make the usual local choice of chart neighborhood explicit while
retaining the original weight and original geometric objects. Completion of
the concrete producer attachment and kernel validation remain necessary before
any acceptance claim.
