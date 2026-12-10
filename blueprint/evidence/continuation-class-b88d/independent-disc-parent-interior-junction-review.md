# Independent positive-height disc-parent junction source review

## Exact reviewed source

Repository: gexahedron/unit-vector-flows-lean.

Candidate: JainFirst/Unconditional/ContinuationLevelClass/OriginalDiscParentInteriorJunction.lean.

Git blob: 6a39a509fdd9445778a8a329c7a1c2fa72ab16da.

Public head: JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_interior_junction_from_growing_cuts.

This is an independent source and mathematical contract review. It does not assert successful Lean elaboration, warning-free compilation, fresh compilation, exhaustive origin auditing, or acceptance into the frozen 15-module contribution.

## Source comparisons and actual input provenance

I read the complete candidate and the actual existing positive-height ray producer, PhysicalForestCylindricalPackedInteriorDiscRays.lean, blob aac691a3c22078643f28afdcf24506ee11f14443. I mechanically compared the candidate's full actual analytic binder block, from the continuation data through the frozen-label closure, with OriginalCylindricalPlaneJunction.lean blob 36795409e18b028df1a5f72b576f5b98842d4683. The blocks agree byte for byte after replacing precisely the original plane-parent shape hypothesis with the stated plane-child and disc-parent shape hypotheses. The added positive-height condition is explicit.

The forest and its nearest-row certificate derive the immediate ancestry and the original signed parent-coordinate limit. The existing actual ray theorem supplies an original strict refinement, literal open-strip clearance, the original inner spherical ray, and the original parent ray at outer width (zParent.im / 4) times the absolute parent scale. Positive height makes this a positive fixed parent fraction. The candidate does not assume either the ray readout or the clean-mass conclusion as an extra analytic hypothesis.

Original maximality supplies the same fixed clean-mass input used in the reviewed plane-parent adapter. The retained plane packet is then constructed once using OriginalPackedPlaneReadoutSources.lean blob 49bb964b21c77f845690d55c2c311ffbe1c40451. Its source roles, exact finite exception membership, windows, mass readouts, ordered widths and all marks are retained together.

## Exact clock, endpoints, and branch scope

The initial ray refinement and the packet refinement compose to one selector orig. This selector is returned before the quantification over every later strict refinement, probe, and growing child radius. Every later argument uses that same packet and the exact original continuation maps at P.subsequence composed with orig and the supplied later refinement.

The full circular child-cut exterior gives the lower endpoint ratio. Original parent-coordinate convergence and the forest's child-center limit give the ratio to the absolute parent scale. Dividing by the fixed positive factor zParent.im / 4 gives exactly the packet's upper endpoint ratio. The true-parent outer-width bound uses that same factor. All-direction nearest comparisons concern every actual direct child at the same fixed parent attachment.

The shared endpoint-ratio consumer in OriginalPackedPlaneJunctionProbe.lean (final blob 1a10eb6e0a26ea8f43b4e6f1f20f94091f6f93aa) then resolves the occupied and vacant alternatives on the supplied clock. The endpoint remains the literal P.map outer zParent. No map, root, forest, scale, label, parent attachment, or terminal value is replaced.

## Result and limits

The mathematical/source contract passes. I found no missing analytic assumption, sign restriction, arbitrary-exception minimality claim, new target-image premise, or misuse of an independent selector.

The theorem covers a plane child attached at positive native height to a disc parent. Boundary-height mixed branches and a simultaneous finite selection for all forest edges remain separate work. The candidate is outside the frozen 15-module build and requires its own compiler and exhaustive audit evidence before acceptance.
