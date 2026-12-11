# Independent source review: concrete moving coefficient graph labels

Reviewer: claims_audit. This is a source-contract review; compilation and exhaustive origin/axiom acceptance remain pending.

## Bound source and prerequisites

Reviewed complete source `MovingCoefficientLabelHomotopy.lean`, blob `6cf01f09c470f4ce99c4ef047cbd50f6634bea18` (209 lines, three public theorem heads).

Independently read `ContinuationMovingCoefficientLabels/Geometry.lean` at active source `f4519e1c1770ac917fb9a1fc95e304888a32ec63`, blob `bf22e434455c728deb63a3d9aa366b6622031bad`, and the actual defining sources `Pairwise/CobordismFixedBoundaryCarriers.lean`, `Pairwise/NativeCylindricalGraphSupport.lean`, and the pinned mathlib `Topology/Homotopy/Equiv.lean` / `Basic.lean`. The graph and compact-support definitions are in exposed public sections. Mathlib's `HomotopyEquiv` requires inverse-after-forward homotopic to the source identity and forward-after-inverse homotopic to the target identity, in exactly the order supplied.

## Mathematical and source findings

The generic support premise says that membership in A is independent of the entire planar coordinate and depends on the unchanged compact pair/rest coordinates. The actual coefficient label satisfies this premise by the existing identity between the literal original moved lower support and the actual time-one height image. No equality with an unmoved support is substituted.

The forward map is the literal subset inclusion, explicitly retained in the conclusion. The inverse sends the planar coordinate z to the graph point `(z.re, prof z.re)` and keeps both original sphere coordinates and every remaining coordinate fixed. Continuity uses only continuity of the profile and product/subtype continuity.

On a graph point, the real-coordinate parametrization proves that projection followed by graph reconstruction is exactly the original point. Hence inverse-after-inclusion is an equality of continuous maps, stronger than a homotopy.

The opposite composite is the vertical projection. Its displayed homotopy interpolates the imaginary coordinate from `prof z.re` to `z.im`, with real and compact coordinates unchanged. Every intermediate point remains in A by its exact compact-coordinate membership characterization. The endpoints and continuity match the actual subtype maps; no compactness, bounded planar window, extra smoothness or nonemptiness is required.

The actual-profile theorem uses the same `movingCoefficientLower` and `originalMovedLower` as the established geometric inclusion. The selected-track and relative-track corollaries invoke their existing smooth-profile continuity proofs at the original clocks, including both Boolean directions and all neck/source parameters.

## Public head inventory

1. `JainFirst.Unconditional.ContinuationLevelClass.exists_physicalProfile_label_homotopyEquiv`
2. `JainFirst.Unconditional.ContinuationLevelClass.exists_selectedTrack_label_homotopyEquiv`
3. `JainFirst.Unconditional.ContinuationLevelClass.exists_relativeTrack_label_homotopyEquiv`

Each returns the actual inclusion as the forward map, its exact continuous left inverse, and the literal inverse-coordinate readback. The auxiliary vertical homotopy and generic construction remain private.

## Scope

Source review passes; no correction requested. This establishes homotopy equivalences of the actual boundary-label spaces. It does not modify an analytic map, either full end chord, or a moving boundary trace. Mapping-cone homology injectivity/conservation still belongs to the separate algebraic comparison, rather than being asserted by this source.

The current file has ordinary axiom-print commands. They are not themselves executable acceptance; the eventual source inventory, full origin audit and strict fresh build must bind this exact source or a reviewed successor.
