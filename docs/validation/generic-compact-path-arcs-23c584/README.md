# Compact paths contain endpoint arcs

Action: `generic-topology--compact-path-arcs`; coordination: issue #250.

## Exact contract

The target is Hausdorff and each point lies in the source of an open partial homeomorphism to the real line. For every path with distinct endpoints, the construction returns a continuous injective path joining the same endpoints with range contained in the original path's range. The compact-interval corollary has precisely the original continuous-map `[a,b]` contract. No classification of one-manifolds, injectivity of the original path, or equality with its entire range is assumed.

## Construction

1. Two injective paths can be joined without preserving loops. If the final endpoint lies in the first path, truncate that path. Otherwise take the last parameter at which the second path meets the closed compact range of the first, trim both there, and concatenate paths meeting only at their common endpoint.
2. For a path inside one real chart, IVT puts the interval between the endpoint coordinates inside the original coordinate image. Map that interval back through the same chart to obtain a contained arc.
3. Apply the pinned Mathlib finite open-cover subdivision of the unit interval to the inverse images of the real-chart sources. Induct over the resulting finite sequence, using the original subpath images and the trimming theorem. Degenerate intermediate endpoint cases are handled separately.

The original map and endpoint values are retained throughout. All local paths are contained in original subpath images, so the final containment has no replacement-neighborhood assumption.

## Source and reuse

Implementation: `JainFirst/Unconditional/Gluing/CompactPathArcs.lean`.

Required public heads:

- `JainFirst.Unconditional.CompactPathArcs.exists_injective_path_range_subset`.
- `JainFirst.Unconditional.CompactPathArcs.exists_injective_path_of_compact_interval`.

The implementation imports only pinned Mathlib topology/convexity and tactics, with no Floer modules. It uses `exists_monotone_Icc_subset_open_cover_unitInterval`, `Path.subpath`, the real IVT/ordered-connectedness result, and compactness of path ranges. Elementary concatenation and last-visit proof patterns are attributed in the source to later TauCeti `Topology/Path/Basic.lean` at `6aee8e6b5fa1e9e5eb743d6010cc6623ef6370a8`; that module is not present at the pinned dependency revision, and the dependency pin is unchanged.

Audit: `JainFirst/Unconditional/Gluing/CompactPathArcsAudit.lean`. It requires the two actual-origin exported kernel theorems, enumerates every private and generated declaration in the implementation module, prints complete closed types, and recursively limits axioms to `propext`, `Classical.choice`, and `Quot.sound`.

## Validation status

Complete source draft, uncompiled. A second local executor interruption occurred during source-only package setup; no Lean compilation was started and no compiler result is claimed. The complete proof draft was saved remotely before the interruption. Normal fresh strict checks of the implementation and audit roots, plus independent original-contract/evidence acceptance, remain necessary. The source does not promote a blueprint action or claim a native collar, proper ray, or full Jain theorem.
