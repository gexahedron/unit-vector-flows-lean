# Owner addendum: copied representation repairs in plane drafts

The current frozen15 compiler exposed two representation failures
in source patterns also present in isolated plane drafts. These bounded
repairs propagate exactly those corrections before any plane integration.

## Exact source replacements

1. OriginalNativeInteriorNeckWholeMark.lean:
   be0228c7c4b9f8060d94b9aea587c1dd5a45c179
   becomes d73bd8d14439be254e2d7eff8a83bc3a7b9c429f.

   Sole delta: after h := hKV (hCoord hz), add
   change ψ.symm (ψ (u z)) ∈ Vmark at h
   before the unchanged inverse-chart rewrite. This is the identical
   MapsTo/preimage exposure required in the live92ddb boundary analogue
   (boundary repair8c8a770cc6dac5a75e461c2478db6cebb093e7c0).

2. OriginalPackedPlaneJunctionProbe.lean:
   247a8e2659cd4abc1e8b36f0b2a72346425e3c25
   becomes1a10eb6e0a26ea8f43b4e6f1f20f94091f6f93aa.

   Sole delta: add Function.comp_def to the one_div simplification
   of tendsto_inv_atTop_zero.comp hRad. This is the identical
   composition-to-lambda exposure required by the live92ddb
   growing-cut helper (repaircc535621df6505d80fe138ab27227afa5938656a).

## Preserved contracts

All public statement bytes were mechanically checked unchanged:
two helper heads and three plane-junction heads. Every guard, import,
remaining proof body, target neighborhood, actual source map, signed
scale and selector is unchanged. No mathematical assumption, extra
selection, estimate, or linter suppression is added.

The direct geometric meaning is unchanged: hKV already sends the
actual chart-coordinate value to the target neighborhood, and the
inverse-radius limit already is precisely the desired pointwise
composition. These are source/elaboration corrections, not extra
analytic premises.

This addendum updates the source bindings in owner checkpoint
d72b2b5b8ea299cc5e96a8cbf4d622be8527c660 (plane vacant bundle) and
5d47d40a42b550f9257d2b5c9941f019e0988498 (plane probe/junction bundle).
The earlier mathematical reviews709921927a2a8b24f660bc9e160b4b2d16cc7c7d
andf25dbad1baec1dc287ca6e0c8ce7ab1fb619be29 remain the semantic baseline;
the exact two deltas are sent to the paper agent for independent review.

All plane candidates remain outside frozen15. These drafts have not
been executed or accepted by CI, and this note asserts no such pass.
