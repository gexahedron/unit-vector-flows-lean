# Exact spacing addendum for the previously observed absolute-value lexer error

Owner: claims_audit. The review binds proof-only token spacing; no public proposition or guard changes.

The earlier complete diagnostic receipt6ae5530dcf307c50024b17fe2043817586a59ddd records OriginalGrowingCutProbeGeometry source145:53: unexpected token '|*'; expected '|' or '|ₘ' (raw line1650). I fetched that durable receipt again and verified the exact diagnostic before propagating the same correction.

| Source | Before | After | Exact change count |
| --- | --- | --- | --- |
| OriginalPackedPlaneJunctionProbe.lean | c194624d536823e6c51d0a2ad27ee2cbb153a1a5 | 7e0bf908646993fc081c87b7832690f4e126298e | 1 |
| OriginalRootInteriorJunction.lean | 8908e1265f9ca6fc0f20f0f78b9cc99cb0faf031 | 323be0e10f90c125e80631e9acc21fa86c3cb2d5 | 1 |
| OriginalRootBoundaryJunction.lean | 094d68c70fad53e357de12f2393083af8b17d57e | e52921ecc77ce40f1a122bc613241cdfb43a79e6 | 2 |

Each change replaces the exact adjacent token sequence '|*' by '| * ' in a local proof expression multiplying abs(P.scale ...) by the existing radius. No expression, constant, inequality, index or selector changes. Both functions remain multiplication of the same radius and the same absolute signed scale.

The first source is active24 and already includes the separate alpha-only lambda repair bound by owner a23273c4a2bd1c530853177936364697cefde7dc and independent review3e0c9903c14feb88085fa1fd0c5b42f15aada195. Its final blob is7e0bf908646993fc081c87b7832690f4e126298e. It was downstream-blocked in the483a run, so this note does not claim a separate emitted diagnostic for it.

The two root sources remain evidence-only drafts outside active24. Their public statements and all axiom guards remain byte-identical. No branch was changed; strict compilation remains pending.
