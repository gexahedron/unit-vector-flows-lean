# First hosted compiler repair

## Diagnostic evidence

The first warm check used proof `36c6748272f1176ec4a1c34f44fe8f2ff0125723`, controller `8146a51216eb2607a8c7da9a3c99f0467f043783`, and [run 48268699674](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48268699674), attempt 1. Its incremental build failed in `OrdinaryCentre` and `OrdinaryGeometry`; the fresh owned-root batch and exhaustive audit were not reached. This run grants no proof acceptance.

The original provider artifact is `16266102823`, named `disc-finite-energy-400c-48268699674-1`, with 11,999,906 bytes and SHA256 `f35185b56a230b0b39076f85fe3370fcbaae613e3c80a54a9c29b9da9c654ed0`. Independent inspection checked the original ZIP digest, nested archive checksum, inner/outer manifest equality, and every one of its 31 inventoried files. The complete incremental log has SHA256 `9cc31c26388f87b8002ef97f24611df4e420ccc5b969430e3cb206f9c77249f9`. The original failed status and missing fresh receipt are retained as diagnostic facts.

The pinned successful-main checkpoint restore passed. This run preserved ten successful project dependency compilations, including Family and the credited existing local-S finite-energy leaf, and saved its compatible incremental cache. These are dependency-progress facts, not fresh owned-root acceptance.

## Exact source repair

Only two Lean files change.

1. `OrdinaryCentre.lean` directly imports all of `JainFirst.Native.BlockF2TraceBound`, which contains the private `uniqueDiffOn_closedStrip` lemma. The original namespace was correct; the required private declaration was not visible through the other module. The measurability proof uses the existing valid field-expression syntax from `RoundGraphSpliceAmbientEnergy`, with the original restricted-volume target determining the measure.
2. `OrdinaryGeometry.lean` adds `include hplanes hTube` after those original section variables. Lean must explicitly retain these two original geometric identities, and their dependent parameters, in the three intermediate theorem declarations. Both identities were already part of the mathematical source review and are supplied by the actual retained W at the final ordinary call sites.

No theorem conclusion, final consumer premise, physical map, weight, frame, radius, face representative, node, scale or completion changes. The implementation still derives coordinate smoothness from physical smoothness; no coordinate-smoothness, native Strip or finite-energy assumption is introduced. There is no manuscript amendment.

| Source | Repaired SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscFiniteEnergy/OrdinaryCentre.lean` | `9ca5908d6deb250b5cc0cfc264c6ed177b6c2c61de8fb0a53714d5d0aa0dd2c3` |
| `JainFirst/Unconditional/DiscFiniteEnergy/OrdinaryGeometry.lean` | `dd8650fdcbbc842e8821576487b5ba4383ee92a11b5449b0556df3fa866a3665` |

An independent source reviewer checked the exact diff, the private declaration's original module, the accepted measurability pattern, and the unchanged original-W call sites, and approved this repair at source level. `git diff --check` passes. All other implementation, audit and contribution-manifest bytes remain those reviewed at `36c67482`.

## Acceptance boundary

The repaired sources must still pass all seven fresh roots, the exhaustive six-origin/fourteen-public-head/four-definition-body audit, independent original-byte review, and manual review of the complete elaborated contracts. The original blueprint action remains Open until those gates pass; its correct application status afterward is Conditional on the three unchanged correction-family, smoothness and physical-equation prerequisites. A source repair or cache hit does not promote the action.

## Second compiler repair: explicit readback-helper import

The next scoped run [48271944352](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48271944352), controller `0786bcd1f8388c28bbe68b0b22f62f36efd7bd32`, checked proof `1cab1734f868db6d938a79276c9eccf927e6b823`. It compiled `OrdinaryCentre` successfully, then reported that `SpatialStripTube.stripMap_eq_tube_fullBoundedValue` was unavailable in `OrdinaryGeometry`. The original diagnostic artifact is `16267994375`, 6,846,199 bytes, provider SHA-256 `423618769cbf454433ae8039ddea863b94870604910be48682c0852bda40aa90`. This failed run supplies diagnostics, not accepted proof evidence.

The sole Lean change in this repair adds the explicit public import of `JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart`. That existing module proves the required readback identity for the same spatial tube, the same regional state, and the same closed-strip point. No proof body or theorem signature changes. An independent reviewer checked the exact one-line diff and the imported theorem's source and assumptions before publication.

The repaired `OrdinaryGeometry.lean` SHA-256 is `8a799814190d70248b5aa87984fdf0a52eb50a3df1c60781438e080e4f5c1736`. Its three public theorem declarations now begin at lines 54, 66, and 83. The centre source remains `9ca5908d6deb250b5cc0cfc264c6ed177b6c2c61de8fb0a53714d5d0aa0dd2c3`. Complete fresh compilation, exhaustive audit, and original-contract review are still required before acceptance. The paper-facing target retains all three original prerequisites.
