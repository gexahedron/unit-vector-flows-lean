# Independent review of the actual two-summand completed partition

**Result: PASS for the bounded mathematical source and direct API review. This research owner and its frozen ancestors are not compiler-accepted by this report.**

## Exact source

Reviewed [fdf983238a02eea214166a48f69b2afd53c764e6](https://github.com/gexahedron/unit-vector-flows-lean/commit/fdf983238a02eea214166a48f69b2afd53c764e6), logical module `JainFirst.Pairwise.NativeContinuationPreglueTwoSummandPartition`, stored under `docs/research/continuation-readout-retention-6e96/two-summand-partition-candidate/`.

The complete source is 25,815 UTF-8 bytes, SHA256 `c423682cf4f1893108fe16c8aefb333209ae85614968ad734a143d233091b421`, Git blob `63d5b52762b192cbef529333bf95b5ae2ee7494e`. It has 438 LF-terminated physical lines; the author's provenance value 439 counts the final empty split row. This is a documentation convention, not a source-byte discrepancy.

I read both public signed theorems and the single private completed-partition helper. The two concrete input constructors are the previously reviewed unweighted ordinary cutoff source at `5397b06f880bf3dc543aca661955502e5706d69f`, SHA256 `e5ae0efdbbfcfdead2c25ff8d8686436a41bb860196288536c7888f091095836`, and central cutoff source at `0df275282b94d1b182f327c14d42733991852a4f`, SHA256 `daf45f982dbccb24fb0bab79e09c2855c5e7b30c5354721d71f8379d74e97c0d`.

## Exact completed source and target identities

Each public proof obtains the actual ordinary pair and the actual central pair from those constructors for the same literal framed preglue W. The ordinary field composition is the signed scalar weight times the identity; the central composition is its complement times the identity. The proof adds those already established contributions and derives their pointwise sum on the whole closed strip.

Thus the public statements do not assume a partition. The private helper temporarily takes the pointwise identity, and both public callers supply its explicit proof.

The helper uses a two-element Bool family of the actual intermediate plane fields. It passes the original cuts and patches to the production `stripFibrePartition_source` at weight zero, with the correct nonnegativity proof, and to `stripFibrePartition_target`. Closed-strip equality supplies the required almost-everywhere statement on the open-strip measure.

I read the pinned production `FibrePartition.lean` at `823065e09d10b0251c770b0f399ce9424fd15f50`, blob `9a9726afc4f6907da23f1406ae28c7ed6ba4d4dc`, SHA256 `2e703c532c38369098266698a82af12d9dc7487dc36594fc4f6ff0f04ff5ff21`. Its source proof uses injectivity of the weak value map on the actual completion. Therefore the resulting source equality retains the longitudinal and transverse raw derivative slots; it is not merely an equality of value representatives. The target proof is equality in the original Lp space.

## Genuine opposite translations

The ordinary maps are the production native patch, source cut, merge and cut. Their intermediate planes are exactly `shiftedStripPlanes C.planes R` in the negative case and `shiftedStripPlanes C.planes (-R)` in the positive case.

The helper invokes `nativeFibrePatch_comp_sourceCut` and `nativeFibreMerge_comp_cut` with those same shifts and actual fields. I checked both declarations and their proofs at the pinned production blobs `d13065413ec296497debeaa14249dcfd8910fd77` and `faa56612c42bb8e7ab903cb714d44edcb9f618d5`. They cancel the actual forward and reverse translations before the finite partition theorem is applied.

The central maps remain in their original coordinates. No weighted translation is treated as an isometry. Every completed source map in this owner has weight zero; the geometric data still retain the original delta. A later return to the original weighted problem is not supplied by this owner.

## Quantitative witness order

The two constructors produce positive constants BOrd and BCentral before the neck. The proof then fixes B = (BOrd + BCentral) * (2 + cutoffDerivativeBound), also before the eventual R and every admissible frame proof.

Nonnegativity of cutoffDerivativeBound gives the factor at least one. The displayed inequalities then bound each original constant and each original source-map bound by B. The eventual condition R at least 64 makes k = 64 * cutoffDerivativeBound / R nonnegative. Monotonicity in both terms transfers the two full derivative bounds to B + k * B.

The same B consequently bounds all four field values, all four source maps, all four target maps and the four actual translated ordinary maps. The quantitative argument does not choose a new constant after R or after the admissible frame proof.

## Same witnesses and remaining scope

The original ordinary C, the supplied initial Q and its global/regional recovery and two-edge trace certificates, the original radius and geometric delta are unchanged. The central input is the original Ccentral and actual xcentral, with the retained readout geometry, core membership, map equality and full end jets of the same continuation component. The same family, parameter, branes and framed preglue T are used in both constructors.

This source does not retroactively enrich an arbitrary weak recovery choice. It consumes the existing stronger certificates for the same Q and never reselects Q, C, x or the parameter. Its sphere-product specialization is explicit.

I found no additional concrete mathematical or direct API problem in the inspected assembly. The source uses explicit Floer domains and literal model expressions in ambient variable declarations; known ancestor elaboration repairs remain separate obligations. No Lean execution, exhaustive actual-origin scan or fresh acceptance is claimed.

The theorem supplies actual bounded cuts, patches and exact completed partitions. It does not supply the component inverses, small forward/reverse commutators, phase-integral identities, kernel rank or the final sliced inverse. The full breaking sliced-inverse action remains Open.
