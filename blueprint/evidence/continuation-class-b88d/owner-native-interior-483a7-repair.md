# Source-bound compiler repair: original native interior neck whole-mark control

Owner: claims_audit. The repair is saved as an isolated Git blob; no branch, manifest, guard or public contract was changed by the owner.

- Source path: JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeInteriorNeckWholeMark.lean
- Before: 3d8a5ddd0b099d35edae5e159dac0bc5cd90dd85
- After: 3618b88ff30a2716396c2f7bbeb64288e2596c74
- Exact failed source commit: 483a7aae3751bad7677478d25c27ea33727b5776.
- Failed run: 48634779642, job149468075060, attempt1.
- Source-bound complete diagnostic packet: 3fd72d6ae94271a5521442b4879e68a5e52baf88.
- Exact block: raw lines1489–1638; primary source error219:8. The later sorryAx guard failure is a cascade from that failed proof, not an accepted dependency.

The original rewrite generated an integral-congruence pattern over an unfolded annulus with an unresolved measure, while the goal used the local set alias T. The repair states the equality of the two volume integrals on T explicitly and applies setIntegral_congr_fun at that expected type. It also gives the compact-annulus measurability proof the expected type MeasurableSet T. The final inequality is obtained by equality.trans_lt followed by the unchanged area bound and unchanged mass estimate.

Only the local hSmall proof block changes. The pointwise density equality, padded annulus, actual maps, source term, constants, target neighborhood and all hypotheses/conclusions are unchanged. Both public theorem statements and both axiom guards are byte-identical. Mechanical reversal of this one block reproduces the complete original file exactly.

This is a source-level compiler repair. It does not assert that the new blob has been compiled or freshly audited.
