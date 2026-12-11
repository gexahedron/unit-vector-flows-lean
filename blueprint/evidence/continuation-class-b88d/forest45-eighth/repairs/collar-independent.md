# Independent review: forest a349 Collar repair

**PASS for the bounded source repair.** Retry compilation and complete strict acceptance remain pending.

## Exact binding

- Repository: gexahedron/unit-vector-flows-lean.
- Executed source: a3492f0be0d14dac68662aea4504881d12eef43b; run 48766651866 / job 149919965743.
- Module: JainFirst.Unconditional.ContinuationLevelClass.CoefficientCollarClassTransport.
- Complete diagnostic packet: 8027ceaf02e696bdd6075361fa228a7465764601; relevant original raw lines 2267–2309, context SHA256 f96d85a4dfbc9990e733c30b9a731b1f6ec3d52634dc118de6a12c370aaf326b.
- Canonical raw manifest: 57e0239447b2e86adc43b06b763200495d6f2ce0; full raw SHA256 1f3f741dc1c4cc5fe5092ee39df29897a33f31a6844612233695ca5f3efff3ac.
- Old source cfd1bbedd73364d582b5211669183b9f4f3603e7 → candidate 3b592afd46d4719e4cf2101547def173272d05cc.
- Candidate SHA256 2d46d74e6c096a9e196573a28fcb390dd48bb8e90e4f4b99317e0b4a2e614801, 23,909 UTF-8 bytes.
- Author review 6e38703f2a62cc460f30cab0bbec537bfaee5c05; author machine 6987df8b8a30f046a16ccde999d66c8a4a0d07f9.
- Independent machine: fe363c218c84ddb847d30392c1219728a3cc3c9c.

## What was independently checked

I read both complete sources and the complete emitted owner block. Exactly four prescribed regions transform the old file into the new one; the reverse substitutions recover every old byte. Each replacement occurs once. Imports, options (including the existing resource limit), declaration names/kinds and all five axiom-print commands are unchanged.

Five of the six public headers are byte-identical. The iff header alone gains two explicit `low := Low` annotations. Its complete source-header hash changes from 86e25fdffa5706a5da8d4a200e5388e80efcccba3174685748afe1cc80c7db1d to c4329b1caec5d90d4f8ad9315dbcd6f4a0c93812bce7545a10e7b4fd4fc99710. The existing subset proof already has this exact lower coefficient label as its codomain, so the annotations resolve the reported metavariable without changing the intended proposition.

All **three** complete material definitions are byte-identical: public actualCoefficientCollarEndCorrection and private collarShrinkParameter/nativeCollarShrink. Their full source hashes were independently recomputed and agree with the owner's bindings. No additional fourth material definition is claimed.

## Why the four changes are faithful

1. The line-161 repair explicitly unfolds actualCollaredSquare to the collaredSquare expression already returned by collaredSquare_original. The same upperHalf identity and endpoint are retained.
2. The unused Fact instance is omitted only from private actualLowerCoefficientSubset, exactly as the compiler warning recommends. Its source proposition and inclusion proof do not change, and no public hypothesis is removed.
3. One explicit ContinuousMap.ext step keeps the endpoint-square comparison as a complete target-point equality. The existing slice-congruence theorem then uses the same full transverse path and clock equality; recursive product extensionality no longer changes the goal to only one coordinate.
4. Both coefficientView applications in the iff statement now specify the same actual Low. The original maps, two full chords, endpoint clocks and outgoing-graph inclusion remain unchanged.

The exact defining sources were read and then independently fetched at the executed a349 commit: NativeContinuationEndpointActualSewing 3ed016404a009205b6d248d89b438ae6eec991ce, SignedSquareEndCorrection 8054680ac3ccc76def148b1f6d0243188b4384af and NativeView e84f3ec294998e1c4ac69a5da8da4b9b4391a7a4. Each fetched source matches the reviewed blob. In particular, squareHomotopyEnd is the literal family q ↦ H(q.1, e, q.2), and coefficientView keeps the original map and full endpoints.

The signed end-correction formula, subtraction comparison, all-class injectivity step and finite telescoping retain both endpoint terms and all original full-family readbacks. No conservation/state/image premise, weakened quantifier, replacement payload or new selector was introduced.

This is an independent source-repair review, not executable acceptance. The failed a349 run reached no strict phase. No branch, workflow, proof control, status or expanded inventory was changed by this review.
