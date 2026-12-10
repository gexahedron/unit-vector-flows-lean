# Independent source review: longitudinal cutoff and completed commutator

**PASS for source mathematics and inspected production APIs; no compiler acceptance.**

Reviewer: witness_geometry, independently reviewing root-authored source on 2026-12-10. No source, controller, cache, proof budget, or action status was changed.

## Immutable source

- Commit: 5ccce487cd020038c412a8065340b969158a47c5.
- Path: docs/research/continuation-readout-retention-6e96/longitudinal-cutoff-defect-candidate/JainFirst/Native/StripAnalysis/StripLongitudinalCutoffDefect.lean.
- Git blob: b8cb1ec2941fa1d8134efa278f870acc47cbeccd.
- SHA256: c2c9e8d5dbdd341fe7eb22e7aced584057e94b0db80eb6185ad85b7bca147fb2; 5,771 bytes.
- Two public theorems: norm_longitudinalCutoff_symbol_defect and norm_stripJetOperator_fibreMap_commutator_le. No source-written private helper theorem or local instance.

The complete public source was read and its SHA256 checked. It imports production APIs only.

## Production bindings

The following exact APIs were read at 823065e09d10b0251c770b0f399ce9424fd15f50.

| Owner | Git blob | SHA256 |
| --- | --- | --- |
| StripCutoffSpliceSymbol | d5e1a76f7b17f797997cdff3f8782fdb35b0d7d9 | df6d1dcd21a74772f6f418b333df1197c19a9bde4b5fd2a16c40e25817609cca |
| FibreGaugeConjugacy | 7ffa8a42b2372d495efcbe9492e602979e7ed596 | 7f39ae592c013e0cd18d63efee6700e12091de2e41eafb023975bcd79d99828f |
| FibreCutoff | 20fdc4f305049d2564bed50d756a2e7ef18d4e12 | c28ac610402ff22ec626bb15aefd3e8f0e2080730fcb04c1ce9df997d0b27300 |
| FibrePartition | 9a9726afc4f6907da23f1406ae28c7ed6ba4d4dc | 2e703c532c38369098266698a82af12d9dc7487dc36594fc4f6ff0f04ff5ff21 |
| BlockF2FibreFieldTransport | 3916fd09102fa859c96bc5e5f519f082319a9a7f | 1c3927e701d025527b8e21616ed8c455a6b06fdae729f19739b0bef98541c02c |

The first call uses the exact norm_cutoff_spliceSymbol_commutator_le argument order, including the two actual coefficient CLMs, differentiability of B and χ, the transverse/value blocks, and all three pointwise bounds. Direct import-all of FibreCutoff exposes its original private cutoff_mul_tsupport_subset helper. Direct import-all of FibrePartition exposes sourceMap and targetMap for the same definitional reductions already used by production FibreGaugeConjugacy.

## Localized symbol estimate

At an interior point of U, local ContDiffOn B on U intersect Floer.closedStrip becomes actual differentiability because both U and the closed strip are neighbourhoods of that interior point. No smoothness or boundedness is assumed outside U.

The pure longitudinal identity A(z)(0,v,0)=v reconstructs the complete linear symbol:
A(z)j = js + J jt + K j0,
where J and K are the actual compositions with the transverse and value injections. Additivity on the three exact tuple injections proves this identity; neither the transverse nor value coefficient is dropped.

The production scalar-cutoff product rule consequently yields
Defect(χB) = χ Defect(B) + χ' B value.
The proof bounds its norm by ε+kC using |χ|≤1, |χ'|≤k, the actual B-value bound, and the actual local full-jet defect. Both derivatives of B stay inside stripFibreJetField throughout.

Outside U, the closed support premise puts the point outside tsupport χ. The original product-support inclusion puts it outside tsupport b.toFun. Thus both b.toFun and its full Fréchet derivative vanish there, and the complete three-slot jet lift is zero. The global coefficient defect vanishes, rather than requiring any estimate on B or the coefficient fields outside U. Nonnegativity of ε, k, and C supplies the final bound there.

The proof intersects only finitely many almost-everywhere sets, all for volume restricted to Floer.openStrip. Its global output does not assert boundary differentiability or a uniform pointwise representative identity beyond the stated almost-everywhere conclusion.

## Actual completed operator estimate

The second theorem keeps the same given δ, exponent p, original moving source and target planes, and actual StripFibreMap b. Its sourceMap is the production map on the literal raw weighted completion. The proof uses its established full-jet readback, not only the weak value.

For each actual source x, the target difference equals the full defect CLM applied to x.val almost everywhere. The CLM operator-norm bound gives the pointwise ε times raw-jet norm bound. The production Lp norm inequality then gives ε times the actual source norm, because StripW1p carries the inherited raw-jet Lp norm. This is exactly the claimed completed commutator estimate.

The argument follows the production FibreGaugeConjugacy readback pattern, with the appropriate subtracted-target and norm steps. It requires no source translation, no isometry assertion in a growing weighted space, and no invertibility or equation for a geometric preglue.

## Scope and elaboration status

All substantive hypotheses are explicit theorem binders. The first statement is an analytic localization implication: its local coefficient comparison is an explicit input, to be discharged by a geometric application. It does not claim to construct that comparison. The second statement consumes an actual fibre map, whose own smoothness, bounded full jet and both trace-plane maps are retained in the structure.

No mathematical, domain, sign, support-closure, parameter-retention, or inspected API mismatch was found. The result does not itself construct the central/ordinary maps, identify their actual coefficients, establish a partition, or produce an inverse. A caller must supply those separately.

This review is source-only. It does not claim that either new theorem has elaborated, passed the exhaustive origin/axiom audit, or passed a fresh hosted root check. Future concrete elaboration diagnostics must be resolved without weakening these statements or their controls.
