# Owner correction: two c14b unused-simp diagnostics

Executed commit: c14b5cb88e66a8e716a5aa59026f47dcf411003c; tree 7fdedeeccb2d5945eeb2a200e8d7b542621460a7.
Run 48645043693, job 149504702842, push attempt 1.
Complete diagnostic packet:1175c33e24dbd0ca8ebf46e0391a39e07c17dac1.
Complete raw SHA-256:3fb722c284a820716ed930e490aa63d343b46e9afbc59006c9ad253d526f8e85.

The exact complete blocks report only an unused Complex.neg_im simp argument in OriginalMixedWideOccupiedLimit at270:17 and OriginalMixedClearanceProbeLimit at150:17. The mathematical elaboration reached those linter warnings; this is not a strict fresh audit or whole-batch acceptance. No linter is disabled.

| Path under JainFirst/Unconditional/ContinuationLevelClass | Executed blob | Corrected blob |
|---|---|---|
| OriginalMixedWideOccupiedLimit.lean |906e10043aabe8e384bc2f5ce6a9972d37d01421|1036c62ee9b329c3d718d5e399cda5dc70a0ed76|
| OriginalMixedClearanceProbeLimit.lean |8a9e2049f7ab5ba69deb2ba883a68498696e3c77|be42616d50046ed3bd314f547e6eb2fae4fe0ab0|

Each new source is exactly the old source with Complex.neg_im removed from that single upper-edge simp list, as suggested by the compiler. All public statement, guard, map, witness, clock and remaining proof bytes are unchanged.

The identical copied proof in the isolated root draft is corrected separately: OriginalMixedRootClearanceProbeLimit69c4daac6e0a1670356a06323d57ff129a41e19d→8ff410b9926fc31fe3fad1987551682ff7c7ad2e. Again the sole deletion is Complex.neg_im at that upper-edge simp list, with all public propositions and guards unchanged. This is propagation of a demonstrated warning, not a claim that the isolated root file has compiled. It changes no active24 owner or inventory.

All replacements await the same strict compilation and source-bound fresh checks.
