# Selected original HALF20 CentreCovariance failure

The completed producer run `48755010679/1`, job `149880089601`, failed during the owned incremental build. This bounded selection preserves the exact observed namespace errors; it does not claim fresh acceptance.

## Exact original compiler context

Original job lines 910–922, inclusive, after removing only the service timestamp prefix. These selected compiler bytes total 1,253 bytes with SHA256 `230a6e0fb203f324621bc18f3374978c45b2d71984eb015dd5f1c7bd39562961`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:33:35: Unknown constant `JainFirst.Native.Slice.Block.stripClosed_mem_nhds`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:89:17: Unknown identifier `stripFibreJetField`

Note: It is not possible to treat `stripFibreJetField` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:91:50: Unknown identifier `stripFibreJetField`

Note: It is not possible to treat `stripFibreJetField` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:94:17: Unknown identifier `stripFibreJetField`

Note: It is not possible to treat `stripFibreJetField` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:96:22: Unknown identifier `stripFibreJetField`

Note: It is not possible to treat `stripFibreJetField` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

The complete 3,897-byte indexed incremental original was uniquely recovered from job lines 905–925 with SHA256 `f999d240f62fb38161c775b7501c0a86951da1f0f80082d07868bb05a6a7f8a1`; it remains internal. The original build records show AmbientJet (17s), ResidualCovariance (33s), and ReaderCorrectionBound (38s) built successfully before CentreCovariance failed. No fresh-driver, strict-results or audit receipts were collected for this failed consumer. Actual new source repair and fresh validation remain required.
