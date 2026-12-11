# Uniform5 original terminal failure — bounded selected contexts

Status: genuine incremental source-build failure. This record supplies exact selected diagnostics for a minimal source investigation; no fresh package acceptance is asserted.

- Proof: `37662c20db10dae9bd7d7741f9b24adfcc25dc7c`; producer: `1bbac1d3e847966a9073a2a3f1317cb9c102c776`.
- Original run `48792952931`, attempt `1`, job `150010541090`.
- Complete original job: 179396 bytes / SHA256 `857bcf9f8bd8fd5a9d41191e719317fb442f77f6e5922164a6ac8ffe9a6d2d8f`.
- Exact indexed incremental: 2847 bytes / SHA256 `51497a12b8e2519bbdd469a79259656b916fa62343dc1ad97a5daca326c00ca0`, original job lines 969–980.
- Recovery removes only original Actions timestamps and preserves all remaining bytes and the final newline. The full internal incremental record matches the original printed index.

## Observed upstream owned-module build lines

Original job lines 969–970; 172 bytes / SHA256 `9ce4150c429ac9a56bb2006fac40fa4ca43e471223a787ea97a844704edca3a1`.

```text
✔ [22130/22177] Built JainFirst.Analysis.CompactRightInverseBound (10s)
✔ [22643/22647] Built JainFirst.Native.StripAnalysis.StripDirectionalUniformRightInverse (9.3s)
```

## Only source diagnostic: unchanged heartbeat-limit timeout

Original job lines 973–977; 344 bytes / SHA256 `c81269bbdc753fe3171a8432436f5fd132ac1c49f15b0c2960e1c4add5fb7f77`.

```text
error: JainFirst/Pairwise/NativeSelectedMovingEndpointUniformRightInverse.lean:70:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

The missing Norm-instance diagnostic seen in Uniform4 is absent in this run. The only source diagnostic is the displayed deterministic `whnf` timeout at line70 of the same public theorem. Its precise cause and any faithful next source repair remain to be investigated. The compiler's generic limit-setting note is preserved as original text, not adopted as a proposed budget increase. All budgets remain unchanged.

The upstream build lines are observed incremental progress only, not fresh-owned-root or package acceptance. All nine original copied source/configuration/manifest/parser records match the exact current public proof. Build/fresh step14 failed; collection/upload and preservation/package/upload15–19 succeeded. The long runner command and generic build-failed footer remain internal. No other source error or warning is omitted, and no failed receipt checker was invoked.
