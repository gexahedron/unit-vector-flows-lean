# Hosted native-core diagnostic at 0aeab4efbbdb3f61ab598cc989504acfd4112c01

This directory preserves the exact small GitHub Actions artifact and complete job log for run 48308542106, attempt 1, job 148321010027. The run failed during the incremental build, before the strict fresh-root and exhaustive-audit stages. It is diagnostic progress, not full action acceptance.

The first compiler diagnostic is NativeProbeContinuity.lean:92:29: unknown identifier `«IP».prod`. The same notation error occurs in the three chart binders; the missing continuousOn_aligned_source_probe_of_native diagnostics follow failed declaration elaboration.

This source also reports NativeParameterPullback.lean:112:59 with an unsolved goal. A later source pin must be assessed separately.

The reviewer independently checked the original ZIP digest against GitHub metadata, the inner evidence archive digest, all 24 manifest-listed file sizes and SHA256 hashes, and the source/run pins in the original manifest. The ZIP contains the original manifest, evidence checksum and evidence tar archive. The archive has 25 members including its identical manifest. No local Lean compiler was invoked by the reviewer.

The manifest retains `complete_fresh_receipts: false` and `full_action_acceptance: false`. Compatible caches preserve dependency progress only. The exact cache keys, compiler diagnostics and evidence limitations are recorded in progress.json. Artifact and log bytes are unchanged; verification.json records the independent archive checks.
