# Hosted native-core diagnostic at 8eb785856943f7305af853048e46f201f470b0cd

This directory preserves the exact small GitHub Actions artifact and complete job log for run 48309212173, attempt 1, job 148323267233. The run failed during the incremental build, before the strict fresh-root and exhaustive-audit stages. It is diagnostic progress, not full action acceptance.

The first compiler diagnostic is NativeProbeContinuity.lean:92:29: unknown identifier `«IP».prod`. The same notation error occurs in the three chart binders; the missing continuousOn_aligned_source_probe_of_native diagnostics follow failed declaration elaboration.

At this exact source, the log positively reports NativeParameterPullback built in 6.0 seconds at 13:16:10 UTC. Its archived source SHA256 is 9581b08ec663cdc629c9ff186e3e81482ade2c3dc8674d26639d04767dd76408. This is an incremental Lake success. The packet contains no strict fresh module receipt because NativeProbeContinuity stopped the incremental stage.

The reviewer independently checked the original ZIP digest against GitHub metadata, the inner evidence archive digest, all 24 manifest-listed file sizes and SHA256 hashes, and the source/run pins in the original manifest. The ZIP contains the original manifest, evidence checksum and evidence tar archive. The archive has 25 members including its identical manifest. No local Lean compiler was invoked by the reviewer.

The manifest retains `complete_fresh_receipts: false` and `full_action_acceptance: false`. Compatible caches preserve dependency progress only. The exact cache keys, compiler diagnostics and evidence limitations are recorded in progress.json. Artifact and log bytes are unchanged; verification.json records the independent archive checks.
