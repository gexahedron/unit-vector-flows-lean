# Continuation injectivity execution-host recovery

The local execution host was replaced while the first retry of `RetainedFamilies` was being resumed. The original repository, private compiler state, shared compiler slot, and donor/runtime files were absent on the replacement host. No retry result was observed.

The already published source checkpoint and checkpoint-2 artifact remain the durable baseline. Ten owned roots had produced successful strict diagnostic receipts before the reset, but the newer local output bytes were not published. The checkpoint-4 archive completed locally; its bytes were lost before upload. Its recorded checksum is a historical observation, not newly verifiable compiler evidence.

`host-reset-observation.json` preserves the immediate read-only filesystem and process observation. `recovery-boundary.json` records the parent’s later confirmation that checkpoint-4 was not uploaded. `donor-availability.json` independently checks the live GitHub metadata for the exact original donor run, attempt, source, artifact size, digest, and expiration. No multi-gigabyte archive was downloaded by this verification.

The hosted recovery must authenticate the donor archive and runtime, check the closed source dependency graph, compile only the explicitly missing prerequisites, and re-elaborate all thirteen owned roots through the unchanged common strict gate. Fresh compiler evidence and the exhaustive independent mathematical audit remain required before acceptance.
