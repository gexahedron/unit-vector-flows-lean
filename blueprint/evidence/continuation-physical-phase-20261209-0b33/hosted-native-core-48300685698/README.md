# Hosted native-core attempt 48300685698 / 1

This packet preserves the exact failed native-core run at source `8d97f174ae83909a0a607e1d7e922d0c77c52904`, job `148291843708`.

The first actual compiler diagnostic was SourceProbes.lean:118:37 at 12:25:15 UTC: an ambiguous norm_nonneg argument, where the expected norm was the operator norm of the continuous linear map underlying g.symm. The second was NativeContract.lean:35:51 at 12:32:33 UTC: infinity notation resolved to ENNReal rather than the ContDiff order.

These are the two failed targets reported by Lake. They match the separately recorded later source repairs at6d808516 ande4cc367a. This evidence remains pinned to the older source and does not validate those later repairs.

The incremental build failed before the strict fresh-root/audit stage. The original manifest reports complete_fresh_receipts=false and full_action_acceptance=false. Incremental successful targets and saved caches are dependency progress.

## Preserved originals

- artifact.zip is the exact 58,303-byte GitHub artifact ZIP, ID16286317880.
- artifact-manifest.json is the unchanged original manifest from that ZIP.
- job-148291843708.log is the complete decoded GitHub job log.
- verification.json records independent ZIP, inner archive and every manifest-file hash check.
- progress.json records source/run/job attribution and the actual diagnostics.

ZIP SHA256: `72cc12ed6d560e03154f57530e1495b6a721bee8e36d0259133ea77aae362f25`.

Inner evidence.tar.gz SHA256: `6351e0c5d28d4ec72ea91ab110281405116052da37ece87fe045ae53926849de`.

The ZIP and inner archive hashes matched. All24 original manifest files and all25 tar members were checked; the complete unpacked packet is210,089bytes. No inherited dependency cache body is included.

The job successfully saved a2,007,925,011-byte compatible cache under:

`phase-0b33-46bc52e7df9951794fac271d46a5013a-native-core-8d97f174ae83909a0a607e1d7e922d0c77c52904-1`

This preserves useful work for subsequent exact-source runs. It is not a proof acceptance claim.
