# Failed e627 producer: authenticated provider metadata

The exact producer `e627232d6c13abebf4d5d03aef6feb030b3bc585`, proof parent `898a8225f4e8de89e8f091da928815b45788493f`, completed with failure in run `48684330548`, attempt 1, job `149643021473`. Its combined build/fresh step failed at 01:07:40 UTC on December 11, 2026. Preservation, standard checkpoint packaging, and upload succeeded; the job completed at 01:12:50 UTC.

These records retain the provider's final run, exact attempt membership, and artifact metadata. `run.json` and `attempt-jobs.json` preserve the complete JSON bodies returned by the provider fetch. `artifacts.json` serializes the complete structured artifact-list result returned by the connector. Their hashes are recorded in `provider-review.json`.

The one completed decoded-job-log request returned `Transport closed` with no structured log body. It was not repeated. The workstation was unavailable; neither the tiny diagnostic ZIP nor the full checkpoint was downloaded or independently rehashed here. The advertised outer artifact digest is provider metadata, not a claim of local byte replay. The unique inner pack SHA256, size and file count remain null pending readback.

No compiler error body, module result, fresh-phase result, or audit acceptance is inferred from that transport failure. The current provider-bound request at `eba3f3d821d639b0cd08df87fd854c07185eca6f` remains disabled and cannot be activated for this failed run. The existing reviewed fixed-job diagnostic reader will be repinned separately for bounded read-only recovery. No new proof producer, source change, cache restoration, PR advance, or action promotion is performed by this evidence commit.
