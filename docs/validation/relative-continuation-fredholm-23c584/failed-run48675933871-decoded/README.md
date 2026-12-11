# Completed failed producer 48675933871: complete decoded output

Recipe `5d8eeacd62cc940e16a534473b4839e3c1d3eec2`, proof `1c566db1343f5259ceed9ced0279dd3fc16955f5`, attempt1/job149613830563, completed with failure. The full single-fetch decoded job output and complete actual incremental-command output are retained here without diagnostic clipping.

The incremental build compiled Compact (9.0s) and MovingAttachment (187s), then failed on CompactSelected, MovingRegularAttachment, MovingAudit, and CompactAudit. There are four source errors, one source warning, two audit-process exits250, and the final build failure. The fresh driver was not reached. Every compiler body, including the full unsolved goal, is preserved. CURRENT_DIAGNOSTIC echoes are excluded from the compiler inventory.

MovingAudit reported an interpreter memory exception before emitting any audit records. CompactAudit emitted604 complete axiom rows and15 origin rows, then a partial stdout JSON record and a stack overflow. Those outputs are partial diagnostics only; no required-type, origin, axiom or mathematical acceptance is inferred from them.

The exact actual plan JSON printed in the completed log matches the preflight prediction when serialized with the pinned writer. Its original ZIP member and the source-identity member have not been independently read. The environment was unavailable, so the small diagnostic ZIP was not decoded or rehashed and the original incremental-file checksum has not been compared. The normalized output is deliberately named `incremental-from-decoded-job.log`; no raw original-log equality is claimed.

The exact final provider artifact and unique real standard-pack receipt are bound in `authenticated-next-baseline.json`. This is failed-build dependency progress only. The next producer must authenticate the full checkpoint through the unchanged standard restorer; no local4GB replay occurred here.

All requests for this failed producer remain disabled. The action remains Open and no PR head or blueprint status is changed by this evidence checkpoint.
