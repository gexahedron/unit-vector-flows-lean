# Complete original verifier output recovery

The original successful verifier run 48450063674, attempt 1, job 148823697410, source b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8 was preserved without another verifier or Lean run. The separate collector run 48456386643, job 148845416192 completed successfully.

The complete unchanged 31,253,232-byte original job log is preserved under `../../hosted-verifier-log-48450063674-20261210/` as 477 canonical ASCII base64 segments. Its manifest binds every encoded and decoded byte/hash/Git blob and the full concatenation. No BOM, newline or payload bytes are removed. The reviewed BOM-aware helper in the parent artifact-verification directory recognizes at most one BOM only before a valid timestamp; all original stream and identity checks remain intact.

`complete-stream-recovery.json` binds all ten complete original streams, their names, byte lengths and SHA256 hashes. The full stream bodies remain losslessly recoverable from the complete original job log; the small original plan, summary and audit summary are additionally exposed here. `original-verifier-report.json` is the exact original report JSON payload plus LF, with mathematical-review-pending and full-action-false fields unchanged. Original artifact checks and human mathematical acceptance remain separate.

The original verifier rehashed the original ZIP, inner tar and all 302 included files, checked 35 fresh receipts and 210 owned output companions, and reconstructed the 3,191-module source graph. Saved stable dependency-input records were checked as records. Omitted dependency binary payloads and a newly installed compiler were not rehashed. Recovery does not enlarge these guarantees.
