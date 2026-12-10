# Reviewed hosted artifact receiver: source checkpoint

**Action Open; proof acceptance pending.** This checkpoint preserves the independently reviewed receiver sources. It does not execute a receiver, start another Lean build, promote a blueprint node, or merge the proof PR.

## Source identities

| File | SHA256 | Bytes |
| --- | --- | ---: |
| `tools/lean/receive_native_b376_report_v1.py` | `1ff5810b8c3e2e7c682bc7b56d6f9daa48b8ac48dbb97fd1cf8ffaa40a8487b2` | 41680 |
| `tools/lean/download_b376_artifact_inputs_v1.py` | `af724e0f1e9ffbc3c74919df7f07d1cd3d237af6f250d0d708c4f1acfd970d95` | 6231 |
| `hosted-artifact-review-workflow-template.yml` | `37c38e47cfda585daf192ca70e2e1217e6d360a470d81ee119297a8d70a3481c` | 3751 |

The workflow template is documentation, outside `.github/workflows`. Its artifact ID and digest are deliberately unresolved. It must be finalized from the authenticated completed producer and reviewed before publication to the temporary `codex/jain-b376-artifact-review` branch.

The independent source review is preserved as `hosted-receiver-source-review.json`. It binds all three exact sources and clears their source/schema compatibility for the described report-only route. This is source clearance, not evidence from an executed Python process or a completed Lean audit.

## Exact producer and scope

- Proof commit: `863f809080d7226119f55e3000227c1b39029333`.
- Producer workflow/event commit: `7139dd04e388897cac694b6640a7899404e10d1f`.
- Producer run/attempt/job: `48429366222` / `1` / `148751502636`.
- Original artifact: obtain the exact completed producer's `lean-checkpoint-1` ID, provider digest, byte size and expiration; none is invented here.
- The mandatory downloader performs only fixed-repository authenticated GETs, with bounded outputs. The review step receives no GitHub token.
- The receiver verifies the complete original ZIP, complete decoded tar inventory, current-source bindings, four fresh roots and their 24 output companions, fresh import provenance, every actual origin declaration and recursive axiom row, all 34 public heads and nine full definition bodies.
- The receiver emits complete public mathematical rows and provenance through numbered SHA256-bound frames. It emits no binary bodies or raw process/environment/resource records.

All rows must be retained without truncation, and exact JSON number tokens must be preserved when processing Lean's potentially wide integer fingerprints. Missing, altered, masked or truncated frames remain incomplete evidence.

The authenticated original artifact can support the independent mathematical review without a second copy of every binary in Git. Its digest and expiration must be recorded; a durable readable report is not a durable binary checkpoint. Original-contract review, complete observed type/body review, final latest-main compatibility, normal frozen-layout blueprint generation and independent integration review remain separate gates.

The previous inaccessible verifier draft and historical raw archives remain separate from this route. This checkpoint does not publish those archives or change their pending disclosure boundary.
