# Non-author pre-execution review: successful e781 producer and exact verifier launch pins

Date: 2026-12-09 UTC. Reviewer: `/root/final_contract_review`, non-author of the Lean implementation, producer packer, verifier and launch pins.

## Verdict

**Pre-execution GO for exact candidate `352097b3d78fafa2325ce5b944ad74ac41690410`.** Its only change to the independently reviewed verifier helper is the exact producer-pins file reproduced below. Independent GitHub reads establish the successful original run/job identity, artifact metadata, complete job-log hash and unchanged producer/verifier controls. No concrete source or pin mismatch was found.

This permits the already-authorized, read-only hosted verifier to retrieve and inspect the original phase artifact. It is not archive-integrity acceptance or mathematical acceptance. No raw archive was downloaded or published by this reviewer, and no compiler, archived program, proof, gate, main or active ref was changed. The reviewer evaluated only the previously reviewed data-only UTF-8/SHA256 helper to hash retrieved text and validate the pin JSON.

## Exact launch composition and code

| Item | Immutable identity |
| --- | --- |
| Launch candidate | `352097b3d78fafa2325ce5b944ad74ac41690410` |
| Launch tree | `11bc9e9890a77397cf983437b3194c39b86f2397` |
| Sole parent, reviewed verifier helper | `458fa3e79a0b681196bc48ed058df600e952ceed` |
| Pins blob | `124f3f6280cccbfec2d1cc0167f080ac676de5a8` |
| Pins UTF-8 bytes | 598 |
| Pins SHA256 | `604b2fd7625a0d29d4e90c45a916e8a2a3091963320c5e70a6f76e83b09d2e9d` |
| Verifier script blob | `42b27a3d0c31becea369afaa6bc6ecf82f6dc08d` |
| Verifier script SHA256 | `dd99344196adeabf827094f6520b4be2738eed1f38f2c75ed36dfa569ada1eba` |
| Verifier workflow blob | `57efdcfb03e2c69720e68847ee9495e54aed2d9e` |
| Verifier workflow SHA256 | `6e06d3a3e274649d91bf0c0c4de60ab5fe9e496baf462a04c6155b98c0e7264c` |

I independently fetched the candidate Git object, endpoint comparison and pin file. The comparison contains exactly one commit and one added file, with 14 added lines and no deletions:

`blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/pins.json`.

Its sole parent is the reviewed helper, so all verifier and workflow bytes are preserved. I also fetched the reviewed script/workflow themselves and reproduced both SHA256 hashes. The prior complete source review remains [non-author-artifact-verifier-458fa3e7.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/4ac5acb8b77bce00b32c577e79d44a5b414ff105/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/non-author-artifact-verifier-458fa3e7.md), blob `f82d91859275cce28ff9b778007cd94df48a6c3b`.

The unchanged workflow is restricted to repository `gexahedron/unit-vector-flows-lean` and execution branch `codex/continuation-phase-artifact-verify-0b33`, with only contents-read/actions-read permissions, sparse checkout, no persisted checkout credentials, and the reviewed 25-minute TERM/20-second kill bound inside the 30-minute step. The script retains genuine separate producer/verifier identities and does not execute archived code or fabricate a CI environment.

## Exact approved pins

The strict parser found exactly the reviewed 12 keys, no duplicate keys and no additional fields. Every value matches the independently checked metadata or original producer log:

```json
{
  "schema": "continuation-phase-artifact-verification-pins-0b33/v1",
  "run_id": 48425272066,
  "run_attempt": 1,
  "job_id": 148737072694,
  "source_commit": "e781f88e356706c1aa09a6e30b2601e0ef811de2",
  "source_tree": "b7c1c42932ac4e74bf2cb0451f228f891ff875f5",
  "workflow_sha": "e781f88e356706c1aa09a6e30b2601e0ef811de2",
  "event": "push",
  "artifact_id": 16346667288,
  "artifact_zip_bytes": 20889345,
  "artifact_zip_sha256": "20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f",
  "evidence_tar_sha256": "26a516e841070e41f35a65ea83431af4356d2722f8b09020a5fc73124505dffc"
}
```

The producer's push event uses its source commit as workflow SHA. The fetched source commit has tree `b7c1c42932ac4e74bf2cb0451f228f891ff875f5`.

## Actual successful producer identity

I independently fetched run `48425272066` and the full attempt-specific jobs response at `/actions/runs/48425272066/attempts/1/jobs`. It contains exactly the expected job:

| Field | Observed value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Run / attempt | `48425272066` / `1` |
| Event | `push` |
| Source | `e781f88e356706c1aa09a6e30b2601e0ef811de2` |
| Branch | `codex/continuation-phase-equation-integration-0b33` |
| Workflow ID | `446940646` |
| Workflow path | `.github/workflows/continuation-equation-phase-integration-check-0b33.yml` |
| Job ID / name | `148737072694` / `fresh-integration-roots` |
| Run and job conclusion | completed / success |
| Job interval | 2026-12-09 22:56:07–23:28:18 UTC |

All six acceptance-relevant workflow steps required by the reviewed verifier succeeded: infrastructure check, complete integration planning, locked-package restoration, incremental plus fresh roots, evidence packaging, and artifact upload.

The complete original job log was fetched independently. Its **2,439,092 UTF-8 bytes**, including the original leading byte-order marker, hash to:

`444eec402bba39f5ecde89a07081df640a20f3cc5dcd2eab24f469ba433888f3`.

The unique final pack record reports `strict-roots-passed-review-required`, `complete_fresh_receipts: true`, `audit_inventory_corroborated: true`, source e781, and the exact inner archive length/hash below. These are original producer observations, not a substituted successful environment.

## Artifact identity and remaining archive work

GitHub's run-artifact metadata identifies the unexpired artifact `16346667288`, named `continuation-equation-phase-integration-0b33-48425272066-1`, attached to the exact run and source. The metadata and original upload log agree on **20,889,345 ZIP bytes** and:

`20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f`.

The original pack log records **20,818,715 inner tar.gz bytes** and:

`26a516e841070e41f35a65ea83431af4356d2722f8b09020a5fc73124505dffc`.

The ZIP digest is independently corroborated metadata, and the inner digest is independently read producer output. **This reviewer has not yet downloaded and rehashed those archive bytes.** That is the specific next action of the reviewed verifier, followed by manifest/file hashing, source reconciliation, all 35 fresh receipts and 210 output companions, complete audit/transcript validation and separate source-graph reconstruction. Its report must continue to state that compiler binaries and omitted dependency payloads are not independently rehashed there.

## Unchanged producer controls

I fetched the controls at the exact successful producer. They match the reviewed immutable objects:

| Control | Blob |
| --- | --- |
| Integration workflow | `29bc3358050a1c5615e30d6a50436b9c8bb1491a` |
| Integration packer | `933328559d65a81a6dbadcfe1ccdbb555d1f8d41` |
| Common `ci.py` | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| Common `lean_gate.py` | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |
| Both exact contribution copies | `30022393c48d78513113ae08afbc717bb44a8075` |
| `EquationIntegrationAudit.lean` | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |
| Source inventory | `033f844b2d64f5a3bc7d5488bf4fce7ac687d955` |
| `lake-manifest.json` | `91cb985e775b02a98ea5f72c4c696893702c6e03` |
| `lakefile.toml` | `8ca984471b85e5b56644f7aa12d55f988beb7f58` |
| `lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |

Both contribution copies are byte-identical and contain exactly 34 implementation owners plus the exhaustive integration audit. Common gate and all three configuration SHA256 hashes reproduce the verifier's fixed values. The producer retains one worker, M10000, `--fresh`, the reviewed timeout cleanup and full audit; this is not the unused partial analytic lane.

## Refreshed prerequisite and acceptance boundary

The fresh main ref read is still `3743428f6731f92240cbec759b8eb67904d9543e`; its AGENTS blob remains `e3eea0585ed8d7980872d63438d6e1a58bc98fac`.

I refreshed PR #134. It remains **open, draft and unmerged** at `ce64be11f681e2d7f4a14d503af8c8fc723df174`. Its body, updated 2026-12-09 22:45:35 UTC, still explicitly records its own blocked original raw-archive publication and Open action. No peer prerequisite acceptance changed during this check. This verifier reads the phase producer's separate artifact and does not publish or bypass the blocked peer archive.

Successful verifier execution will establish only the report's stated integrity/provenance findings. Complete lossless stream recovery, independent actual type/body/origin/axiom and original-paper review, final current-main source binding and mathematical acceptance remain required. The original phase action remains Open while its sole equation-continuity prerequisite remains Open. Refresh the peer state again at eventual acceptance/landing; this current boundary is not a permanent exclusion if the peer later completes its normal process.
