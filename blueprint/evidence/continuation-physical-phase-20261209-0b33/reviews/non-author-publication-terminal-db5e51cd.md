# Independent final publisher run and result-boundary review

Date: 2026-12-10 UTC. Reviewer: `/root/publisher_final_review`, non-author of the publisher, acceptance packet and generated candidate.

## Verdict

**GO for the terminal-run, immutable-pin and generated-result boundary of candidate `db5e51cd27035be84cdbc7e396844c31b938d180`.** The actual reviewed publisher completed successfully at its exact approved source, and its sole final candidate marker agrees with the independent Git commit and live landing ref. No remaining blocker was found in this review scope.

This is the final review assigned to this reviewer. The complete candidate Merkle/graft review belongs to `/root/archive_binding_review`; metadata and rendered semantics belong to `/root/main_refresh`. Root should combine those independent final reviews and perform the ordinary fresh main/ref check before landing. This report itself moves no ref, merges no PR and does not alter the already accepted evidence payload.

## Actual run and complete log

I independently fetched the terminal run, its attempt-specific jobs collection, complete decoded job log, artifact metadata, generated Git commit and current main/landing/controller refs through the ordinary GitHub connector. The raw fetched run, jobs, log, artifact metadata and commit are saved in the sibling directory `non-author-publication-terminal-db5e51cd/`.

| Item | Observed identity |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Workflow | `.github/workflows/continuation-phase-publish-0b33.yml`, ID 447838170 |
| Run | 48463801118, run number 2, attempt 1, event `push` |
| Source/controller | `3ab619ea4452772dd2714f75f1ae57aff4caaea5` |
| Run result | `completed / success` |
| Sole job | 148870554094, `prepare-reviewed-landing`, `completed / success` |
| Job interval | 2026-12-10 03:24:07--03:28:27 UTC |
| Publisher step | 03:24:40--03:28:24 UTC, `completed / success` |
| Actual candidate | `db5e51cd27035be84cdbc7e396844c31b938d180` |
| Actual candidate tree | `c3f009b2a4f7b6f2e2725c8b76d5e25906c5c714` |
| Sole candidate parent | `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` |

The attempt-specific jobs response has `total_count: 1`, with exactly the displayed job. Every reported step completed successfully, including the publisher, artifact upload and cleanup.

I read the entire 232-line log, not just its status or a tail excerpt. It contains 20,347 UTF-8 bytes, including its original initial U+FEFF, and has SHA256 `b6bdd0e949670949d88dfda0bd7a50ff260a820c7b7dfeb5a7957fc98a5a2a91`. The saved log preserves the fetched contents exactly; no timestamp, BOM, line ending, escape or other text normalization was applied. The connector returns decoded text: this byte count/hash identifies its exact UTF-8 representation, not an independently downloaded binary log archive.

The log records Ubuntu 24.04.5, Git 2.56.1 and CPython 3.12.16; exact controller checkout is visible both in the fetched ref and `git log -1`. Sparse checkout is disabled; LFS and submodule fetching are false. The invoked command is the reviewed `python3 -I -B tools/lean/continuation_phase_publish_0b33.py --work-dir ...`. A single timestamped `PHASE_PRIMARY_PUBLICATION_CANDIDATE` marker appears at 03:28:24.0028932 UTC. I parsed the complete JSON after that marker and compared every relevant pin to the reviewed configuration, proposal, acceptance and independent Git result.

## Independent byte bindings at the executed source

I refetched these full files at exact executed commit `3ab619ea4452772dd2714f75f1ae57aff4caaea5`, encoded their complete returned UTF-8 contents and recomputed SHA256.

| File | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| `tools/lean/continuation_phase_publish_0b33.py` | `a2e7cfe1e4def3b2edbc37ef988adb5cdbd8f994` | 45,683 | `814767f4957cb1771514c2f4940a3c8058baf4a65c2cb34f115660659fd15788` |
| `ci/lean/diagnostics/continuation-phase-publication-0b33.json` | `6f81f66ceefdc4a1096a150f7e7866c1690c5905` | 831 | `9bfa8eefc6e3c6a1322390c335d826dcd16f5dcfc13976d41a6f236de00bedaf` |
| `ci/lean/diagnostics/continuation-phase-publication-proposal-0b33.json` | `40384e77f47e84982b33926f569c591a9e03f877` | 14,787 | `b7d35e0cf244c41c18d260437c009ea8ed660c41ac16ce5991f58ed0281768ec` |
| `.github/workflows/continuation-phase-publish-0b33.yml` | `4179f3c8185c6830d1bfaa7e4951b6c1f05de761` | 1,723 | `7492c3dced9ccfc021604a62440af9912cf73dd1f3e3112bd3a8cb9f1cb6b71d` |

These match the previously independently reviewed repair and activation. The actual workflow has no `continue-on-error` publisher setting; the ordinary shell fails on command error. In the reviewed Python source, `require` raises, and the subprocess wrapper uses `check=True`. The success marker is after the full accepted-packet checks, exact graft/source checks, repaired payload preservation checks, normal blueprint builder, metadata/rendered guards, complete staged-tree scope checks, candidate parent/tree/clean-worktree checks, ordinary nonforce feature push and independent remote main/landing readbacks.

The source therefore makes the observed terminal marker evidence that this actual invocation reached those mandatory operations and guards. The individual builder stdout and Git push output were redirected into the diagnostic artifact. I did not read those separate files; I do not present their contents as independently inspected. The complete Git candidate and the other reviewers' direct candidate checks supply the independent publication-result review.

## Original acceptance and result boundary

The configuration still fixes:

- Main `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`, tree `8ce8403ec581255d161734e697c204a2353dc63b`.
- Evidence commit `79defdbe3fa94fac2141f3ce7a52771c16220145`.
- Dated evidence tree `212b3b924710a44a32c82a0ef226cf79a5e087b5`.
- Original verified-reader script SHA256 `03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559`.
- Acceptance path `blueprint/evidence/continuation-physical-phase-20261209-0b33/acceptance/primary-publication-archive-preservation-d053b6bc-20261210.json`, result `accepted`, SHA256 `cb82e2646e91ac1cff89609d01a328d476d9a2521aae9042616af01f5d42389b`.

I fetched the acceptance packet from the actual generated candidate itself. The complete 20,267 UTF-8 bytes are byte-for-byte equal to the full previously reviewed accepted packet, with Git blob `eb575f8a21e4e495b045b5ac95efcf0df3b7e473` and the stated SHA256. Publication therefore introduces no new acceptance narrative or strengthened machine limits into this packet.

The marker's producer object agrees in every field, independently of JSON key order, with the accepted producer:

| Producer field | Exact value |
|---|---|
| Source commit | `e781f88e356706c1aa09a6e30b2601e0ef811de2` |
| Source tree | `b7c1c42932ac4e74bf2cb0451f228f891ff875f5` |
| Workflow SHA | `e781f88e356706c1aa09a6e30b2601e0ef811de2` |
| Run / attempt / job | 48425272066 / 1 / 148737072694 |
| Original artifact | 16346667288 |
| Original artifact ZIP bytes | 20,889,345 |
| Original artifact digest | `sha256:20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f` |

The action remains `continuation-maps--breaking-phase-slice`. The complete marker has schema `continuation-phase-primary-publication-candidate-0b33/v1` and result `candidate-verified-pending-independent-final-diff-review`. It records the exact reviewed script, activation and proposal hashes, expected landing old head equal to d053, correct landing branch, exact actual candidate commit/tree and exact actual run/attempt. Its `newLeanCompilation`, `updatesMain`, `forcePush`, `rewritesPrimaryPR143` and `mergesPullRequest` are all false.

The marker reports diff-report SHA256 `cc012f3a22404994f1f4c059087890173c7c0ded464b79fe83be60d1ff0ad5e3`. I record that as a value emitted by the executed reviewed source. I have not independently hashed the artifact member `target-only-diff.json`, whose bytes I have not obtained.

The mathematical acceptance stays the complete original same-family conditional deduction: `PaperPhasePredecessor T -> PaperPhaseContract T`, for the same supplied retained T. The sole original equation-continuity prerequisite remains Open, and the e781 concrete transfer/certified-family specialization remains integration-only. The packet keeps its original full-region, weight, endpoints, planes and radius conditions; bare C1 is not treated as supplying the full-fibre physical readout law.

This successful publication is no new Lean compilation, compiler installation/replay, omitted dependency binary rehash, whole-current-main build, separate fresh primary Audit receipt, unconditional phase theorem or full Jain-conjecture acceptance. Original machine pending/false mathematical-acceptance fields remain historical; the already accepted independent reviews provide the separate bounded mathematical acceptance. The exact historical gzip remains opaque preserved history under the one-file pin; the successful publisher does not extract or execute it.

## Uploaded artifact: observed metadata and explicit inspection limit

GitHub's artifact listing and the complete upload log agree:

| Field | Observed value |
|---|---|
| Artifact ID | 16363550551 |
| Name | `continuation-phase-primary-publication-0b33-48463801118-1` |
| ZIP size | 9,678,251 bytes |
| Digest | `sha256:245f624951a14bd0bfd765cec5bd85fb124f54fa8d450b583c269da3f8f78575` |
| Upload count reported by action | 19 files |
| Created | 2026-12-10 03:28:25 UTC |
| Expires | 2027-01-09 03:28:24 UTC |
| Listing at read time | One artifact, `expired: false`, same run/source/controller branch |

I did not download, unzip, enumerate or read any member of this publication artifact. The reported digest and size are independently corroborated metadata from the log/API, not an independently recomputed ZIP digest or evidence that I read its contents. In particular, this review does not claim to have inspected artifact copies of `candidate.json`, `target-only-diff.json`, `blueprint-build.log`, `publication.patch`, `commit.log` or `push.log`. The saved `candidate-marker.json` in this review is my parsed serialization of the public terminal marker, not an extracted artifact member.

This limit does not conceal a needed proof or artifact-acceptance gap: the original producer artifact and complete audit were already independently accepted before activation. The publication review uses the complete live job log, the exact source/control flow and actual Git candidate, together with the two separately assigned direct candidate reviews.

## Live boundary observations

At this final review's independent read:

- Main was still `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`.
- `codex/continuation-phase-reviewed-landing-0b33` pointed to exactly `db5e51cd27035be84cdbc7e396844c31b938d180`.
- `codex/publish-continuation-physical-phase-0b33` remained exactly `3ab619ea4452772dd2714f75f1ae57aff4caaea5`.
- Peer PR134 remained open, draft and unmerged at `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
- Original PR143 remained open, draft and unmerged at its observed head `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae`. This last observation is not a claim that PR143's branch head equals the older pinned primary22ae source.

These are point-in-time observations, not future locks. The immutable candidate has one parent only, the accepted d053 main, and its Git commit message is `Publish reviewed continuation physical phase as Conditional`. GitHub reports the bot commit unsigned; the approval here is tied to its exact Git identity, reviewed content and action evidence, not to a signature claim.

## Preserved retrieval identities

The sibling files preserve exactly the UTF-8 text returned by the connector. GitHub JSON formatting is retained as fetched, rather than canonicalized. SHA256 identifies those saved retrieval representations.

| Saved file | Bytes | SHA256 |
|---|---:|---|
| `run.json` | 14025 | `b007ac3cff303baf5f306b06269f1b5b791bbfcc912defa38eb13e514cca427e` |
| `jobs.json` | 2471 | `ed9f34daaa043b0c7eaa3462f71fbc6be9c4119c3c5462ef74baa6a31343e3ef` |
| `job.log` | 20347 | `b6bdd0e949670949d88dfda0bd7a50ff260a820c7b7dfeb5a7957fc98a5a2a91` |
| `artifacts.json` | 826 | `a4844f0411144295ec78a9e2164f1ba7e89c352bafe3eb0b34a8656425d6079f` |
| `candidate-commit.json` | 1299 | `7ce88f5cc4b56be4966fec2e7bda01ab5a1184deca17cff980110562aad730b0` |

Primary live sources: [actual run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48463801118), [actual job](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48463801118/job/148870554094), [generated candidate](https://github.com/gexahedron/unit-vector-flows-lean/commit/db5e51cd27035be84cdbc7e396844c31b938d180), [executed publisher](https://github.com/gexahedron/unit-vector-flows-lean/blob/3ab619ea4452772dd2714f75f1ae57aff4caaea5/tools/lean/continuation_phase_publish_0b33.py), and [publication artifact metadata/download entry](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48463801118/artifacts/16363550551).

No new proof, source repair, test, runtime rerun or ref mutation was performed for this terminal review. The successful actual publisher is the runtime evidence; final landing remains root's separately coordinated action.
