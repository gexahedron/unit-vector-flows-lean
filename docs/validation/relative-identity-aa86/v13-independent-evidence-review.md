# Independent V13 compiler-evidence review

## Result and acceptance boundary

V13 is authenticated incremental feedback at proof commit `688b8046af161c69431035ddbeb714a6d1b4ec11`. All 64 permitted dependency targets and the complete non-owned import boundary passed. Thirteen implementation roots passed the unchanged common warnings-as-errors incremental checks. `SelectedIdentityAdoption` failed only on unused/unreachable tactic warnings, and `NativeRelativeContinuationSectionMovingSelectedAttachment` remained blocked.

The full fresh build, Audit, and runtime evidence verifier did not run. This review does not accept the original identity-face action, which remains Open.

The complete failing log contains no earlier density, profile, kernel, or type errors. That is progress recorded by the actual log; it does not convert the failed `--wfail` result into a successful root.

## Immutable source and producer

| Item | Exact identity |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean`; repository and head-repository ID `1477884363` |
| Proof commit | `688b8046af161c69431035ddbeb714a6d1b4ec11` |
| Proof tree | `701d21935c826c0f83afa5de02ed13b4d064b6ab` |
| Proof parent | `2c4efc30e1ae9765bc23910c353b79ac030068a8` |
| Helper commit | `3937973b0c96f7d52753c26ce740909a69be9288` |
| Helper tree | `44f82556751c4f3a1a9474b76a21e93574cf3e95` |
| Helper parent | `598cf3b8d506dd5650deeb7a915e4310aa7c6e15` |
| Run | `48519803543`, attempt `1`, run number `13`, push event |
| Job | `149059260925`, `bounded-check` |
| Final run and job conclusion | `failure` |
| Workflow | `.github/workflows/identity-cache-export-aa863.yml` |
| Control blob | `5d612f5b53df3cc1842d5d390635a310623f5056` |
| Control SHA256 | `4aa6ef35d0a54a9aa2126614bd63b719764dbf8d2429f933fb72077117dc1ed0` |
| Tested inventory SHA256 | `5723f71d1484b211277cb4370a2ceaa79dd496926f28e0609f2cd67934084975` |

I independently fetched the final live run, job, artifact records and decoded producer-job log through GitHub. Their repository, helper, branch, workflow and attempt bindings agree with the reviewed immutable producer.

The preserved pre-launch review independently rehashed all 90 guarded inputs and all 80 direct-import lists from the exact published proof tree. The actual diagnostic guard's 80 Git-blob and SHA256 records match that saved binding. Its four verifier-input records, five configuration hashes, compiler identity, requested roots and requested Audit match the exact reviewed control. Inputs remained stable.

The declared scope stays 64 dependency targets, 80 source records, 15 implementation origins, 81 public heads, 11 expanded definitions and 16 intended fresh roots including Audit. These counts are the required scope; no Audit has accepted those declarations in this run.

## Complete original-archive authentication

| Artifact | ZIP bytes | SHA256 |
|---|---:|---|
| Diagnostic `16392686656` | 4,978,042 | `cfcf31936719bb3055baf676ce1f519ea5c31e8103012973639b5d5c7193d39c` |
| Status `16392472317` | 16,801 | `1b8100331c6283e25d257943b533e662cf3582a8e03e19c63a17e3822a754393` |

I independently read both original ZIPs completely after comparing their exact lengths and SHA256 digests with live GitHub metadata. Every member was decompressed and CRC-checked, with SHA256/byte comparisons against the recovered bodies. Duplicate paths, absolute paths, traversal components, backslash paths, and symlink entries were rejected.

The diagnostic archive has 182 members and 15,450,817 expanded bytes. The status archive has three members and 105,410 expanded bytes. Their guard bodies are byte-identical, SHA256:

`ff1df6dea0392b7468ea24d64b8e08d3f59e4f575632cba6ffd7bbaed810d98c`.

The large diagnostic donor map was also fully read: 15,203,980 bytes, SHA256 `d45855dbb2eded4ffb13aa9c13b9cc0195e5bbffd09e84624e9570025ef825a7`, with 102,115 entries from source `2c4efc30e1ae9765bc23910c353b79ac030068a8`. It is the incoming V12 donor map, distinct from the newly packed V13 checkpoint.

The full decoded producer-job log is 126,475 bytes, SHA256 `1a79fc41aafe7ae93afcc875151b9fc119f26a8a30864719cb30581a780b4e56`. My separately fetched GitHub text and the complete local file match that digest.

The executor disconnected after the early diagnostic review and later returned. I then completed the final status-archive review directly from the surviving original files. A separately authorized read-only reader was launched during the outage; its future result is not needed to support the direct archive checks recorded here, and it grants no compiler acceptance.

## Required body and receipt reconciliation

All 177 guard-required probe, plan, build-log and common-receipt bodies were resolved and hashed. The 25 attempted common runs consist of 11 dependency stages and 14 owned roots.

For every attempted run:

- the standalone plan equals the summary's embedded plan;
- the exact source commit, roots, per-root source hashes, compiler/configuration identity and process exit code agree with the outer guard;
- the complete common incremental log is present inside the corresponding outer build log;
- the command retains `--wfail` and does not use `--fresh`;
- the common summary's acceptance remains `none`.

All 27 import probes are accounted for: 26 passed and the final consumer's import probe was blocked. The 11 stage boundaries and complete non-owned boundary all passed. No outside cold dependency was added.

The exact owned result is 13 passed, one failed and one blocked. The guard explicitly records full fresh as not run, with acceptance `incremental-feedback-only-full-action-unchecked`. No strict Audit or runtime-verifier output is present.

## Exact remaining diagnostic

The complete log `proof-evidence/logs/owned-14-SelectedIdentityAdoption-build.log` is 3,383 bytes, SHA256:

`6faacf81affaefaa2ef6853c7ee589e37c2a093042defcaffb5bed25a0378588`.

There are three linter warnings at two locations in the incoming-profile equality:

- line 374, column 84: the `<;>` combinator is unused;
- line 374, column 88: `ring` is never executed, reported by the unused-tactic and unreachable-tactic linters.

The build fails because the unchanged warnings-as-errors gate rejects them. The complete log has no density-function, profile-packet, strip-registration, frame-index, kernel, or type error.

The separately reviewed candidate removes only the nine-byte suffix ` <;> ring`; all other source bytes remain identical. Its later compilation is a separate obligation. This evidence review does not claim success for that changed file, the blocked final consumer, or the full action.

## New native progress: metadata and limits

The final status records successful packing by the unchanged common writer despite the failed compiler job.

| Layer | Exact value |
|---|---|
| New native artifact | `16393021580` |
| Outer ZIP bytes | 3,644,868,162 |
| Outer SHA256 from live artifact metadata | `b37e7363293ba0f0ca36a4dfe5e0b1ab1430826fb8a1df9b598f11ec041ac183` |
| Inner checkpoint bytes | 3,644,867,804 |
| Inner SHA256 from authenticated status | `90f24c8db5f44b5382fee1b7188d494207fda1e111bbcb0a8130f3b08cf01ed0` |
| Reported file count | 102,123 |
| Checkpoint source | `688b8046af161c69431035ddbeb714a6d1b4ec11` |

The native archive itself was not downloaded, restored, decompressed or independently byte-authenticated locally. Its outer digest is live metadata; its inner digest, source and count are authenticated producer status. A future receiver would still need the complete original archive and unchanged admission checks.

The next helper deliberately retains the already independently authenticated V12 donor rather than this new V13 archive. That decision does not weaken the required checks: all 13 successful implementation roots and all dependency bytes are unchanged, while the warning-producing selected module changes again and must be compiled.

No source, compiler option, common controller, cache-admission rule or blueprint status was changed by this review. Full fresh compilation, actual Audit/type/body/recursive-axiom reconciliation, runtime verification and original same-packet contract review remain outstanding.
