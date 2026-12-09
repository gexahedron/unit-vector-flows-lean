# Independent bounded review of the workflow timeout lifecycle repair

Date: 2026-12-09  
Reviewer: non-author `/root/final_contract_review`  
Action: `continuation-maps--breaking-phase-slice`  
Repository: `gexahedron/unit-vector-flows-lean`

## Verdict

**GO for the bounded workflow lifecycle repair.** The exact workflow edits preserve the existing proof gates and introduce an earlier graceful termination opportunity for the actual common driver. I found no unreported active-code change, source/audit change, gate weakening, security change, or false success conversion.

This is source and saved-evidence review. I did not run the experiment, run a Lean compiler, touch a runtime/cache, or move main, primary, or integration refs. Only this additive report is published on the private review helper. It does not certify the full hosted timeout path, cache saving, cache qualification, or phase/integration theorem acceptance. The separate mathematical import-cut proposal is outside this review.

## Exact proposed commits

| Scope | Commit | Sole parent | Tree |
|---|---|---|---|
| Primary | `322371f50fb8096573731a5d024692683bbe03a9` | `a5b41c1e0e67c260476d4088a12767f41a4803ff` | `9ad7ac1bd61b7426b5a0c389f651bc3c37926ab6` |
| Integration | `44b59d3fada5f5c171f5acc03193503ecb332fec` | `01c0ac1145c453da08b5cb3a37440f18c8966642` | `043dd2ef3296095d4846b1be7d9edc95f3749299` |

I retrieved both actual commit objects and compared their Git trees with the actual parent trees. The primary has one modified workflow and 51 added evidence files. The integration has one modified workflow and eight added evidence files. No deletion, mode/type change, or other existing-file modification appears.

The only non-evidence paths changed are:

- `.github/workflows/continuation-physical-phase-check-0b33.yml`: `44aec6ccb4b038ca76609d75967cbdfa18228cec` → `7fc1e99b86ff201c62d68f3fb87ef61f1bbca524`.
- `.github/workflows/continuation-equation-phase-integration-check-0b33.yml`: `0f27230af90834dfc84865e828517a04e014cde3` → `484acef89a5182eb3ba68fefef4999c71d0727bb`.

All Lean sources, audit programs, protected inventories, contribution manifests, configuration, common drivers, gates, helper programs, and unrelated workflows retain their parent bytes and modes. In particular, the phase implementation and the 264-head/57-body selected-family integration are unchanged.

## Workflow change

The exhaustive line comparison in each workflow changes only the build block: two explanatory comments, the timeout wrapper, and indentation of the original command.

```sh
timeout --signal=TERM --kill-after=90s 245m \
  python3 tools/lean/ci.py build --plan .lean-ci/plan.json \
    --jobs 1 --memory-mib 10000 --fresh
```

The original 270-minute step limit and 310-minute job limit remain. The wrapper's nominal graceful interval ends after at most 246.5 minutes, leaving 23.5 minutes before the step limit. This provides earlier cleanup time; it does not reserve a guaranteed post-build job budget, because setup duration and hosted scheduling also consume the job limit.

The full common build command, fresh checks, one worker, 10,000 MiB admission setting, cache keys, source-binding helpers, branch triggers, read-only workflow permissions, concurrency groups, and `cancel-in-progress: false` are unchanged. Cache saving and evidence packaging retain their existing `always()` conditions. No `continue-on-error`, `|| true`, status rewrite, weakened count, omitted owner, or altered audit is introduced. A timeout remains a failed build step.

## Actual unchanged common lifecycle

I read the actual common driver and gate at both proposed commits:

| File | Exact blob |
|---|---|
| `tools/lean/ci.py` | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| `tools/lean/lean_gate.py` | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |

The common CLI installs its actual `terminate_cli` as the SIGTERM handler. That handler raises `SystemExit(128 + signum)`. The actual `run_logged` starts the child in a new session and catches `BaseException`, so this signal-triggered exception reaches its cleanup path. Cleanup signals the child process group with TERM, waits up to five seconds, uses KILL for the group if the direct child still has not returned, reaps that child, and re-raises.

The actual `build` surrounds incremental and fresh-driver execution with its existing `finally`. When the summary is still running, that path changes its status to `interrupted-or-invalidated`, preserves `acceptance: none`, and writes both the run summary and `latest.json`. The real fresh-check CLI also installs the same handler and invokes the same `run_logged` around its compiler command. The new workflow wrapper therefore activates an already present cleanup path rather than changing gate semantics.

The actual gate adds the original `-j1` and memory admission behavior and launches its compiler without creating a separate session. Neither the gate nor any compiler option is modified by this repair.

## Review of the saved synthetic experiment

I read the complete test source, result, and README at the same blobs in both proposed commits:

| Evidence | Blob |
|---|---|
| Test source | `75c11bacfb2b744ff1d2acdb32bb93b74c9941ee` |
| Result JSON | `af9753a69a8115dd95b2fa02ae9c74f602a1ccaa` |
| README | `1bc7253b3c6d0b5424b7b7c9cfcf558906e95909` |
| Lifecycle evidence subtree | `d3abfaecbae2bbf212f910f19c6dd76cb6f52ef1` |

The test launches the unchanged common build CLI. Its private synthetic Lean/Lake stand-ins identify themselves explicitly; the Lean stand-in rejects compilation requests. The two workloads use a bounded text writer, not a proof process. The fixture removes the inherited JAIN_LEAN_CACHE selection and puts its state/toolchain under a temporary directory. It checks that the common driver's bytes remain unchanged.

The incremental case makes the synthetic Lake command become the writer. The nested case first returns incremental success, then imports the actual common module, installs the actual handler, and calls the actual `run_logged` to own a separate writer group. This exercises the nested cleanup topology using the real handler and subprocess-cleanup functions. It does not execute the full real fresh-check compiler body.

Both saved cases use a two-second TERM timeout with a three-second fallback:

| Observation | Incremental child | Nested driver |
|---|---:|---:|
| Wrapper exit | 124 | 124 |
| Elapsed seconds | 2.017357 | 2.083707 |
| Latest and summary status | interrupted-or-invalidated | interrupted-or-invalidated |
| Summary acceptance | none | none |
| Writer acknowledged TERM | true | true |
| Writer state after return | absent | absent |
| Writer hash unchanged after 150 ms | true | true |
| Nested finally marker | not applicable | present |

The nested summary's numeric `exit_code` is 0 because the interrupted assignment still retains the previous successful incremental stage's value. This does not report a successful complete build: the explicit status is interrupted, acceptance is none, and the wrapper exit is 124. The test and README correctly preserve that distinction.

The test source checks all these conditions and enforces a short overall subprocess deadline. The observed report supports the intended cooperative TERM/cleanup path. It does not exercise the 90-second forced-KILL fallback, every possible termination timing, the actual hosted runner cancellation implementation, or cache/evidence uploads. No broader guarantee follows from these two short cases.

## Independent byte bindings

I independently recomputed SHA-256 from the fetched UTF-8 bytes. All reported bindings match:

| Object | SHA-256 |
|---|---|
| Actual common driver | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| Actual common gate | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| Experiment source | `ea97b01521550f0355f5a1d0a21e06b06365a838a45515cdfca7c39f5e8a88df` |
| Experiment result | `686a3d46a168765c1c08dfc8b9993ac3ae453f0dd10e5bdc7cd4930e4bae60c4` |
| Primary workflow | `a887d9b54ddf2469d651e681b2351ec1bc8b6e7f5fe08f653b360d5b518bb4c4` |
| Integration workflow | `3442963aa9ae80980b2dbbacb684e20eb1b5520a1e00eb8d4b30ef6620cdfbb1` |

This validates the result's binding to the exact common source and experiment source I reviewed. It is not an independent rerun.

## Additive evidence and acceptance boundary

Both commits preserve the same historical hosted-failure subtree `86bcfeeed88699ab7bcb1a7c77b3e387a03d9f6b` and the prior independent composition review blob `16ccfdc7aa081a8aa39a50cd425d2ce7ad6c6455`.

The primary's earlier evidence-prefix tree is `c42d4a18470d3c72c570d425de7eef318e3debe4`; its local-heavy-phase subtree is `fda1fec5d335ed297d34c4f78805f4d297f615ee`. Its changes add 43 evidence files without replacing existing evidence. The preserved empty failure log remains the canonical empty blob. The independent-schedule binding explicitly says `compiler_started: false`, `source_changes: false`, and partial dependency progress only. The scheduler is saved under evidence and is not invoked by either modified workflow. I do not turn these copied files into a new independent acceptance of all reported prerequisite passes.

Historical failures and locally reported dependency progress remain separate from this workflow repair. A future complete hosted run still needs its exact source/plan, fresh receipts, full 33-root or 34-owner audit, actual public types/bodies, recursive Std3/origin evidence, artifact/input hashes, and independent acceptance review. The action remains Open.
