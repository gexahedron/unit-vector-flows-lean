# Graceful timeout for the owned phase workflows

## Observed failure and repair

Historical full run [48290162506](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48290162506) reached the runner's 270-minute build-step timeout. The saved full log records a changing-directory tar failure during cache saving, a missing `.lean-ci/latest.json` during evidence packaging, and later cleanup of orphan build processes. The artifact list is empty. The adjacent `hosted-full-warm-48290162506/` packet preserves the complete observations; this run provides no new reusable cache or full-action pass.

Both owned full-phase and equation/phase integration workflows now wrap the unchanged common build command with:

```sh
timeout --signal=TERM --kill-after=90s 245m \
  python3 tools/lean/ci.py build --plan .lean-ci/plan.json \
    --jobs 1 --memory-mib 10000 --fresh
```

The existing 270-minute outer step limit and 310-minute job limit stay unchanged. The earlier TERM lets the common CLI use its existing signal handler, stop its own child process groups, and write an explicit interrupted build record. The 90-second fallback remains bounded and leaves over 23 minutes before the outer step limit. Cache saving and evidence packaging continue through their existing `always()` steps.

Only the two owned workflow build command blocks change. Shared `tools/lean/ci.py`, `lean_gate.py`, configuration, proof/heartbeat budgets, `--fresh`, worker count, memory limit, cache identities, permissions, branch triggers, and cancellation policy are unchanged. Existing running workflow instances retain their original definitions.

## Bounded actual-driver experiment

`test_timeout_lifecycle.py` invokes the actual unchanged common build CLI and its actual `terminate_cli` / `run_logged` functions. Explicit synthetic Lean and Lake executables only report fixture identities or start a bounded text writer; no Lean compiler or theorem check runs. All fixture state is isolated and removed after the experiment.

The two cases exercise:

1. TERM while the common build owns an incremental child process group.
2. TERM while that build owns another driver using the real `run_logged` to manage a separate writer process group.

Both passed with a two-second TERM and three-second fallback. The wrapper returned 124; the common driver wrote `latest.json` and a summary with `status: interrupted-or-invalidated` and `acceptance: none`. Both writers acknowledged TERM, were absent after return, and their output hashes stayed unchanged after a further 150 milliseconds. The nested cleanup marker was also present. The nested summary retains its earlier incremental exit code 0; its explicit interrupted status and absent fresh receipts correctly prevent success. This experiment does not substitute a numeric summary exit code for the completion status.

| Bound source/evidence | SHA-256 |
|---|---|
| Unchanged common driver | 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be |
| Unchanged common gate | 83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e |
| Experiment source | ea97b01521550f0355f5a1d0a21e06b06365a838a45515cdfca7c39f5e8a88df |
| Experiment result | 686a3d46a168765c1c08dfc8b9993ac3ae453f0dd10e5bdc7cd4930e4bae60c4 |
| Patched full-phase workflow | a887d9b54ddf2469d651e681b2351ec1bc8b6e7f5fe08f653b360d5b518bb4c4 |
| Patched integration workflow | 3442963aa9ae80980b2dbbacb684e20eb1b5520a1e00eb8d4b30ef6620cdfbb1 |

To reproduce against a checkout, run the experiment with `--common /absolute/path/to/tools/lean/ci.py` and `--output /absolute/path/to/lifecycle-experiment.json`. Python and GNU timeout are required.

## Acceptance boundary

This is a process-lifecycle repair with a short, synthetic workload test. It does not certify a hosted timeout, a subsequent cache save, complete cache qualification, or any Lean proof. Existing per-module passes and failed historical runs remain distinct. All 33 phase roots and the 34-owner integration still require their complete fresh checks, actual-origin/recursive Std3 audits, full public types/expanded bodies, artifact bindings, and independent acceptance review. The original action remains Open.
