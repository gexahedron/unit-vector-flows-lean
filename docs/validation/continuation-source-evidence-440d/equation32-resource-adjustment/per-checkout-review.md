# Independent source-only reception concurrency review

## Result

PASS for the requested one-line concurrency-key refinement. Candidate workflow Git blob `e96b970cbc80fbb10ae63f2856cc9f311d02ad14` is 5,066 UTF-8 bytes, SHA256 `cdc96861262b65e5b368cfc99650324c42f115c8c957e37744ed637bc2b365d3`. It was created as an immutable blob and fetched back byte-for-byte. No ref, branch, PR, run, or workflow activation was changed.

## Exact delta

The exact reviewed base is Equation32 workflow `427cd5d69c724d83c2e1d563813e0ff0d16f6331`, 5,048 bytes, SHA256 `52a45321bb6bdbbb80018f074abe3f61fb6e0c6bb9683d1d4919d6fca4e4737e`.

```diff
-  group: source-only-reception-440d-${{ github.ref }}
+  group: source-only-reception-440d-${{ github.ref }}-${{ github.sha }}
```

The original group line occurs exactly once. Replacing it with the new line and then reversing that replacement reconstructs the base byte-for-byte. The candidate adds exactly 18 ASCII bytes and changes no other line.

## Operational interpretation

GitHub's primary documentation confirms that a workflow-level concurrency group may use the github context and serializes jobs/runs sharing that group. For pull_request workflows, GITHUB_REF is the PR merge ref and GITHUB_SHA is its merge commit. These are the relevant documented meanings, not an inference that the source head is the actual integration commit:

- https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#concurrency
- https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request

With the new expression, two receptions on the same PR ref but different actual checkout commits have distinct groups. This removes the artificial cross-checkout lock between independent read-only receptions. Runs of the same ref and same SHA still share a group. The unchanged `cancel-in-progress: false` does not cancel an active earlier reception. Already queued/running workflows retain their own original workflow configuration; this candidate does not rewrite or cancel them, so an existing old-group pending run can still run later.

This change permits concurrency; it does not promise immediate runner availability. It does not alter the per-run `max-parallel: 1` remaining-part strategy. No cancellation API, queue override, or new acceptance policy is introduced.

## Preserved controls and evidence boundaries

The exact same trigger/path filters and same-repository owned-branch job guard remain. Permissions are still contents:read and actions:read; checkout still has persist-credentials:false. Receiver/helper hashes, provider/producer inputs, actual consumer identity capture, original part framing and byte/hash checks, Equation32/Coherent16 resource bounds, 32-part ceiling, complete source/log/facet and compiler-receipt joins, artifact handoff, runner, and time limits are byte-identical. The common Lean controller and all mathematical sources are outside this workflow and unchanged.

Independent review of the Equation32 resource delta remains `b49e1b71b422a8c824af50beea06bab8c2d6e94f`. This candidate only changes scheduling scope. Each resulting consumer run must still be bound to its own actual runtime integration and original completed receive/export evidence; existing Coherent evidence and the native V2 consumer remain distinct. No real artifact or job log was fetched for this review. No build or extra tests were needed for this single exact string change.
