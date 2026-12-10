# Native PR topic comparison: bounded source review

Result: PASS for the requested owned-PR-only comparison-base repair. This is a source review; actual fresh validation remains pending.

Baseline: workflow Git blob 2480b24dc4332583585ef985110aff19e4ba174b, 9174 UTF-8 bytes, SHA256 32547ae77e9660a0916024878ab973387c58006fa8e7ceeb67890d62e8633e9a.
Candidate: workflow Git blob e0b977163e7c0807ed16a601cce58e8fb57b4c06, 9946 UTF-8 bytes, SHA256 7d3d35a9a7a14b9f87e45f770985a7f9911019bc412ceab5bbe01779e031f14e.

## Concrete reason

The immutable event for final run 48529391128 records base 4dd1228086df80016978474e1fbf9650dcb23a5b. The actual prospective integration ca210d13f99abb5b6a3f93845e55a5c298b70bcb has first parent 21ca3137619885117cfc1190e93abbbeec0471dd and second parent equal to that run's head 1aba2844ab3102f8cf73c4c4e5e076c1be60d59a. The newer base includes two peer contribution manifests. Comparing the merged checkout against the stale event base would include those peer changes in the owned topic; unchanged autodiscovery selects a manifest only when exactly one changed manifest exists.

This candidate derives the comparison base from the actual tested merge, while validating that the merge's second parent is exactly the event's proposed source head. It does not substitute a moving remote branch tip or an arbitrary pinned older base.

## Exact bounded additions

Only the Plan step changes:
1. A step environment variable NATIVE_TOPIC_EVENT_HEAD receives github.event.pull_request.head.sha as data.
2. Before the original args array and original planner logic, a shell block runs only when GITHUB_EVENT_NAME is pull_request and GITHUB_HEAD_REF exactly equals codex/paper-gap-20261209-440d.
3. The block reads HEAD's full parent hashes using git show -s --format=%P HEAD into a shell array.
4. It requires exactly two parents and equality of the second parent with NATIVE_TOPIC_EVENT_HEAD. Any mismatch exits the Plan step with an error before planning.
5. It sets BASE_SHA to the first parent and prints that comparison hash. The existing merge-base operation and all subsequent autodiscovery/planner code then execute unchanged.

The shell comparison for this new guard is exact and case-sensitive. Event values enter through environment variables and quoted shell expansions; they are not interpolated into executable shell text. The Git command uses the literal checked-out HEAD. Empty/absent or unexpected parent/head data fails the owned-PR shape check. A failure of the Git command is subject to the existing explicit-bash step's fail-on-error behavior.

## Preserved behavior

For every event or branch outside the new literal guard, BASE_SHA retains its original value and the original planning logic runs. The added step environment binding is not consulted there.

For the matching owned PR, the first parent is an ancestor of the validated two-parent HEAD, so the existing merge-base resolves to that same first parent. Autodiscovery consequently compares the actual integration against its own integration base. It still requires exactly one changed manifest; it still derives fresh=true from manifest selection, rather than forcing that flag. The ordinary contribution roots and Audit are still determined by the unchanged planner and manifest.

The per-checkout scheduling change, cancel-in-progress:false, successful native donor seed, checkpoint digest/size checks, compiler, ci.py, fresh/audit gates, cache behavior, permissions, resource limits and all non-Plan workflow bytes remain byte-identical to baseline2480. The mathematical source and contribution manifest are unchanged.

## Verification and next observation

The complete change adds 772 ASCII bytes. Removing exactly the new environment binding and guarded block reproduces every byte of baseline2480. The uploaded candidate was read back byte-identically. Syntax-only bash -n on the exact resulting Plan script passed with exit code0 and empty stderr; no shell build command, Lean compilation or new test suite was executed.

This repairs the demonstrated topic-comparison mismatch. The next run must still show its actual checkout, first-parent comparison base, exact nine owned roots, singleton native Audit, successful pinned-donor verification, fresh compiler invocations and final audit/receipt results. No pass is inferred from source review alone.

A current remote base-ref lookup would be weaker because main can move after the event. Forcing an explicit manifest alone would leave the comparison-base provenance stale. The requested verified merge-parent rule directly addresses both issues without editing the shared controller or bypassing any check.

No branch/ref mutation, activation, cancellation, mathematical acceptance, blueprint/status change or additional receipt framework was performed here.
