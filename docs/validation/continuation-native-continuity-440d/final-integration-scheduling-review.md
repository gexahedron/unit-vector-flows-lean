# Native final-validation scheduling: independent bounded review

Result: PASS for the requested scheduling-only candidate; no activation performed by this review.

Baseline workflow: Git blob 186c34c2bead09c8adf9e9be1f5faa44e8cddb3a, 9042 UTF-8 bytes, SHA256 9b9ed53ba7f85a8664707d38037c3f46980c7c81a54796612ae08f999f4af73d.
Candidate workflow: Git blob 2480b24dc4332583585ef985110aff19e4ba174b, 9174 UTF-8 bytes, SHA256 32547ae77e9660a0916024878ab973387c58006fa8e7ceeb67890d62e8633e9a.

The candidate contains exactly one changed line, adding 132 ASCII bytes. Reversing that one replacement reproduces every baseline byte. Candidate upload was read back byte-identically.

## Exact change

Old:
`  group: lean-ci-${{ github.ref }}`

New:
`  group: lean-ci-${{ github.ref }}${{ github.event_name == 'pull_request' && github.head_ref == 'codex/paper-gap-20261209-440d' && format('-{0}', github.sha) || '' }}`

The existing `cancel-in-progress: false` line is unchanged. All other workflow bytes, including the standard planner, compiler/fresh commands, audit gates, resource bounds, permissions, cache handling and exact successful-donor seed, remain unchanged.

## Scheduling semantics

For a pull_request event whose head-ref guard matches the owned native branch, the second interpolation yields a hyphen followed by that event's checkout SHA. The result is a separate concurrency group for each checkout. An existing run on the old unsuffixed group does not occupy that new group. Runs for the same checkout continue to share a group.

For an event other than pull_request, or a head ref that does not match the branch guard, the second interpolation yields the empty string; the resulting group string equals the original `lean-ci-${{ github.ref }}` value. The expression uses only the github context, which GitHub permits at workflow-level concurrency. format returns a nonempty suffix for the matching case, and the final empty-string fallback handles the other cases.

The branch comparison follows GitHub's documented case-insensitive string-equality semantics, as the existing seed guard does; concurrency-group comparison is itself case-insensitive. The claimed scope is the literal requested guard under those GitHub semantics. This scheduling expression adds no authorization or proof-acceptance decision.

Keeping cancellation false preserves existing running progress. This candidate neither cancels an old run nor changes its workflow or group. It does not claim runner availability, immediate execution or a validation result. A newly queued run must still expose and pass the exact expected normal nine-root plan, singleton native Audit, fresh compiler checks and reviewed donor verification.

Official syntax references checked:
- https://docs.github.com/en/actions/reference/workflows-and-actions/expressions
- https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#concurrency

The previous donor review remains f58b9e98292ef1f652dc75d822ce9f388c067e42. Its source and artifact bindings are untouched. No Lean build, mathematical edit, branch/ref mutation, provider cancellation, global concurrency change or new acceptance rule was performed here.
