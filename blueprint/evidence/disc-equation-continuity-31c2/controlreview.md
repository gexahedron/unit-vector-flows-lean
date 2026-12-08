# Independent scoped CI and evidence-export review

## Reviewed controls and conclusion

Reviewed source head: `e29d492ed8703fc05d1a4fe59d66dde47a6d6d2a`, the initial
proof/control head of PR #124. The comparison base is the dedicated prerequisite
branch at `e49cef26cdf814a33f192c382e2c0aa49775f8c8`, which retains the existing
main plus disc-scale-frame prerequisite. This review concerns CI planning and
evidence packaging. It is not a Lean proof, axiom-audit, artifact, or action
acceptance.

| Control | SHA256 |
| --- | --- |
| `.github/workflows/disc-equation-continuity-check-31c2.yml` | `cb34a78351335a06566af6f31a34ee0e53109c79f39d58732de110ea1470d2cf` |
| `tools/lean/disc_equation_continuity_evidence_31c2.py` | `5bda3386087c6e4599436498f7f5faea72a60b28e8cfd12dde70cb343b250dfc` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| `ci/lean/contributions/disc-equation-continuity-20261208-31c2.json` | `02909b32f1b070612276b84b3f5343c84c301bf3fe9d03d28051bc7ecd80f16a` |

**Conclusion:** the scoped workflow uses the unchanged common build gates and
does not substitute cached owned outputs for fresh checks. Its exporter
preserves exact source/control binding, real compiler-result status, and a
bounded packet containing the owned fresh outputs plus raw logs and inventories.
No gate weakening was found. Actual compiler success and independent review of
the resulting real artifact remain pending.

The reviewer did not modify the workflow, exporter, common build code,
contribution manifest, or mathematical sources while performing this review.

## Exact integration and planning

The checkout is the GitHub pull-request integration commit. Before planning, the
workflow requires precisely two parents, requires its hash to equal
`GITHUB_SHA`, and requires its second parent to equal `PR_HEAD_SHA`. It checks
that the event's base SHA is an ancestor of the actual first parent, then passes
that exact first-parent hash to the common planner as `CHECKED_BASE_SHA`.

This supports a moving base while retaining the actual checked integration
identity; it does not pretend that the pull-request head is the executed merge
commit. The producer manifest records the source commit, workflow SHA, run,
attempt, event, head, event base, actual checked base, PR number, and head ref.

I ran the unchanged planner locally against the pinned prerequisite base. It
selected exactly ten roots: nine implementation modules and `Audit`, with one
audit root, `whole_project = false`, comparison base
`e49cef26cdf814a33f192c382e2c0aa49775f8c8`, and source head
`e29d492ed8703fc05d1a4fe59d66dde47a6d6d2a`. The Lean diff against that base is
exactly those ten sources. The common planner remains responsible for adding any
changed tracked Lean file even if a manifest omits it; the exporter rejects a
plan with extra or missing roots relative to this contribution.

The common `ci.py`, `lean_gate.py`, and normal `lean-ci.yml` have no changes
relative to the pinned prerequisite base. The scoped workflow is additive.

## Compiler and cache gates

The workflow installs the toolchain named in `lean-toolchain`, runs the existing
common control tests, computes the native cache ABI with `ci.py key`, restores
compatible incremental artifacts, restores the locked package sources and
mathlib cache, and verifies that the three configuration/lock files were not
changed by restoration.

It invokes the existing command:

```text
python3 tools/lean/ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000
```

The unchanged driver first performs the warning-as-error Lake build. It then
creates a private fresh namespace that excludes every owned module's outputs,
orders the owned roots by their actual imports, and recompiles them with
`warningAsError=true`, one Lean thread, and the specified memory bound. Its
receipts retain the exact compiler command/hash, source hash, imported artifact
hashes, output hashes, logs, timings, exit codes, and input-stability results.
Failed owned prerequisites block dependents. The existing exhaustive Audit is
an explicit required root.

The dependency namespace's inherited objects are checked before and after the
fresh run. Compatible cache restoration remains dependency progress; neither
that restoration nor a successful producer label grants mathematical acceptance.

The workflow has read-only contents and Actions permissions. It filters the job
to the named head branch in the same repository, uses its own concurrency group,
and has `cancel-in-progress: false`. It does not cancel other contributors'
checks.

## Exporter source binding and scope

Before packaging, the exporter verifies the task-local run directory, original
action identifier, exhaustive Audit name, namespace of the implementation roots,
exact manifest path, and exact plan root/audit sets. In hosted execution it
requires the verified integration base and verifies both plan base fields. It
checks that the plan's source commit equals the checked HEAD and the event's
integration commit, rechecks owned source bytes with the common checker, and
compares the build identity with the current toolchain/configuration identity.

For every exported source, configuration, gate, workflow, and manifest, it reads
the corresponding Git blob at the checked source commit and compares its hash
with the actual bytes being exported. The archive therefore includes the
executed contribution's source and controls, rather than only a later mutable
working-tree copy.

The run payload includes root JSON metadata and full logs. Under `strict/`, only
files belonging to the exact owned module basenames are included. Borrowed
dependency objects are excluded; their inherited/input inventories remain in the
packet. This is appropriate for a small review packet and does not claim that
its dependency bytes are a self-contained standalone checkpoint.

The exporter rejects symlinks in the run payload, unexpected run file locations,
more than 384 MiB of uncompressed payload, and more than 128 MiB of compressed
archive. It records file sizes and SHA256 hashes, rechecks file hashes after
archiving, writes an archive digest, and refuses to overwrite an existing
archive. The original build status is retained, including failure or interruption.
The manifest explicitly says that independent axiom and original-contract
review is still required.

Evidence upload runs after the build even on failure, but only when packaging
succeeds. It occurs before the potentially lengthy incremental-cache save. A
failed or interrupted build can therefore preserve useful diagnostics without
being labeled accepted.

## Executed control tests

The unchanged common test command was run locally:

```text
python3 -m unittest discover -s tools/lean -p 'test_*.py' -v
```

Result: 24 tests enumerated, 23 passed, one real-Lake test skipped because
Lean/Lake were not on this invocation's PATH. The skipped test is not counted as
passed. The scoped hosted workflow runs this same suite after installing its
pinned toolchain.

I additionally ran fourteen bounded exporter tests using tiny, explicitly
synthetic metadata and placeholder bytes in a separate temporary repository.
The fixture status was `synthetic-no-compiler-executed`; the identity was
explicitly a packaging-test fixture. No Lean process was executed, and the
synthetic files are not proof artifacts and were not uploaded.

The valid synthetic packaging case verified that an owned placeholder output
was included, an unrelated borrowed placeholder was excluded, the archive
inventory matched the manifest exactly, and all archived byte hashes matched.
The remaining thirteen cases verified rejection of:

- an existing output archive;
- an extra plan root;
- a wrong action identifier;
- an omitted audit;
- an owned source modified since planning;
- an exported workflow differing from the checked commit;
- a changed compiler/configuration identity;
- an unexpected run file;
- a symlink in the run;
- missing hosted integration-base identity;
- a mismatched hosted integration base;
- a hosted checkout differing from the event's integration SHA;
- an oversized uncompressed payload.

All fourteen packaging tests passed their stated expectations. These tests
validate filtering, binding, and rejection behavior of the exporter; they do not
simulate, substitute for, or certify proof compilation or mathematical
acceptance. The real scoped run must still supply its actual compiler and audit
results and undergo independent evidence verification.
