# Shared Lean builds and resumable proof work

Use the pinned Lean 4.36 toolchain and standard Lake content-addressed artifacts.
The existing branch-specific validation recipes remain valid and unchanged.
This workflow provides a common incremental build and transport layer; it does
not translate old receipt schemas or automatically accept a blueprint action.

## Local iteration

Work in an isolated checkout. The local wrapper selects one native Lake artifact
cache for related Git worktrees, while keeping plans, logs and strict outputs
private to each checkout. It delegates the unchanged build/checkpoint driver:

~~~sh
python3 tools/lean/local_ci.py plan --base origin/main
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json
~~~

Cache selection is `--cache-dir`, then a nonempty `JAIN_LEAN_CACHE`, then
`<git-common-dir>/jain-lean-cache`. Outside Git it falls back to `.lean-ci/cache`.
The existing ABI namespace still separates compiler, platform, architecture and
locked configuration; source/import recipes remain Lake's responsibility. Use
this wrapper consistently for local `plan`, `build`, `pack`, `restore` and `fetch`
so checkpoint transport addresses the same shared cache. Hosted CI and archived
replay controllers continue to call the unchanged `ci.py` with their existing
explicit state/cache environment. Do not edit pinned drivers to adopt this wrapper.

### Provision a fresh local Mac worktree

Do not make an ordinary full `.lake` copy for every branch. Prefer the shared
native artifact cache above. If a completed producer has useful warm package
outputs, plan a strictly copy-on-write seed into a checkout without `.lake`:

~~~sh
python3 tools/lean/provision.py --source /path/to/idle/warm-checkout --repo /path/to/new-checkout
# After both workspace owners confirm no builds or writes:
python3 tools/lean/provision.py --source /path/to/idle/warm-checkout --repo /path/to/new-checkout \
  --apply --producer-idle
~~~

The default copies only locked package repositories, including their warm builds.
It checks exact compiler/platform/configuration, package revisions and cleanliness,
and requires self-contained package Git metadata. It refuses external/directory links, special files,
existing destination caches and changing producers. Relative file links wholly
inside one cloned package are retained without following them into shared paths. A staged complete bundle is
published exclusively, with its receipt/qualification included. `--producer-idle`
is an owner's coordination acknowledgement; it cannot prevent an unrelated writer
from starting. Keep both workspaces idle for the operation.

On macOS this uses strict `clonefile`: independent mutable inodes share APFS data
blocks until changed. Unlike an ad hoc `cp -cR`, unsupported cloning fails instead
of silently allocating full byte copies. There is no arbitrary hardlink or shared
mutable-directory fallback. On other filesystems/platforms, use the native shared
artifact cache from a cold workspace instead.

Optional `--include-project` additionally requires equality of the complete
project Lean source inventory, including untracked sources, before and after the
operation. Seed before editing new owned sources; a mismatch is a refusal, not
permission to borrow stale outputs. A packages-only seed remains available when
project sources differ. This deliberately does not implement a second dependency
parser or artifact-admission engine.

A new contribution often makes full project source equality fail. A packages-only
seed then contains **no project outputs**. Existing direct native producers did
not populate Lake's content-addressed artifact cache, and selecting a new common
cache does not automatically recover that manual progress. Identify a compatible
project artifact baseline before building, or stop and report the missing baseline;
do not accidentally launch a large cold project rebuild. Keep the existing warm
producer and its source/configuration/receipt handoff available.

Use a trusted private, nonsymlink state directory. The worker budget covers callers
that use the common wrapper/driver; manual native producers bypass those slots and
must retain explicit single-worker coordination until they migrate.

Every seed is **UNQUALIFIED-DIAGNOSTIC-SEED**. Matching hashes do not establish
that copied binaries were compiled from those inputs. Recompute current Lake
recipes, then run current fresh owned-root/audit checks; imported-artifact
provenance and independent original-contract/evidence review remain required.
Never use `lake --old` or a seed receipt to bypass those checks.

APFS clones retain their apparent per-folder size. `du`/`st_blocks` sums therefore
do not measure unique physical allocation or promised cleanup savings. Inspect
private bytes/clone references before removing warm caches, preserve research and
receipts, and measure filesystem free space after any separately reviewed cleanup.

For an uncommitted/new source, explicitly add --module JainFirst.Path.To.Module.
For a proof PR, use a manifest as described in ../ci/lean/README.md:

~~~sh
python3 tools/lean/local_ci.py plan --base origin/main \
  --contribution ci/lean/contributions/my-action.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh
~~~

Incremental builds request the olean facet and its needed dependencies, avoiding
an unnecessary full-project/native-object build. Lake hashes module inputs and
transitive dependencies. Do not use lake --old or copy arbitrary .olean files
over current outputs. Source/compiler/platform/configuration changes invalidate
incompatible entries. A successful dependency remains cached if a later root
fails. Replan after edits, then run the same build command.

The default allows one Lean process at a time, using one Lean thread and a
10,000 MiB per-process cap. --jobs N permits more simultaneous processes;
budget approximately N times the per-process cap plus system overhead. Shared
checkouts should use the same job budget. The worker gate covers Lake's imported
dependency compilations too. --memory-mib changes resources, not proof options.

With --fresh, every requested implementation and audit root is re-elaborated
with warningAsError=true into a private directory, in dependency order. It never
overwrites shared cached outputs. Exact commands, source/import/output/log hashes
and timings are recorded under .lean-ci/runs/. Independent audit-transcript,
original-contract and artifact acceptance are still required.

## CI and a common Linux baseline

The Lean CI workflow uses Ubuntu 24.04 x86-64 and the checked-in toolchain and
dependency lock. On PRs and main pushes it targets changed Lean modules. If the
diff adds/changes exactly one contribution manifest, CI includes its audits and
runs fresh checks. Metadata-only changes do not trigger a whole Lean build.

The default-branch cache supplies a common baseline to all PRs. Each failed run
also saves successful cache progress and uploads a named lean-checkpoint-N artifact
with logs, receipts, hashes and the exact source commit. A checkpoint from a failed
run is progress, never proof acceptance. Uploads run after compilation failures;
runner loss or a hard cancellation may still prevent the final upload.

After merging this infrastructure, seed the Linux cache once with a useful
frontier target, then let main pushes extend it:

~~~sh
gh workflow run lean-ci.yml \
  -f modules=JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection
~~~

The first cold build may take a long time. Subsequent runs reuse compatible
module artifacts. The workflow downloads the official mathlib cache before
building project dependencies. It does not build on the Google Drive filesystem.

## Resume in a new chat or another PR

The source branch/commit and contribution manifest identify what to resume.
Fetch that exact source and its locked packages first, using the same platform
and toolchain. Then restore the checkpoint by explicit GitHub run ID:

~~~sh
python3 tools/lean/local_ci.py fetch --run RUN_ID
python3 tools/lean/local_ci.py plan --base origin/main \
  --contribution ci/lean/contributions/my-action.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh
~~~

The fetch command requires the expected repository and producer workflow.
It accepts main push/manual producers by default. To reuse a specifically reviewed
PR run, add --allow-pr; this is explicit trust in that run's producer. GitHub's
ordinary Actions caches are branch scoped, so another PR's checkpoint is
transferred as an artifact instead of hoping its cache key is visible.

N is the workflow attempt. Re-running a job preserves the earlier attempt's
artifact. The fetch command selects the latest attempt; --attempt N selects an
earlier one.

Without gh, download the lean-checkpoint-N artifact in the browser, unzip it and:

~~~sh
python3 tools/lean/local_ci.py restore checkpoint.tar.gz --sha256 EXPECTED_SHA256
~~~

The archive verifies its complete file inventory and rejects incompatible ABIs,
corruption, links and paths outside the cache/progress directories. Hashes detect
corruption; they do not establish trust in an unknown producer. Cache restoration
never edits mathematical sources or changes action status.

Manual checkpoints:

~~~sh
python3 tools/lean/local_ci.py pack .lean-ci/checkpoint.tar.gz
~~~

Keep the artifact/run URL, source commit, contribution manifest and the remaining
failing root in the coordination handoff. Preserve successful partial results
instead of restarting dependency builds in a new chat.

## Delivery and later S3 migration

This first version uses GitHub Actions cache plus downloadable artifacts. It
needs no S3 account or credentials. Retention and storage quotas still apply; save
important accepted evidence in the project's existing durable evidence format.
Cache archives are acceleration/progress material.

Each checkpoint includes compatible incremental cache entries and the latest
run's complete logs/receipts. Older CI runs retain their own artifacts; local
history is not deleted. This avoids uploading duplicate historical outputs on
every iteration.

Lake 4.36 also supports remote per-artifact S3 services. That is a later storage
backend option; no bucket, credentials or paid service is provisioned here.

References:

- https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/
- https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching

## Seed the shared main cache from a reviewed portable checkpoint

Actions caches saved by a pull request belong to its merge ref; sibling PRs
cannot restore them. A cache produced on `main` can serve those PRs. Increasing
cache storage changes retention capacity, not branch access. Portable artifacts
can carry reviewed progress between these scopes.

The **Lean CI → Run workflow** form has an optional pinned restore path. Use it
only after independently reviewing the producer and its original artifact:

1. Select the `main` branch. In `modules`, name existing main modules whose
   dependencies should be warmed, for example
   `JainFirst.Pairwise.NativeAllStageRetainedConservation JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness`.
2. Enter all five checkpoint fields: producer run ID, exact attempt, exact
   checkpoint source commit, producer workflow file path, and SHA256 of the
   original **`checkpoint.tar.gz`**. The GitHub artifact ZIP digest is different.
   Inspect the producer's artifact and its `checkpoint.sha256` before copying
   that pin. The artifact must be named `lean-checkpoint-ATTEMPT` and use the
   common checkpoint format. A receipt-only proof artifact is insufficient.
3. Run the workflow. Explicit pins bypass ordinary cache lookup. The helper
   requires a manual main consumer and a completed producer in this exact
   repository; it checks run/source/attempt/workflow and artifact identity,
   including the original marker's source and producer. A PR merge commit is
   recorded separately from its reviewed checkout head. A merge checkout must
   be the exact pinned commit with two GitHub-authenticated parents including
   that producer's API head. The unchanged common
   restore then verifies the pinned archive, ABI and every inventory member.
4. The normal Lake build rechecks inputs against current main and saves its
   compatible cache and 14-day portable checkpoint even if a later root fails.
   Small original producer/restore records and the marker inventory are retained
   in that cache/checkpoint. Subsequent PRs can restore the main-scoped cache.

Leave `checkpoint_run` empty for the existing behavior. Completed failed or
cancelled producers may supply useful dependency progress after the same review.
This path does not change `ci.py fetch`'s existing workflow trust rule, import
proof source files, confer mathematical acceptance, merge a contribution, or
change billing/storage settings. Fresh owned-root checks, axiom audits and
independent original-contract/evidence acceptance still apply.


Long common CI builds send themselves `SIGTERM` after 255 minutes, with a
30-second forced-kill fallback, before Actions' 270-minute step limit. This
lets the unchanged common driver reap compiler process groups, finish its
failure summary and `latest.json`, and release its lock. The later cache and
checkpoint steps can then preserve successful dependency progress within the
330-minute job budget, including when a root did not finish. A runner loss or
an unresponsive process can still prevent those final steps.
