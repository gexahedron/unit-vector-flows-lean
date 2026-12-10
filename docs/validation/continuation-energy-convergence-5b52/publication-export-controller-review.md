# Inactive hosted publication exporter candidate

This is source preparation only. It does not assert successful Lean evidence,
independent original-contract acceptance, publication, or execution of this
controller. No enabled request is included.

## Purpose and exact scope

The new workflow is restricted to
`codex/continuation-energy-blueprint-publication-20261210-5b52`.
Its worker runs the already reviewed, checksum-pinned publisher on the complete
clean checkout of the exact event commit. The publisher retains its complete
durable artifact verification, original-state contract acceptance, conservative
all-existing-project-source comparison, bounded target-only metadata update,
frozen-position and surviving-edge preservation, and unchanged normal builder.

The exporter delegates those mathematical/evidence checks to that exact
publisher. It does not replace them with source pins or a clean merge result.
It never runs Lean or independently grants mathematical acceptance.

## Required activation

An explicit enabled request must bind the exact single controller-parent commit,
the exporter and workflow SHA256 values, the fixed publisher SHA256, the already
durable verification and independently accepted contract paths and hashes, the
exact proof head, checked integration and base, original run/attempt/artifact,
original ZIP and inner-tar hashes, and a new owned output directory.

The single activation commit may add or modify only the request, exporter and
its own workflow. The reviewed publisher, accepted evidence and mathematical
contract must already be tracked in the parent. The complete accepted checked
merge must already be present in the checkout's Git history/object database;
the worker does not silently fetch missing objects. The proof head must be an
ancestor of the parent. Every publisher source/control/evidence compatibility
check is still performed against the actual activation HEAD.

The disabled template is intentionally incomplete. Missing, disabled, duplicate-
key, placeholder or scope-mismatched requests fail before any publisher
subprocess or network operation. Saving this candidate on another branch cannot
activate its branch-specific workflow.

## Execution and token separation

`--prepare` requires a completely clean checkout, including no ignored
working files or staged changes. It independently checks the exact GitHub
repository, branch, event, workflow SHA/ref, source parent and control bytes.
It rejects GitHub token environment variables. It executes only the pinned
publisher with its exact accepted inputs and `--apply`. The publisher's
normal builder remains unchanged and its rollback is preserved.

Preparation must yield exactly these eight changed tracked files:

- blueprint/milestones.json
- blueprint/atomic/catalogue.json
- blueprint/evidence/complete-source-audit.json
- blueprint/frozen.json
- blueprint/frozen_layout.json
- blueprint/frozen.lock.json
- blueprint/index.html
- blueprint/dependency_graph.svg

It also yields exactly four new files in the requested owned evidence directory:
`original-action.json`, `structural-revision.json`, `publication.json` and `build.log`.
All twelve must be non-executable regular files, with no symbolic-link paths.
They are sealed before export with byte counts, SHA256 and full Git blob SHA1.
Each file is at most 64 MiB, the complete twelve-file set at most 128 MiB.

`--export` is the only step receiving the scoped GitHub token. It rechecks
the entire request/control/source context, exact twelve-path working diff,
publisher report, sealed inventory and original Git refs. It then POSTs only to
the fixed repository's `git/blobs` endpoint. Each payload is one complete
file, with no chunking or invented binary data. Returned Git identities must
equal the locally computed content-addressed identities. Partial progress is
recorded after each successful immutable-blob creation.

The workflow defaults to contents:read and grants contents:write only to this
isolated worker job. Checkout does not persist credentials; the publisher
subprocess receives no token. The worker never creates trees, commits, refs,
pull requests, dispatches or acceptance statuses.

## Handoff and limitations

The artifact retains the publisher stdout/stderr, exact publication report,
sealed inventory, partial progress and complete export receipt. The final receipt
names all twelve original repository-relative paths and their verified bytes,
hashes and returned immutable blob identities. It separately binds the accepted
contract and the receiver's mechanical verification report.

Root must review that receipt and attach the twelve blobs at their exact paths
to the exact metadata-base commit. Applying them to a different, later base would
require a new accepted publication execution, because peer metadata may have
changed. No unreferenced blob or successful exporter run alone counts as durable
publication. This candidate has not yet been syntax-tested or executed; the
separate successful tooling run covered the receiver and publisher, not this
new wrapper.
