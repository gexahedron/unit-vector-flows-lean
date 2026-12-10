# Compact-path arc metadata publisher: review packet

This tools-only packet recreates the already accepted target-only metadata
publication from immutable inputs. It does not execute Lean, merge a branch,
change proof sources or controllers, or substitute another acceptance gate.

The immutable candidate base is the reviewed publication base
`5407699b889da9a8896fc87f6ba8559024d188ba`; owned evidence overlays come only
from `ed18074cd2e3a05989641c40ef531eb3f5d6cae3`. The standard-archive parts
are explicitly sealed owned Git blobs, so no unrelated repository archives
need to be materialized. The optional larger donor packet is not republished:
automatic approval review rejected its opaque archive chunks. The complete
standard-run archive, readable provenance and original donor source references
remain available at the accepted immutable checkpoint. This publisher does not
attempt another transfer of the rejected packet. The final candidate tree
starts from the reviewed publication base, never from this tools branch.

## Root preparation after local metadata acceptance

Run the sealer only after accepting the final independent comparison JSON:

```bash
python3 -B /tmp/jain-e964-state/publication-tools-e964/seal-request.py \
  --repo /tmp/jain-e964-publish \
  --review /absolute/path/to/accepted-publication-comparison.json \
  --inputs /tmp/jain-e964-state \
  --payload-root /tmp/jain-e964-state/publication-tools-e964
```

The inputs directory must contain the existing reviewed updater, ancillary
helper, comparison checker, assembly specification, accepted payload and the
four files in `publication-doc-revisions/`. The sealer reads the candidate
without changing it. It rejects a nonmatching base, changed comparison inputs,
unexpected destination, oversized new overlay or request, or an already sealed
request. Its output lists the exact small files to upload under
`tools/publication/compact-path-arcs-e964/` on the separate tools branch
`codex/compact-path-arcs-metadata-publisher-e964`.

Do not upload the activating workflow until the immutable payload commit is
known and its complete request has been reviewed. Replace the two placeholders
in the `.yml.in` template with that full payload commit and the sealer's request
SHA256. Upload the resulting actual `.yml` as the final activation commit on
the exact tools branch. The workflow's `push` filter does not respond to other
branches or to later payload-only changes.

## Execution and publication guards

The workflow uses two separate sparse checkouts. Both use a fully pinned
official `actions/checkout` release with credential persistence disabled.
Only the final publish step receives the standard workflow token, with
`contents: write` as the only requested permission. The token is passed to Git
through process-local configuration, never printed, stored in a file, extracted
from another credential source, or sent to another host.

Preparation checks the immutable request and every tool/input SHA256 and Git
blob. It materializes the sealed literal sparse-file inventory; copies only
explicitly sealed owned evidence/documents; invokes the existing reviewed
ancillary helper and target-only updater; runs the unchanged blueprint builder
once; and runs the unchanged independent comparison against the same base.

Every changed file is required to match its locally accepted byte length,
SHA256 and Git blob. For `blueprint/index.html` only, comparison normalizes the
single parsed `data.meta.generated` field. The actual generated page is never
rewritten. Its timestamp must be timezone-aware UTC and lie between the
publisher's observed builder start and end times. Every other HTML byte,
including canonical embedded JSON formatting, remains guarded by its expected
normalized hashes. The comparison checker also validates all peer records,
historical audit fields, original mathematical statement, source hashes,
manuscript bytes, frozen graph geometry, template, controllers and counts.

Publication rechecks the prepared bytes, then checks the complete proposed Git
tree against the exact destination inventory. All changed entries must be
ordinary `100644` blobs, with only additions or modifications. The sole parent
must be the reviewed publication base. A temporary pre-push hook requires exactly one
ref update, the expected local commit, the exact new metadata branch, and an
advertised remote old object ID of all zeroes. A normal push supplies that old
ID to the server, so a concurrent branch creation is rejected atomically.
There is no force push, branch deletion, branch update fallback, or tools-branch
merge. A later rerun fails if the metadata branch already exists.

Because this repository ignores newly written validation evidence, the reviewed
inventory explicitly includes ignored untracked files within the two approved
owned evidence/document prefixes. Git staging uses `--force` only for the exact
sealed destination list; `.gitignore` and every outside-prefix path stay intact.
The independent comparator uses that same complete publication inventory.

The resulting branch is `codex/compact-path-arcs-metadata-e964`. Root must fetch
and independently compare its files, including the timestamp-normalized index,
before opening/merging the metadata PR. If main advances, no automatic rebase
or reconciliation is attempted: a newly reviewed immutable base and output
manifest are required.

## Primary-source semantics checked on 2026-12-10

- The repository's existing `continuation-finite-energy-metadata-publish-4210`
  worker uses the same normal-push/pre-push advertised-old-ID guard. Its workflow
  and script were read directly from the repository before drafting this packet.
- [Git's pre-push hook documentation](https://git-scm.com/docs/githooks#_pre_push)
  specifies the four hook fields, the all-zero remote ID for a missing ref, and
  that a nonzero hook exit aborts the push.
- [Git's pack protocol](https://git-scm.com/docs/gitprotocol-pack#_reference_update_request_and_packfile_transfer)
  defines creation using the zero old ID and requires the server to reject a
  reference whose old ID changed while the request was processed.
- [GitHub workflow permissions](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#permissions)
  states that unspecified permissions become `none` when permissions are
  explicitly listed.
- [GitHub workflow triggers](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow)
  states that a push made with `GITHUB_TOKEN` does not trigger another push
  workflow. Thus the metadata push does not recursively launch a Lean build.
- The official `actions/checkout` v4 tag and release page resolve v4.4.0 to
  `11d5960a326750d5838078e36cf38b85af677262`. Its pinned
  [source](https://github.com/actions/checkout/blob/11d5960a326750d5838078e36cf38b85af677262/src/git-source-provider.ts)
  uses the `blob:none` fetch filter for sparse checkouts and materializes needed
  blobs lazily.

## Validation boundary

Python AST parsing passed for both helpers. Bounded pure checks exercised
timestamp-only normalization against the actual existing page, rejection of a
naive timestamp and noncanonical JSON formatting, preservation of every other
HTML byte, and create-only hook acceptance/rejection. No builder, compiler,
candidate mutation or remote write was performed by this packet's author.
Independent review of the publisher and exact local candidate is still required
before activation.
