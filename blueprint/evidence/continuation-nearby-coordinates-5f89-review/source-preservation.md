# Source-preservation review for nearby continuation coordinates

Date: 2026-12-09. Status: accepted source preservation at the exact preparation
baseline below; final metadata/render integration is a separate review.

- Accepted proof: `95dbf685145cff27685b7b7686850f3c06427dc4`.
- Fresh main checked: `865466c3e74ad12c1d6324ebe893cc3ef743a424`.
- Full run: `48257053864`, attempt 1; original artifact `16262056007`.
- Original source-closure member SHA256:
  `218341c1c3f03cced85d411a3b7416a8ac2d7bddcfe23124e09bca9ddc770818`.
- Complete preservation receipt: `nearby-source-preservation-95dbf685.json`,
  SHA256 `24796ff9807ef63836667018940dde984402c7f34011ba347b8719b25ed631ca`.

## Source and controls checked

The original source-closure member was extracted unchanged from the successful
provider ZIP and checked against its original manifest. All 3,107 module
source SHA256 values and exact import headers match the accepted Git commit.
Traversal from the nineteen exact roots reaches precisely those modules, with
no missing or additional project module.

All 3,088 pre-existing dependency sources are byte-identical in the fresh main
commit. The nineteen new owned roots, including Audit, are exact accepted proof
bytes. All 3,107 source files are also materialized in the prepared integration
worktree and have the same accepted SHA256 values. This verifies the actual
working files, rather than relying solely on a branch label.

Ten common controls are identical across the proof commit, fresh main and
prepared worktree: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`,
`tools/lean/ci.py`, `tools/lean/lean_gate.py`, `.github/workflows/lean-ci.yml`,
`ci/lean/README.md`, `docs/build-cache.md`, `AGENTS.md`, and `JainFirst.lean`.
The proof contribution contains exactly twenty-eight additions relative to
its original claim baseline, with zero changes to pre-existing files. All
those additions were copied from their exact Git blobs. The reviewed C1
publisher was copied separately from
`c57f16fc987819adb053edacba3c5bf4faba15af`, with SHA256
`47f4fa8c8106085cda69f7a4260204267243bca63b0ee2844fdcefbc0f2dddba`.
It is publication tooling, outside the mathematical source closure.

At handoff, no tracked main file was modified: twenty-four additions were
visible as untracked files, while the repository's existing ignore rules hid
exactly the three scoped workflows and `CONTRACT.md`/`REVIEW.md`. Those five
approved files were still present with their exact source bytes; ignore rules
were not changed. The packet, later controller files and final reports are
root's separate integration work. The accepted source files need no edits.

## Peer and original-action preservation

The exact action object extracted from claim commit
`c7099105e040fffdc9cec1f1dc581f45bfb50505` agrees with both catalogue and live
records at the checked main commit. Its original action digest remains
`5bc3cab8a940c277c1005b93419b7e6800faef1ac9c0ef9116c839c18a9a76dc`.
The object-only snapshot SHA256 is
`88a3c1f3acd19a9a9dd7eea43302aa7748994c0a6f5f3a40f10514d3bfdc5bb0`.
All three original prerequisites are proved. The action itself remained Open
at this source-preparation handoff.

Since the preceding `10c31706` main baseline, the checked main adds only two
disjoint disc nonlinear sources and the peer residual publication receipt.
No existing Lean source, common control, mathematical metadata or frozen
layout changes. These peer additions are preserved by the fresh main tree;
the two source files were also explicitly materialized.

## Exact final-diff checks

The JSON receipt saves all 790 other active node digests, 228 protected record
Git blobs and the four generated-output baselines. Final review must preserve:

- Every other active action object, all existing dependency edges, and the
  original nearby statement, assumptions, title, grouping and prerequisite IDs.
- `frozen.json`, `frozen.lock.json`, `frozen_layout.json`, `layout_areas.json`,
  both page templates, mathematical references and archive records.
- Atomic/pruning history, original bundled inputs, coverage/decision records
  and all prior source-audit records and hashes. The manifest's optional new
  scoped attachment may be added without changing its historical fields.
- All accepted source and control bytes, the exact published packet inventory,
  and every peer path outside the explicitly reviewed metadata/documentation
  changes.

Only this action's status/files/evidence, its own source-audit attachment,
new accepted fingerprints, current counts, the scoped README/coordination text
and normal `index.html`/`dependency_graph.svg` output are expected to change.
`archived.html` and `bundled.html` should remain byte-identical. Use the normal
renderer without `--freeze` or `--relayout`. Keep new reports outside the exact
packet root. Preserve the proof, pinned C1 and all referenced historical source
Git objects for offline replay.

A later main advance needs a scoped supplement; root has reported the next
advance adds one unrelated Lean source and updates only a peer coordination
paragraph. That supplement and the final rendered diff are not asserted by
this earlier-baseline receipt. Source preservation carries the existing scoped
Lean evidence; it does not claim a new whole-integration compilation.
