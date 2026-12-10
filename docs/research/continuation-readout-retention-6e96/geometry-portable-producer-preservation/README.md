# Geometry producer review and original cache-miss packet

This is a preservation checkpoint. The two review files and all six files in `cache-miss-run-48530196100-attempt1/` retain their exact original bytes. This note and `preservation-manifest.json` are separate derived records.

## Original portable producer review

`independent-producer-review.md` authenticates the original portable producer **48519516565/1**, job **149058269465**, orchestration **cd27057b6e64ab7b632ed7057a612cb6a896adb6**, proof source **2eef71941f43a71bb70310dc7609e95ff9e8cac7**. It reports PASS for the producer/source/workflow/run/artifact binding and the documented manual-restore route.

The companion `expected-checkpoint-constraints.json` states what the actual portable marker must later satisfy. It is **not** an inspected or reconstructed `checkpoint.json`. Portable archive bytes, the actual marker and inventory still require verification by the hosted consumer; current Lake/fresh-root/audit gates and independent mathematical acceptance remain separate. No portable archive was downloaded during this review.

## Original later cache miss

The original packet concerns [run 48530196100, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48530196100), job **149095308685**, orchestrator **a4d03e1f50b86201fc95da22fdb811ead7d459dd**, intended proof checkout **d80edaa713e4a0dbf202603a4e45513301485960**.

Its full original job log is **58,054 UTF-8 bytes**, SHA256 `9c843c69b1d8fe9df10e6ce952dd3568a10ec166a1badb58057889ffafa799ad`. It is preserved as one literal text file, without truncation, rewriting, redaction, or inserted separators.

At **2026-12-10T11:59:05.4231624Z**, restoration of the exact branch-local cache key failed with the configured fail-on-cache-miss guard. The build/fresh checks, collector, save, packaging and upload were skipped. The terminal artifact record lists zero artifacts. This run contributes no new Lean diagnostic, fresh result, or proof acceptance. These records do not establish why the earlier saved key was unavailable.

Both the earlier and terminal run API snapshots are preserved. The terminal jobs and artifacts API records remain separate exact original records. The packet's historical `workflow.yml` was independently matched to its immutable orchestration commit; it is an evidence copy under documentation, not an installed workflow or a modification of the new portable workflow draft.

## Integrity and scope

The manifest lists the byte count and SHA256 of each preserved original and of this derived note. Rehash the saved bytes directly; do not normalize JSON, whitespace, Unicode, terminal control sequences, or final newlines.

This checkpoint changes no mathematical source, active workflow, controller, contribution manifest, build cache, or production ref. It does not alter the portable workflow draft under independent review.
