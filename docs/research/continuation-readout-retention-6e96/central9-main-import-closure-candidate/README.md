# Central accepted-source integration closure

This inactive read-only workflow compares the complete project import closure of accepted central proof 7d05e3a259c1c6c90c2f848733f22c1ad2f72386 against pinned main 95449711ad52a8c5c64f0ab22c7f789d4c35f41e. The accepted compiler run is 48704293853/1; the present job performs only a source comparison.

The source scanner and recursive import traversal are derived from the accepted component source-closure helper at 893606e95585f497c2c3c248abac579f0a432a43. The import scanner is byte-identical. DERIVATION.json records every bounded replacement and an exact whole-file inverse for the helper and outer workflow.

Every one of the fourteen accepted roots is SHA256-pinned. Eleven paths must be absent from pinned main; three already accepted owners must have identical Git blobs. Every reachable inherited project source must have the same Git blob in the accepted proof and main. The four known modified LevelClass sources have explicit before/after object pins and must be outside this closure. No count-only inventory is used as proof of absence.

All seven source controls are rehashed. Six compiler, package and build-driver controls must be byte-identical. The shared lean-ci.yml is separately pinned at its original 1810 digest and current e192 digest; this isolated workflow does not execute it, and the result states that difference explicitly. External package compatibility follows only from the unchanged toolchain, lakefile and locked manifest.

The workflow has contents:read permissions, checks out pinned main and fetches the one accepted proof commit at depth one. It runs no Lean or Lake command, accesses no compiler cache or receipt archive, and uploads no artifact. The complete derived import graph remains in process memory; only its hash, counts, bounded path classifications and control pins are printed.

Native syntax/execution checks were unavailable because the workspace is offline. No successful source-comparison result is claimed here. Root review and explicit activation of the unique validation branch are required before execution. This file does not authorize integration or merge.
