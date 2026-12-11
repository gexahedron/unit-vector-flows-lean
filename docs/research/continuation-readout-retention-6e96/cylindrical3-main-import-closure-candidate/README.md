# Inactive cylindrical3 source-closure controller

This candidate specializes the accepted compact closure controller `20daa778bc0b935944dc9c5f4cf2b69e3764b078`. It compares the actual cylindrical proof `6540fc04d579afebb498ac37bb09cf26bb2c489b` with current main `b5cb59147d861ab9f8d6bf99dbfcee63080e464b`. The intended validation ref remains absent; root review is required before activation.

The five fresh roots and their complete source hashes are pinned. All seven compiler, configuration, shared-driver and default-workflow files were independently fetched and are byte-identical. The accepted compact helper expected a historically reviewed default-workflow difference. This candidate instead requires equality of the two exact `e192af59` files; the full comparison and both pins remain explicit.

Complete immutable project trees were fetched with no truncation and reconstructed from Git tree serialization. The proof has 11,174 project files and current main 11,256. Exactly two inherited source paths differ: `ContinuationIdentityFace/Selected.lean` and `RelativeIdentityRegularity/SelectedIdentityAdoption.lean`. The five owned cylindrical roots are absent on main. The helper pins the two changed files' original/current object IDs and retains the requirement that neither is reachable from the five roots. That reachability check has not run yet.

The main advancement is peer PR256, closing its separate parameter-Fredholm work. This candidate preserves all peer changes, does not adopt its new theorems, and gives no credit for that action to #213. The whole-repository API compare was capped at 300 files and was not used as a complete inventory.

`PROVENANCE.json` records 13 once-only helper transformations and 7 once-only outer-workflow transformations. Both full inverses reproduce the accepted baseline, and the embedded helper is byte-identical to the standalone file. The two diffs show every changed line. The recursive import lexer, source/object/hash checks, root collision checks, clean-checkout gates and bounded summary output are unchanged.

No native Python AST, YAML/bash execution, Lean process, source-closure execution or activation is claimed. The workflow has only read permissions and emits a bounded closure summary; no artifact archive, full source graph, raw audit/index, inherited inventory, full job or checker stdout is published. Receipt and mathematical acceptance remain separate. The complete continuation sliced-inverse action remains Open.
