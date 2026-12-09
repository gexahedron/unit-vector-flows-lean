# Local compiler checkpoint 3

This snapshot records dependency qualification and strict per-module compiler diagnostics. It does not mark the cylindrical comparison action complete. The complete scoped fresh audit and independent original-contract acceptance remain pending.

The snapshot was taken with the single compiler worker paused at a clean module boundary and its exclusive lock held. There are 103 passing compiler receipts, 2 latest failed receipts, and 6 blocked receipts from an earlier pass. 6 current-source owned modules have passed strict compilation; a full owned-root audit has not passed. The two latest owned failures concern sources which their authors have corrected since those receipts; their original diagnostics and source hashes are retained. The next run will retry those current sources.

`progress-summary.json` distinguishes each compiled source hash from the source bytes present at this snapshot. `receipts/` records the compiler, exact command, direct imported artifact identities, source and output hashes, exit status, stability check, and diagnostic log hash. `history/` retains superseded resource aborts and proof diagnostics. No binary artifacts are copied here.

## Qualification reconstruction

Start with `../checkpoint-2/qualification.json.gz`; verify both its compressed and decompressed hashes from `qualification-delta.json.gz`. Apply that delta's top-level operations: `remove` deletes a key; `replace` assigns the supplied value; `map-patch` removes the listed dictionary members and then assigns every member in `set`. Serialize with Python `json.dumps(value, indent=2, sort_keys=True) + "\n"`; its SHA-256 must equal `result_uncompressed_sha256`. This construction was checked byte-for-byte before writing the snapshot. The current qualification has 2923 project modules and 8290 external modules.

`runtime-qualification.json.gz` records a fresh check of all 18,209 present files/symlinks in the pinned official Lean release against the original authenticated archive inventory; the 52 listed omitted files are static archives/objects, auxiliary executables, or the unused makefile. This closes the earlier diagnostic-tooling question about builtin Lean/Std/Init and dynamic-runtime artifact identity.

`tooling/` contains the exact local diagnostic driver and source-header parser, including stricter receipt reuse checks. The driver's file-hash memoization data is deliberately absent: it is acceleration state, not acceptance evidence. The preserved scripts contain environment-specific paths. `source/` identifies all current owned sources and the contribution manifest at snapshot time. `manifest.json` binds every included file by hash and size.
