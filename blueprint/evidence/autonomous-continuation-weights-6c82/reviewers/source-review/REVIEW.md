# Minimal verifier migration for the audit-formatting-only proof revision

## Source-review verdict

The header-preserving dependency inference is sound. It does not require a newly fabricated query receipt or a rewrite of any old receipt. Actual proof/evidence acceptance remains false until the new producer completes and its real packet passes all gates.

The new proof is `64249185c6924e54ab153103e1688ec4a5a0ea0d`, tree `7d1726b6d7281e35fbdc07643c663a1911e01eef`. The exact Audit SHA256 is `1d1560326ea8f9681db37a578577f75a1f37a315f8f7428b68713466514ca4e1`.

The original native-query receipt stays byte-identical at SHA256 `a3a602c92c8872a76615f2c6b49817abc8f9447177f09d6e0d32f8a2b2d52623`. Its `proof_commit`, source hashes, raw commands, stdout, stderr, and exit codes remain attributed to `3f924377866a9811ab9d4de8891e681ade14f1e9`.

## Why the import-name inference is valid

At the exact Lean 4.36 compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the `--src-deps` branch in [Lean/Shell.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Shell.lean) calls `Elab.printImportSrcs`. In [Lean/Elab/Import.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/Import.lean), this obtains the source search path, calls `parseImports`, and resolves every imported module. `parseImports` obtains the imports from `Parser.parseHeader`; it does not elaborate the declaration body. [Lean/Parser/Module.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Module.lean) parses the module header using the initial parser environment.

The new helper explicitly verifies the original proof tree; byte identity of all seven implementation files and build controls between the original and new proof; the exact separately reviewed old/new Audit hashes; and byte identity of the complete module/import prefix before the fixed first module-documentation boundary. The new private helper lies after that prefix. Each original native-query source hash is also checked against its original Git object.

Only the expected imported module names are carried forward. A separate small map contains those names together with the actual new source hashes obtained by the unchanged source reviewer. The original discovery object is never edited. This is recorded as a header-preserving inference and not as a native query performed at the new proof. It does not claim that the earlier absolute source paths are current.

The new authenticated controller still executes actual native source qualification for all 1802 current source files. Those actual source hashes, Git blobs and project-import sets must match the independently constructed expectations. The compiler identity, package source lock and build controls remain pinned. Fresh compilation and all resulting binary/import evidence are evaluated independently of the old query receipt.

## Exact changed checker surface

`base-review-compact.py` is a separate copy. Only its `PROOF_HEAD`, `PROOF_TREE`, and `AUDIT_HASH` assignments change. Its SHA256 is `3d69f4fa269ac74c51b0f31ec192c1293abcdcc363c005e84eff737b5c2e90df`. All function and class ASTs are identical to the frozen original. The original base file is untouched.

In the direct adapter, `verify_common`, all archive-validation functions, `primary_auth`, and `verify_cache_coverage` retain identical ASTs. Changes are confined to source/release constants, the new `verify_audit_rendering_transition` helper, explicit transfer checks in `verify_qualification`, and their orchestration/reporting in `main`. The complete fresh eight-root, all 48 output companions, stable native imports, exact compiler invocation, actual-origin, private/generated declaration, 21 full-type, and allowed-axiom gates remain unchanged.

The current bounded-cache fallback has the same original zero-or-three native qualification protocol: exit three is admitted only for the exact observed eleven-module frontier, its thirty-three-module reverse closure, and complete six-companion inventories for the remaining 1766 modules. Exit zero must cover all 1799. All of these original function bodies are unchanged. The failed warm route's extra exact-cache receipt, three extra required steps and mandatory-exit-zero condition have been removed; that failed route is preserved under `verifier-warm-rejected`, with no artifact acceptance.

## Actual bounded release binding

The current controller is `744c6536cb06e1efc184e710bc6bf053339de66e`, tree `960ff04676faa3ea55f2ec326a3bb76d97f3edba`, parent `999c287f334063426a6133a1c684ef215cc44d09`; run `48219482730`, attempt 1; workflow `446290296`; job `148015680289`. Actual saved primary metadata establishes these identities; the observed run was in progress. No actual artifact has been accepted.

The bound adapter SHA256 is `90ffb5cdba3ad803dcf2d8485ba186ec40cf83c47bdbd545e7493559980e9fb2`. The `release-binding-review.json` records that only RELEASE changed from unbound `563a0d2c48b70c74b2613c6debc48cf2a36104b34ffc0cc5eb3c0fb2b49e153c`. All functions, classes and other constants remained identical. The bound diff is `direct-checkpoint-review-compact.bound.patch`.

The base remains the separate three-constant copy at SHA256 `3d69f4fa269ac74c51b0f31ec192c1293abcdcc363c005e84eff737b5c2e90df`. Original reviewer files and the original native query receipt remain untouched. No remote publication or actual packet acceptance is performed by this preparation.
