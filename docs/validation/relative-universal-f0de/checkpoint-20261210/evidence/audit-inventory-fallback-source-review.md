# Inventory fallback: pinned Lean 4.36 source review

**A name-index inventory is feasible without changing the owned declaration contract. It is a fallback design only. The source does not establish that the present ConstantInfo fold caused the memory failure.**

No active Audit, implementation, manifest, controller, index or compiler option was changed for this review. No Lean run occurred. The fresh streamed PHASE output should determine whether inventory is the failing stage before any implementation.

Pinned source: Lean `v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

## What the existing code actually does

`Environment.constants` projects `env.toKernelEnv.constants`, and `toKernelEnv` is `env.checked.get`. The public `Environment.const2ModIdx` accessor also projects from `toKernelEnv`. Consequently, replacing the map being folded does **not** remove the checked-environment task barrier. [Environment source](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean)

`SMap.fold` folds the imported HashMap followed by the local persistent map. Imported ConstantInfo objects are already inserted by `finalizeImport`; the fold does not explicitly deserialize each proof or traverse each type/body. A names-only pass avoids passing unrelated ConstantInfo values to the callback and avoids the old per-name ownership lookup, but a lower peak-memory requirement has not been demonstrated. [SMap source](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Data/SMap.lean)

## Exact index and membership facts

| Pinned API or invariant | Consequence |
| --- | --- |
| ModuleData.constNames equals constants.map name; Environment.lean 114–120 | The import record already exposes the complete kernel-name list. |
| finalizeImport inserts every constName into const2ModIdx, and also inserts extraConstNames; 2697–2712 | The name index covers imported kernel declarations but additionally contains compiler-only names. |
| Kernel.Environment.const2ModIdx documentation; 234–243 | Some indexed names are invisible to the kernel/elaborator and must be excluded. |
| getModuleIdxFor? reads the eager imported base index; 994–996 | Actual ownership is module provenance, not namespace spelling. |
| mainModule? selects private data for importAll; 2393–2398 | The existing direct import-all guards retain private and generated kernel declarations from the owned modules. |
| fullEnv.contains defaults skipRealize=true; 1299–1307 | This is current-branch existence, not a universally identical view of all checked declarations. |
| SMap.contains checks map membership; SMap.lean 72–74 | Kernel-domain membership can be tested for owned names without folding all ConstantInfo values. |

All source snippets and exact blob identities are saved in `audit-inventory-fallback-pinned-sources.json`.

## Requested name-index design

The intended small replacement has this form; this is an uncompiled API sketch, not an activation patch:

```lean
let namesByOrigin : Std.HashMap Name (Array Name) :=
  fullEnv.const2ModIdx.fold (init := {}) fun buckets name idx ↦
    let owner := fullEnv.header.moduleNames[idx.toNat]!
    if ownerSet.contains owner then
      if fullEnv.contains name then
        buckets.insert owner ((buckets.getD owner #[]).push name)
      else buckets
    else buckets
```

`Std.HashMap.fold` has exactly the callback shape `σ → Name → ModuleIdx → σ` required here. The explicit nested condition performs the owner check before any declaration existence lookup. Every later per-owner sort, head/public/kind guard, actual-info lookup, recursive axiom check, complete type payload and final count remains untouched.

For the current Audit boundary, all six (later seven) owners are imported implementation modules, and the local Audit helpers belong to the current Audit module. Imported private/generated declarations are already present in the private base. The map therefore retains every owned imported kernel name and removes IR-only extras.

### Precise equivalence argument and its limit

Let K be the key set of the checked ConstantInfo map used by the original fold, and let O(n) be the original getModuleIdxFor? result. The original inventory for owner m is:

`{ n ∈ K | O(n) = some index(m) }`.

Import construction gives every imported kernel name an index, and the index is preserved when local declarations are added. For an already-imported owned kernel name, private-base membership and checked-kernel membership agree. Thus every original owned name is visited and retained by the proposed index fold. Conversely, an indexed name belonging to an owned module and present in that private base is an imported kernel declaration, so it occurs in the original fold. Compiler-only entries fail membership. Kernel names are unique, and the unchanged qsort restores the same per-owner ordering.

This is a source-level argument for the actual imported-owner boundary, **not** a theorem that `fullEnv.contains n` equals `fullEnv.constants.contains n` in every asynchronous environment. The checked environment may include declarations realized on other branches; contains deliberately defaults to skipping the all-realizations fallback. Do not erase that distinction in a generic implementation or report.

### Stronger literal-domain variant

If the implementation is to match the original checked domain directly, filter owned index entries with:

```lean
fullEnv.constants.contains name
```

instead of `fullEnv.contains name`. Bind the checked constants map once if needed. This performs key membership only, preserves the original K literally, and retains the same checked-task barrier that the old code already has. It avoids relying on current-branch membership agreement.

Any claimed agreement of the imported base and checked ownership maps must retain the pinned invariant that getModuleIdxFor? concerns imported constants; current-module async constants have no imported owner. If desired, an additional guard can compare the candidate index with getModuleIdxFor? for owned names and fail on disagreement. No predicate based on private-name spelling, declaration prefix, visibility alone, or a required-head shortlist is an acceptable replacement for actual ownership.

## A narrower public-API alternative

There is also an existing per-owner route that avoids scanning the global name index:

1. Resolve each exact owner with `fullEnv.getModuleIdx? owner`.
2. Read `fullEnv.header.moduleData[idx.toNat].constNames`.
3. Retain only names whose actual `getModuleIdxFor?` is that same index and whose kernel membership is present.
4. Keep the existing nonempty, direct-public-import, direct-import-all, unique-owner and all subsequent checks.

The header is read from eager base data. Its module array indices agree with ModuleIdx, and finalizeImport uses those same moduleData arrays to construct the constant map and ownership map. The ownership filter matters because duplicate/subsuming declarations can be encountered during imports; selecting names merely from a module's serialized list would not itself prove actual ownership.

This alternative is bounded by the owned module-name arrays, but it requires its own exact-diff and source review. If it uses current-branch contains to avoid the checked barrier, the imported-owner caveat above remains. If the goal is literal checked-domain equivalence for every possible realized indexed name, the global index plus checked-key membership is the safer general formulation.

## Preserved acceptance boundary

No fallback may change the six/seven origin set, twenty/twenty-four required heads, mandatory constructor/body payloads, private/generated inventory, recursive three-axiom guard, raw full expressions, common checker or -M6000.

The inventory phase markers are diagnostics. Fresh elaboration, complete emitted inventory and type/body records, final counts and independent acceptance remain required. Neither this design nor a successful implementation-only run grants Audit acceptance.

## Saved source evidence

`audit-inventory-fallback-pinned-sources.json` — SHA256
`f4e1748cb835c39d73faf16bb914889d71bfa55da8b29ccb1df2710f3f9df1cf`.

It binds Environment.lean `1dc15fcc135f8898ece3bf5e31cad04235268585`, SMap.lean `d33b7e5f50662c7f54ec96cb02a1f246f0bf311f`, HashMap.Basic `05c1543db5d9be997bf7b0682d0ee7ebe30cf358`, DHashMap.Basic `539fba70eac1adac665bcce8b9c44b227da2bee5`, and CollectAxioms.lean `e789f33849debe5cc1f1d9bc60aa3e54a56df0d9` at the pinned compiler commit.
