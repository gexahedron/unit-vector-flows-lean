# Checked integration source closure

The static integration guard passes for the commits below. **This is a source/configuration comparison, not compiler evidence or mathematical acceptance.** It supersedes the provisional inventory of the older PR checkout. The closure was regenerated from the actual checked integration's Git blobs before comparison with newer main.

| Role | Commit |
| --- | --- |
| Checked integration | `ccb68737e5353710076694ebb8aa0384bd033a15` |
| Checked first parent | `15ab79400408844e36a9c1c1e5d306467242c9cd` |
| Checked PR source | `a549e8f2c32284b764b2d215a8ae4e3f42ffc31a` |
| Compared main | `c4d5d0a6f970e8eb235b4dfe2b2f0e65c393d05f` |

The integration has exactly the stated base and PR parents, and compared main descends from the checked base. The comparison is bound to this main SHA; it must be repeated if main advances before merging.

## Result

`source-closure.json` records all eight roots, every transitively imported local `JainFirst` source path and SHA256, explicit external imports, configuration and evidence-infrastructure hashes, and the complete comparison result.

- Seven implementation roots reach **2,908 modules**. Including Audit gives **2,909 modules**: eight owned roots and **2,901 inherited project modules**.
- All **2,901 inherited sources** have exactly the checked integration bytes on compared main. All **eight owned sources** match the checked PR content and are expected additions absent from main.
- The **three configuration files** match on checked integration, compared main and the PR. Both inherited evidence helpers are unchanged on main; the other four evidence-infrastructure files are exact PR additions. No guarded infrastructure difference was found.
- A second traversal of a virtual source tree consisting of compared main plus the eight exact owned sources reproduces the **same 2,909 paths and every source hash**. Its external import frontier also matches; no repository path corresponding to an external frontier module changed.
- The closure contains **13,408 deduplicated direct import edges** and **1,081 explicitly imported external modules** at its boundary. External package dependencies are not traversed or authenticated.

Reconstructing the earlier setup-check commit `81cac9697336b8ab68370bfca10fd9e54d652885` reproduces its recorded 2,908-module implementation closure and the same module set. Only `Consumer.lean` and `SelectedRelativeApplication.lean` changed hashes. `ContinuationChartCaps` was already transitive before its direct import-all declaration; all three configuration hashes are unchanged. Audit adds only itself. The earlier setup-check's SHA256 and owned-source/configuration bindings are recorded in the JSON. Its blocked local compiler status supplies no validation.

## Independent method

The one-off readers use Python's standard library and Git plumbing. They do not import the CI driver, invoke Lean, inspect compiled caches, merge branches or download dependencies. Regular committed files are read with `git ls-tree` and `git cat-file --batch`; each blob is checked against its Git identifier and its exact bytes are hashed with SHA256. The final inventory reads the integration tree directly, independently of the older working checkout.

The import reader removes nested block and line comments while preserving strings and line boundaries, then reads only the initial Lean header. It accepts `public`/`meta` imports and `import all`, skips `module`/`prelude`, deduplicates imports, and rejects malformed imports or unsupported names. Every `JainFirst` import is traversed in the same committed tree; missing or nonregular sources fail. External namespaces are recorded as a frontier. This is a static source closure, with no claim about dynamic source loading or complete external-package closure.

The task-local analysis helpers are `source_closure_snapshot.py` and `source_closure_guard.py` under `/workspace/scratch/7ecde610e711/lean-build/`; their exact paths and SHA256 values are recorded in the JSON. They are not new repository build infrastructure.

## Before merging

Refresh main immediately before merge. If its SHA changes, rerun the guard with that exact SHA and the same checked integration and PR source. Require unchanged relevant sources, configuration and evidence infrastructure; relevant drift requires refreshed closure and validation. Unrelated additive peer sources outside the actual closure may proceed. Preserve the eight checked owned sources in the final merge, including when the PR subsequently adds evidence or blueprint documentation.

Keep this result separate from original artifact verification, fresh owned-root compiler receipts, exhaustive origin/axiom audit, dependency provenance and mathematical original-contract review. It neither supplies those checks nor removes the inherited selected-family prerequisite. No compiler, cache mutation, commit or publication was performed to generate this inventory.
