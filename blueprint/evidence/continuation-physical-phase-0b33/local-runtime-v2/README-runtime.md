# Disk-backed local diagnostic runtime

The official Lean4.36.0 Linux archive was downloaded once into a unique task-owned runtime cache, checked against its exact release SHA-256 and byte count, and minimally extracted. The real compiler hash and Lean/Lake versions were verified before use. The compressed archive was then removed. This is a local runtime cache and no Library items were created.

`qualified_diagnostic.py` rehashes the original historical producer receipts, exact sources, compiler/configuration, imported sources/objects, all six output facets and original logs before linking a dependency read-only into a private namespace. New source roots are compiled fresh with the unchanged repository lean_gate.py, one worker, warnings as errors and3000MiB. Exact prior fresh prerequisite receipts may be reused only after all inputs and outputs are revalidated. Original namespaces and gates are unchanged.

The scope is local source diagnostics only. Full hosted fresh-root compilation, exhaustive audit and independent original-contract review remain required. The runner is restored and syntax-checked; its presence is not itself a successful proof check. Exact per-source results are separate receipts.

Current source pin for the recovered checkout is8d97f174ae83909a0a607e1d7e922d0c77c52904. The canonical runtime directory is recorded in runtime-location.json, with /home/agent aliases. The compiler can be shared read-only by coordinated peers; all build outputs remain private.
