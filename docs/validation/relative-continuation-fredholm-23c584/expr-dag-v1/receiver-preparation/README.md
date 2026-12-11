# Inactive lossless expression decoder preparation

This checkpoint implements only the receiver-side `lean-expr-dag-v1` protocol and its focused tests. It is not an enabled receiver, accepted evidence packet, proof producer, or publication request.

The frozen grammar is `3587a02ed07804e100b3e2855dfe5e1cca7bf30c`, with the author's explicit closed-bound-variable clarification. The independent portable fixture bytes are copied unchanged from `0bc1391d027bb10007f6d70947012036eb79a238`: SHA256 `4985f06f2947e3a4cdbc35c84783ad8d7068339135f2222eca272f92470aeaad`.

## Preserved gates

The complete existing provider, archive/member, single-baseline, fresh-output/import, source/compiler, actual-origin, recursive Std3, 43-root, 50-source, 70-check/67-head and three-body gates remain. All old forty receiver test methods are retained; their successful type fixtures now contain complete DAGs. The publisher's existing thirty-nine tests are unchanged and reuse those six-format fixtures.

## Exact representation

Every prior type-bearing record is still required. The decoder validates all forty tagged constructors, exact scalar/list/pair fields, numeric node references, arbitrary canonical Nat/Int decimal strings, Unicode scalar strings, ordered duplicate metadata entries, complete SourceInfo and Substring.Raw carriers, typed backward references, unique rows, root reachability and deterministic DFS postorder. It rejects free/meta/sorry expressions and loose bound variables. Nodes plus child references must remain within the shared one-million-work necessary bound.

The original complete type/body strings and raw spans remain unchanged in evidence. The decoder reconstructs their full tagged graphs in linear space and compares complete canonical graph data. Its structural hash is supplementary. It does not expand shared expressions into repeated trees, erase binder names or metadata, normalize let flags, or use a pretty-printer/fingerprint as contract evidence. JSON key order and equivalent Unicode escaping do not change graph equality; literal ellipsis text remains data.

## Execution boundary

There are sixty-three receiver test methods: forty retained tests, twenty-two focused graph tests, and one regression method exercising all eighty-six independent portable accept/reject fixtures. The new Python code and tests have **not run in the unavailable local environment**. The authorized isolated hosted smoke may run them from these exact bytes before any full proof gate.

This is an early inactive code-review checkpoint. The canonical four-review-row synthetic request remains disabled; only its type-format descriptions change here. Its historical source/auditor pins and the old publisher control pins are not a coherent new producer binding. The final inventory, six auditor hashes, receiver/publisher pin chain and separately disabled actual request will be bound to the eventual combined source in a reviewed successor. All historical failed requests are untouched.
