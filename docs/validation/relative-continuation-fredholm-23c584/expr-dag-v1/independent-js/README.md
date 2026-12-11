# Independent expression graph validation

These pure JavaScript sources implement an independent reader of the frozen `lean-expr-dag-v1` grammar at commit `3587a02ed07804e100b3e2855dfe5e1cca7bf30c`. The validator and tests were evaluated together in the code-mode V8 runtime: **90 of 90 checks passed**. The 86 portable fixtures are preserved separately for the receiver's Python implementation.

The reader rejects duplicate JSON keys, noninteger or inexact node indexes, malformed constructor fields, wrong-category or forward references, cycles, unreachable nodes, duplicate structural rows, noncanonical traversal order, free/metavariables, `sorryAx`, loose bound variables and invalid Unicode scalars. All semantic integer payloads remain exact decimal strings. Ordered duplicate metadata entries and raw source positions are retained.

Positive cases exercise every allowed constructor, all binder annotations, large integers, literal ellipsis text, source metadata and a graph with 10,000 levels of shared applications. Negative and distinction cases cover omission, malformed input, binder names, source positions and `let` flags. The shared graph is checked without expansion into its exponentially larger tree.

Evaluate `validate-expr-dag.js` followed by `test-expr-dag.js`, then call `testExprDagValidator()`. `validateExprDag(text)` returns the parsed complete graph and its canonical structural representation. It does not typecheck a Lean expression. Fresh compilation, exact source bindings, recursive axiom checks and independent mathematical review remain required.
