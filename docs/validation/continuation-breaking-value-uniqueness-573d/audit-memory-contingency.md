# Contingency: bounded-memory complete expression reporting

No implementation change is proposed at this point. The final explicit
OS-handle reporter has not yet produced a completed run, so there is no
observed failing declaration or evidence that one expression, rather than
buffered aggregate output, needs a different representation.

If a later streamed run identifies one large raw `repr Expr` row as the
remaining bottleneck, the appropriate presentation repair is a lossless node
table with explicit root references. Lean expression terms are shared graphs;
printing a tree can repeat the same shared subexpression many times. A node
table can preserve every constructor, name, universe level, literal, binder
annotation, metadata field and child reference without expanding repeated
subtrees. Stream nodes in a deterministic traversal and keep only a memo of
visited nodes; do not retain all completed strings in a message buffer.

Any implementation would need a separate exact review. It should:

- Preserve all current actual-origin inventory, field-kind, closed-expression,
  required-public-head, expanded-contract and recursive three-axiom checks.
- Emit a complete graph root for every presently required type and body, with
  every referenced node present and every constructor field represented.
- Avoid using a semantic or alpha-equivalence map as a lossless identity map
  unless binder names and metadata are independently preserved. Ordinary
  expression equality APIs may intentionally ignore presentation details.
- Emit nodes or bounded chunks directly through the OS output handle; a
  giant JSON line containing the whole graph would reintroduce a peak heap.
- Update the independent parser to require a complete, well-founded graph,
  exact roots for the full declaration inventory and full payload digests.
  A hash or node count alone is not a substitute for the expression.
- Keep the human-readable public types and the original-contract review
  available. If pretty printing itself is the bottleneck, changing only the
  raw representation would not fix it; any alternative complete readable
  representation must be reviewed explicitly rather than silently truncating
  proof terms or replacing bodies by summaries.

No existing type, body or proof should be omitted merely to make reporting
fit memory. No mathematical theorem, field or upstream prerequisite should
change. Diagnose from real streamed progress first; the already reviewed
OS-handle transport is the next experiment, and no extra Lean run is warranted
just for this contingency note.
