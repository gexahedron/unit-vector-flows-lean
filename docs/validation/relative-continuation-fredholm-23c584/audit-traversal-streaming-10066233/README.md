# Complete-audit traversal and stdout repair

This is an implementation-author source record for candidate `10066233164c58fdcd22dc9ab9a2fa473f9743dc`, a two-file child of proof `1c566db1343f5259ceed9ced0279dd3fc16955f5`. It is not a compiler or proof acceptance receipt.

The actual 5d incremental build failed in the audit programs: MovingAudit exhausted interpreter memory before emitting records, while CompactAudit ended with a stack overflow after partial axiom/origin output. Their complete negative evidence is retained at `103dba8cc2db6bdc0f3c8cc6d9c5d0089383db61`. The partial buffered last row does not identify a throwing declaration.

The candidate replaces only the recursive indentation-erasure traversal, the success-message transport, and the stale Moving count guard. Its explicit post-order stack reconstructs the exact old Format tree: leaves and group/tag fields are retained; only nest nodes are dropped; left/right append order is unchanged. For finite input, pending weight 2 per unvisited Format node plus 1 per reconstruction frame strictly decreases. Impossible stack shapes fail with an explicit error. The original repr and pretty calls are unchanged, preserving all complete type text, including the three repeated RawSection/Moving heads.

Each audit opens the actual Linux process stdout through `IO.FS.Handle.mk "/dev/stdout" .append`, writes the complete original tagged record, and flushes it. This bypasses Lean's normal isolated Stream buffers. It is intentionally Linux-specific and fails closed if unavailable; no alternate file or truncated fallback exists. All success logInfo calls are removed so Lake's raw and JSON paths are not mixed. The unchanged native receiver already accepts bare tags and Compact's complete multiline TYPE payload.

MovingAudit's existing table has 30 required heads. Its final guard and error message still said 29; both now say 30. All 70 checks, 67 distinct heads, 3 definition bodies, 38 origin checks, 43 roots, full private/generated inventories, and Std3 enforcement remain required. No resource budget, proof statement, implementation source, controller, manifest, or receiver code changes.

`exact-inverse.json` records every literal source substitution; reversing them recovers the complete old files exactly. `author-review.json` records the traversal invariant, pinned primary source references, remote readback hashes, and the explicit execution boundary.

The full native fresh gate is still required. This minimal change does not establish that remaining repr/pretty internals cannot exhaust a resource; no partial output or failed run is acceptance.
