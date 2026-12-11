# Retained-target repair 4: direct coefficient branch reduction

This isolated research candidate addresses the actual deterministic `whnf` timeout in `exists_restrictedAutonomousRealization` at proof `35e5cbe9876e9ec9f80e9ef29424b652d4c452a1` (run `48771388056/1`, job `149936116163`). The other original error is the downstream missing private theorem; no warnings were emitted.

Only two local proof endings change. Each unfolds its actual continuation coefficient and reduces the original/restricted radius conditionals using the already proved membership facts. This avoids invoking whole-record simplification of `S` and `withSmallerRadius`. Their true branches retain the original tube, frame and actual Hamiltonian/complex-structure expressions.

All nine written declaration headers, the four data-definition bodies, named instances, public consumers, options and budgets are unchanged. There are no new helpers, assumptions or audit-inventory changes. The original 12,000,000-heartbeat limit remains.

The actual timeout identifies the declaration, not its slowest tactic. This is a proposed proof simplification, not a measured performance result. No Lean/native execution or acceptance is claimed. The exact five-root build and exhaustive actual-contract gates remain necessary.

`REPAIR.json` includes the complete before/after blocks and contract comparisons. `PRIMARY-INPUTS.json` pins the actual definitions; `SOURCE.diff` is the bounded delta. The two selected diagnostic files are exact copies of public checkpoint `d49de348881031950f45b968b9672e11fc7e3b41`.
