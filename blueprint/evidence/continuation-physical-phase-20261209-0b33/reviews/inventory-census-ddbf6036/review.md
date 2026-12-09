# Independent declaration census at ddbf6036

The only discrepancy in the complete primary expected-head inventory is `JainFirst.Unconditional.ContinuationPhysicalPhase.applies`. It comes from prose beginning “theorem applies” inside a documentation comment in NativeProbeContinuity.lean. It is not a declaration.

All 33 implementation source files were fetched at exact commit `ddbf6036f62f3bbdb49599f3d64e884da8930487`. Their Git blob identities and SHA256 hashes are in census.json. A lexer removed nested block comments, line comments and string contents while preserving JavaScript string positions and line numbers. Namespace and section tracking then recovered the fully qualified declarations and explicitly private helpers. The ten actual structure declarations each contribute their required `.mk` constructor.

| Inventory | Owners | Correct required heads | Definitions | Theorems | Inductives | Constructors |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 33 | 254 | 52 | 182 | 10 | 10 |
| Native core | 12 | 49 | 7 | 42 | 0 | 0 |
| Equation integration | 34 | 260 | 53 | 187 | 10 | 10 |

The primary and core inventories are from ddbf6036. The integration comparison adds the six exact adapter declarations from EquationPredecessor blob `a64b31d1b66bba66cfd05ae608486bc31c8e0946`, read at integration commit `d934c5ded8a9fbcb133a741775ee707a011f8649`, and compares with that pin's integration inventory. This is explicitly a comparison of the current primary declarations plus the unchanged pinned adapter, not a claim that the two source trees are byte-identical.

The comparison found no omitted explicit public declaration or required structure constructor, wrong owner, wrong audit kind, duplicate public head or namespace-scope error. Every declaration-keyword line outside comments and strings was accounted for. The implementation sources contain no export, macro, elaborator, initialization or deriving command that would introduce further explicitly named declarations through those mechanisms. Seven explicitly private helper theorems remain outside the required-public-head list; the unchanged compiled environment audit still must inspect them and all generated declarations.

The recommended repair removes only the comment-derived pseudo entry and updates the three inventories and associated counts consistently. It preserves all real entries and the exhaustive owner, public-export, type/body and axiom checks.

## Reproduction and limits

The supplied lexical-census.mjs reads a checkout directory passed as its first argument. It verifies all source and audit hashes against census.json before reporting the primary/core comparisons. An optional second checkout directory supplies the exact d934 adapter and integration audit. At the reviewed source it reports the single expected discrepancy and exits with diagnostic failure. The exact lexer and census algorithm was executed against all 33 fetched source strings during this review; the standalone Node wrapper was not run because the executor was unavailable.

This is a lexical source census, not a Lean parser/elaborator replay or an export-semantics proof. The counts concern explicit API declarations and required structure constructors. Generated projections, recursors and equation declarations remain the responsibility of the exhaustive compiled audit. Full fresh compiler receipts, successful exhaustive audits and final original-contract acceptance remain pending.
