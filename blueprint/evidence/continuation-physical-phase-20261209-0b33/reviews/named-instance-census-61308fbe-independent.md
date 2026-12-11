# Independent named-instance census at 61308fbe

Reviewer: `/root/claims_review`, 2026-12-09. Exact primary: `61308fbeed90c9589e59504b09ed2929e21b982b`. The unchanged equation adapter is blob `a64b31d1b66bba66cfd05ae608486bc31c8e0946`, read at immutable integration `3e094f469f34a9752325d24c7208335be3b15642`.

## Result

An independently executed census confirms exactly three omitted public definitions in `MovingContinuity.lean`, blob `74836154dbd6e7c4ae9af7e25c0b1f4dc2290027`, at lines 54, 58 and 62:

- `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedGroup`
- `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedSpace`
- `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityFeatureNormedSpace`

Each must enter both the required-public-head array with kind `definition` and the expanded-definition-body list. All three are public declarations under the module's public section. The `local` modifier controls instance activation; it does not make these named declarations private.

Their constant names are directly under `JainFirst.Unconditional.ContinuationPhysicalPhase`. Their module owner is `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity`; there is no extra `.MovingContinuity.` segment in the constant names.

| Scope | Owners | Required heads | Definitions / expanded bodies | Theorems | Inductives | Constructors |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 33 | **257** | **55** | 182 | 10 | 10 |
| Equation integration | 34 | **263** | **56** | 187 | 10 | 10 |
| Native core, unchanged | 12 | **49** | **7** | 42 | 0 | 0 |

## Independent checks

All 33 exact primary Git blobs were independently fetched as directory metadata and matched against the local Git objects read for this census. The companion JSON records every source pin, including the adapter.

A separate Python parser removes nested block comments, line comments and strings, tracks namespace/section visibility, and recognizes declaration modifiers and named-instance syntax. A second sweep accounts for every declaration-keyword line.

The primary contains **22 instance commands: three explicitly named and 19 anonymous**. The adapter adds **one anonymous instance**. There are also 13 commands activating existing local instances, which introduce no declarations. There are no unmatched scopes, unclassified declaration-keyword lines, additional named instances, or other declaration-generating command forms.

Every previously required head and expanded definition body remains present. The seven explicitly private helper theorems remain accounted for separately. The existing actual-origin scan already covers the three named instances; the omission affected their required public types and explicit body expansions.

## Acceptance and preservation

The correction must retain every old head/body, the native-core 49-head/7-body inventory and the complete actual-origin recursive-axiom checking logic. This review introduces no exclusion policy.

This is a source census, not a new Lean run or final compiled-type/proof acceptance. I contributed phase implementation, including MovingContinuity; this is an independently executed census cross-check, not a non-author mathematical acceptance review. No source, gate, action-status or historical-review changes were made by the check.
