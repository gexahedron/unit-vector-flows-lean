# Correction: explicitly named local instances belong in the required inventory

The first source census correctly identified the documentation-derived phantom name `ContinuationPhysicalPhase.applies`, but its parser did not recognize `instance` declaration commands. Its claim that no explicitly named public declaration was omitted was therefore too broad. This packet preserves that historical report and supplies an explicit correction.

## Exact source scope

The primary scan covers all 33 implementation owners at `61308fbeed90c9589e59504b09ed2929e21b982b`. The adapter is the unchanged `EquationPredecessor.lean` blob `a64b31d1b66bba66cfd05ae608486bc31c8e0946`, read from integration `1cc2a9dfa125af99febb8852962ba3a5eb546afd`. The baseline primary and integration audit blobs are recorded in `census.json`.

A fresh scan found exactly three omitted explicitly named declarations, all in `MovingContinuity.lean`:

| Declaration | Original line | Required kind |
| --- | ---: | --- |
| `movingContinuityBaseNormedGroup` | 54 | definition |
| `movingContinuityBaseNormedSpace` | 58 | definition |
| `movingContinuityFeatureNormedSpace` | 62 | definition |

These are existing data-bearing normed-group or normed-space instances. Their declarations and mathematical content are unchanged. The scan records 22 primary instance commands: these three named instances and 19 anonymous instances. The adapter has one further anonymous instance.

## Corrected audit inputs

| Scope | Implementation owners | Required heads | Definitions / expanded bodies | Theorems | Inductives | Constructors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Primary | 33 | 257 | 55 | 182 | 10 | 10 |
| Selected-predecessor integration | 34 | 263 | 56 | 187 | 10 | 10 |
| Native core | 12 | 49 | 7 | 42 | 0 | 0 |

All three names are added to both required-head arrays and both expanded-definition lists. The primary and integration guards are updated to 257 and 263. No actual declaration is removed. No assumption, theorem body, implementation import, source gauge, family, radius, or norm is changed by this correction.

The complete checking tail of each audit, beginning with the contract-list verification loop, remains byte-identical to its prior source. Its SHA256 is `27c73ecdb4461600c4901c51904814c4a401422f8f103d1d689d2b9d0fa5fbff`. Export checks, complete type/body rendering, actual-origin enumeration, and recursive allowed-axiom checks are preserved. The exhaustive actual-owner scan already covered the three instances, together with anonymous instances, generated declarations and private helpers; this correction also makes them explicit required public definitions with rendered bodies.

Prepared source/count deltas were saved at `f7232fb9626cd10f4c1d4e888b5e8d6cd44bfaa4`:

- Primary audit blob: `7a0b4583cc1e1f7b5b39a18e08b5c11def69d88f`.
- Integration audit blob: `c883a7d04c4c77bd67bbf32eb033cb4028b0cba3`.
- Current contract documentation blob: `07f9d41a538b3021b92ef918a0edda08e7530559`.
- Integration helper count-only delta: `99138ba35ce3f6ca05f03dcb5ed480d4a0051f75`.
- Integration workflow label-only delta: `9e5ae7424f11c970f9db9f038bbf6095e2ed9ab2`.

Every integration helper function body is unchanged. The helper's three count constants become 263 heads, 56 expanded contracts, and 56 definition-kind rows. The primary full evidence helper has no hardcoded full-head/body counts; its existing plan/checker remains unchanged. Both root manifests and the 12-owner/49-head native-core audit and metadata remain unchanged.

## Reproduction and independent check

The revised scanner removes nested Lean block comments, line comments, normal escaped strings and raw strings while preserving source line positions. It tracks namespace/section scopes, recognizes the relevant declaration modifiers and `instance` commands, handles optional priority clauses, and records instance-attribute commands separately. Every declaration-keyword line in the pinned files is accounted for. The semantic kind of each named instance is reviewed explicitly; an unknown named instance causes an error instead of being assigned a guessed kind.

The standalone `lexical-census.mjs` was actually run with Node v24.22.3 on an exact selective source snapshot. It checked SHA256 and Git blob identity for all 34 implementation/adapter files and the two baseline audits, exited 0, and found no discrepancy against the corrected arrays. The actual output is preserved in `reproduction-output.json`, SHA256 `44d5307be33a717ee0ee492c33441fcb9687ff573d3f485cd83ddc2db28f9de4`. No Lean compiler was invoked by this review.

To reproduce, provide a primary checkout at the stated phase pin and an integration checkout containing the adapter and baseline integration audit at the stated integration pin:

```sh
node lexical-census.mjs PHASE_SOURCE_ROOT ADAPTER_SOURCE_ROOT
```

The `claims_review` agent independently used a Python census on all 33 GitHub-bound primary source blobs and the unchanged adapter. It confirmed the same three additions, exact owners/kinds, counts, and absence of other omissions or scope errors. Its separate review remains distinct from this implementation of the correction.

## Acceptance and integration limits

This packet proves the source-level inventory correction and its exact hash binding. It does not establish that the revised full or integration audit has compiled, nor does it accept the formalization action. The prior successful native-core 12/49 evidence remains within its original scope.

The prepared integration helper/workflow changes are count deltas only. A new exact primary commit, composition, current inventory fields and recipe pins must be generated before publishing or triggering the corrected integration. The protected historical integration audit and historical provenance files must not be overwritten. `corrected-audit-inventories.json` supplies the complete ordered arrays for that new composition, while `patch-metadata.json` records the baseline/delta contract.

The earlier census and supplement remain unchanged at their historical commits. This correction supersedes only their overly broad completeness/count claims concerning named instances; the phantom-name finding and preserved checking-code equality remain valid.
