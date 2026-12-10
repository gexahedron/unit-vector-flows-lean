# Independent review of the named-instance audit correction

**Result: source-level GO for the exact prepared correction.** This does not certify Lean execution or completion of the paper action.

- Candidate: `f7232fb9626cd10f4c1d4e888b5e8d6cd44bfaa4`, tree `4d395ea1201525fdb921c64edf1493401f0a929b`.
- Primary baseline: `61308fbeed90c9589e59504b09ed2929e21b982b`.
- Integration baseline: `1cc2a9dfa125af99febb8852962ba3a5eb546afd`.
- Independent source census: `908118b03d9d44e55ce86b57be95fb4480c1dd71`; its JSON records all 33 primary source blobs and the unchanged equation adapter.
- Reviewer: `claims_review`. The correction was authored by `paper_gap_audit`.

## Exact correction

Both required-head arrays add exactly these definitions, owned by `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity`:

1. `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedGroup`
2. `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedSpace`
3. `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityFeatureNormedSpace`

Each is also added exactly once to the expanded-definition array. They are public definitions in the module's public section: `local` controls instance activation, and there is no extra `.MovingContinuity.` declaration namespace.

| Scope | Owners | Required heads | Expanded definitions | Theorems | Inductives | Constructors |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 33 | 257 | 55 | 182 | 10 | 10 |
| Selected-predecessor integration | 34 | 263 | 56 | 187 | 10 | 10 |
| Native core, unchanged | 12 | 49 | 7 | 42 | 0 | 0 |

All old head triples and all old body entries remain in their original order. There are no duplicate heads or bodies. The expanded-body lists exactly equal the definition heads, in order.

For each audit, removing only the three added head rows and body names and reverting the expected count/header numbers reconstructs the complete baseline source byte-for-byte. The complete checking tails beginning at `for contractName in contractDefinitions do` are byte-identical. No export/type/body/origin, actual-owner or recursive Std3 checking logic changes.

## Other exact deltas

The integration helper changes only three constants: required heads 260 to 263, required contracts 53 to 56, and definition kind count 53 to 56. All helper functions and source/provenance pins remain byte-identical. The workflow changes only the human-readable step label from 260 to 263 heads; its commands, triggers, gates, cache policy and resource settings are unchanged.

`CONTRACT.md` changes only its census paragraph. It explicitly corrects the old instance-command omission, preserves historical reports, records the new counts and retains the requirement for executable validation. The paper action remains Open.

`NativeCoreAudit.lean` is byte-identical at both exact baselines, blob `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f`. It is not changed by the candidate. The three newly listed declarations belong outside the native core, whose 49-head/7-definition scope remains valid.

The candidate helper commit contains six additive files: the five prepared corrected files plus `patch-metadata.json`. It is a selective delivery packet, not a complete replacement for either baseline tree.

## Reviewed file blobs

| File role | Baseline blob | Corrected blob |
|---|---|---|
| primary | `5d6129aa75ffe5dc89bc8024de923303b5697ae6` | `7a0b4583cc1e1f7b5b39a18e08b5c11def69d88f` |
| integration | `4aac8dccde6e09b94b0e496e7faa96a8e85136cb` | `c883a7d04c4c77bd67bbf32eb033cb4028b0cba3` |
| contract | `914a5b15e8467a8ab41489a75aee4f00ce25f431` | `07f9d41a538b3021b92ef918a0edda08e7530559` |
| helper | `1944d7fc05154eebed6a1d1c27a0390887e83dea` | `99138ba35ce3f6ca05f03dcb5ed480d4a0051f75` |
| workflow | `93e63f482f83c5ffe9950d33fc633fe890f7c076` | `9e5ae7424f11c970f9db9f038bbf6095e2ed9ab2` |

Full paths, count checks and exact source pins are recorded in the accompanying JSON.

## Acceptance and integration boundary

The count-only helper/workflow are not yet a refreshed executable integration recipe. Their old composition and protected-audit pins are intentionally unchanged. Prepare a new exact primary commit, composition, current inventory and recipe pins, then review that exact result before publishing or triggering it. Do not modify the old protected audits in place.

The isolated integration is validation provenance and must not be merged directly. A delivery integration must preserve then-current main and validate that exact tree.

The separate independent census found 22 primary instance declarations: three explicitly named and 19 anonymous, plus one anonymous instance in the adapter. No other omitted explicitly named declaration was found. Anonymous instances and generated declarations remain within the exhaustive actual-owner scan.

The reviewer authored some phase sources, including `MovingContinuity`. This is independent verification of the census and correction delta, not non-author mathematical acceptance. No compiler lane was started, and no primary, integration, peer source or common gate was edited during this review.
