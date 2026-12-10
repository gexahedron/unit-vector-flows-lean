# Independent review of the corrected continuation-native validation integration

This is a source/control review. The corrected producer has not yet supplied accepted checkout, plan, fresh-check or elaborated-audit evidence. The original same-family contract and its three prerequisites remain unchanged.

## Exact identities

| Role | Commit | Tree / parent information |
|---|---|---|
| Corrected primary proof source | `4c01f80a336faaa1e3c1e8a994e189539d2487dd` | Tree `8d42fc477b095971fd1d86b964c827ed234157e7`; parent `4b1976ac4edd42e3aba0a4cf20f5b9578f38c222` |
| Corrected validation head | `87d18f3f94f9a21e5fa536735a00ac739db18929` | Tree `23dab1dd9130e2b8c7e7e1184498818e332cd0a3`; sole parent `78b21a389840ad4d3e9432e2c457326308dbb451` |
| Actual prospective integration | `33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9` | Tree `cfa76f97d68a0d1e428a951ff2e98a1e5a5149de` |
| Actual integration parents | — | `57f24704ded209067fedc2274e8fd002353759b1` and `87d18f3f94f9a21e5fa536735a00ac739db18929` |
| Corrected producer | Run `48459027523`, attempt `1` | Job `148854381165`; actual runtime evidence remains pending |

The primary child changes exactly EquationAdapter and its diagnosis document. The validation child changes exactly EquationAdapter, with two added lines and one removed line. It preserves the previously reviewed seeded workflow and cache prefix.

## Source repair

The corrected EquationAdapter is Git blob `ec10f07f583a5874d32a8243a639b2ecd7b958a1`, 4,759 UTF-8 bytes, SHA-256 `12f622161dd84e34ce6ad7cbd437c4b0f658cb4833535d55f048b4abd6fbaef4`. The actual validation file was fetched and independently rehashed.

An exact comparison against the previous source confirms that the only change supplies `(planes := fun q ↦ (W q).planes)` in the `SourceCoordinatesContinuous` hypothesis and wraps its remaining arguments. This implicit parameter exists in the predicate's declaration; there is no `T` parameter there. The change supplies the same original plane family, states and gauges. It introduces no new hypothesis, frame or gauge choice, threshold, resource limit, or theorem conclusion.

The original prerequisites remain breaking-coherent-corrections, breaking-equation-continuity and breaking-smooth-recovery. This annotation does not replace construction of the coherent family or identify separately selected frames.

## Complete source/control comparison

Both GitHub comparison endpoints returned exactly 300 files, without a useful truncation indicator. Those capped lists were not treated as complete evidence. A full-root recursive tree request also failed in transport. The review instead compared the relevant Merkle subtrees through 24 bounded non-recursive Git tree fetches, checking that every returned tree was untruncated. Equal subtree identities were retained directly; every differing subtree under `JainFirst`, `ci`, `.github` and `tools` was traversed.

No pre-existing file under those four subtrees changes between corrected head `87d18...` and actual integration `33b936...`. The integration adds exactly 18 Lean files:

| Added source group | Count |
|---|---:|
| Pairwise `MixedStageCompatibleCoreSpatialReadback` | 1 |
| `ContinuationBreakingSlicedInverse` | 7 |
| `ContinuationLimitUniqueness` | 8 |
| `NativeInteriorCharts` audit/consumer | 2 |

These additions are outside the previously resolved source cone of the continuation-native target. `JainFirst.lean` is unchanged, and the sole owned repair changes no import. The existing dependency cone therefore remains the reviewed cone, apart from the intended EquationAdapter annotation. This is an identity comparison against the previous resolved cone, not a claim that the corrected producer has already elaborated it.

Every one of the 65 intended continuation-equation/native root blobs was separately resolved in the actual integration tree and matched to the reviewed source map, with EquationAdapter updated to `ec10...`. There were zero mismatches.

| Existing control/configuration path | Git blob in both corrected head and integration |
|---|---|
| `.github/workflows/lean-ci.yml` | `0b055382a61be8126778a9fcceb464c5e171977b` |
| `tools/lean/ci.py` | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| `tools/lean/lean_gate.py` | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |
| `lake-manifest.json` | `91cb985e775b02a98ea5f72c4c696893702c6e03` |
| `lakefile.toml` | `8ca984471b85e5b56644f7aa12d55f988beb7f58` |
| `lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `JainFirst.lean` | `d9698a334082fdb1a8f05445b4f116aae9bb6c95` |

The updated AGENTS.md was read. Its unchanged-gate, exact-witness, precise-hypothesis and independent-evidence requirements remain applicable.

## Corrected static candidate and actual-plan uncertainty

Static candidate Git blob `c0a23af577513adbbe11c642b92fae4f3fd3f793` was independently fetched and hashed: 27,949 UTF-8 bytes, SHA-256 `b238fa80f5b088c6afb7c8b8350711f3491afc95536b7c7de4cb34e809af9252`. Exactly EquationAdapter changes in each of its two 65-entry source maps. The other 64 bindings and compiler/configuration identity are unchanged. The candidate matches all 65 independently verified integration blobs. Historical `d669...` and `400b...` references are explicitly distinguished from the corrected source.

The actual integration object's parents establish main `57f24704...`, while PR metadata still reports base `3743428f...`. The unchanged workflow reads the event's pull-request base SHA and computes its merge base with HEAD. If the actual event also contains the older base, automatic planning may include the 16 later-main Lean additions and produce 81 roots instead of the intended 65-root set. Changed contribution-manifest discovery may also differ. This is an unresolved runtime-scope possibility, not an observed plan.

The actual BASE_SHA, comparison base, selected manifests, root list and receipt count must therefore be read before final receiver pins are prepared. Every actual root and receipt must be retained. No gate or source change should force a count of 65, and no extra root may be discarded or relabeled. The static candidate remains non-executable pending completed provider/artifact metadata and actual workflow/plan evidence.

## Preserved earlier failure

Separately, all seven chunks listed by failure-log manifest blob `6122e58bf72f989f0ff718a36646c4e6d54518dd` were fetched and independently rehashed. Their exact concatenation matches a fresh direct fetch of provider job `148764521428`: 1,788,538 UTF-8 bytes, SHA-256 `e12e2a0d1309e3b9a148f6340a08ac6155cc2e199ae04cd993631babea0f7b3c`, including the initial BOM and final newline.

The original diagnostic is a deterministic `whnf` timeout at EquationAdapter line 86, column 61, with the unchanged 2,400,000-heartbeat limit. That run failed during the incremental build; its fresh gate never started. This preserved failure does not validate the corrected source.

Source/control review: PASS. Actual checkout, complete fresh receipts, import provenance and the elaborated owned audit remain pending.
