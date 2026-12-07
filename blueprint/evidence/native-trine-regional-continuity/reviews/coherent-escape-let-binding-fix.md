# Author record: proposition-local finiteness binding

Date: 6 December 2026. Author: `trine_class_design`. This is an author delta record, not independent review or compiler acceptance. Frontier was asked to review the frozen correction independently.

Root reported the v5 strict diagnostic `linter.style.haveILetI` at `NativeTrineCoherentEscape.lean:59:2`, recommending `let` in place of `letI` because the goal is a proposition. Under root's authorization I made only that one-token replacement in `JainFirst/Pairwise/NativeTrineCoherentEscape.lean`.

| Source | SHA-256 |
|---|---|
| Predecessor, identical to the file at immutable proof `d010a74756087defeed24f3642741535cae8a0d6` | `181b8787509de7abb4e762fb6c15576872b57d9a95c1c2cf447611c75735071e` |
| Corrected current file | `ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337` |

Exact delta:

```diff
-  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
+  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
```

The value remains `finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket`; the following application remains `(C.toRegionalFamily hrate).exists_nonstationaryNeck hδ`. The same original packet therefore supplies finiteness of the same complete carrier. No finiteness premise, carrier restriction, new selected data or altered threshold is introduced.

A byte comparison against the immutable predecessor confirms that every other byte is unchanged, including both public signatures and hypotheses, the entire compact-escape theorem, imports and all compiler/linter flags. No declaration or audit head changes.

The pinned mathlib source `Mathlib/Tactic/Linter/HaveILetI.lean` explicitly explains and implements this recommendation: in a proposition proof it recommends `let` rather than `letI`, since the value-inlining distinction does not affect a proof by proof irrelevance. I read that implementation directly. The expected local failed-job-log file was not yet present when this edit was made; the actual run diagnostic is attributed to root's report, not to an independently read missing log.

A narrow scan of all seven owned sources found this to be the only `letI` or `haveI` occurrence before the edit and found none afterward. No further source was edited. Nothing was staged, committed or published; no compiler, build, test or acceptance path was run. Fresh strict validation and independent full-artifact acceptance remain required.
