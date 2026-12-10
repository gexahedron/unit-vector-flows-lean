# Review supplement: retained record-literal syntax

**No mathematical blocker was identified** in the narrow upstream update from `05da16d29d15be9f2c6eaf62e405aadd1fa69b3c` to `ce64be11f681e2d7f4a14d503af8c8fc723df174`.

Reviewer: `/root/paper_gap_audit`, 2026-12-09. This is a non-author source review. It supplements the earlier [native-C1 synchronization review](equation-predecessor-05da16d2-supplement.md), which remains unchanged at its own pins.

I read the exact GitHub comparison and the complete revised Retained.lean, blob `74fdbf123e5975453b7855bc33289a45bd100019`. The comparison contains one Lean source change: retainCompactContinuousFrames and retainMovingContinuousFrames now lay out their record fields on separate lines, removing the old field-separating commas.

For both constructors, the negative and positive fields still use exactly the same expressions:

```lean
negative := fun input x y w u ↦ (h.1 input x y w u).choose
positive := fun output x y w u ↦ (h.2 output x y w u).choose
```

Both corresponding choose_spec proofs remain unchanged. Consequently the chosen family and its joint naturality/continuity certificate are still constructed together. No hypothesis, declaration statement, quantifier or selector interface is changed by this source edit.

The native-C1 predicate is unchanged from the preceding synchronization. The adapter blob `a64b31d1b66bba66cfd05ae608486bc31c8e0946` continues to project the original native-ball existential through h.2.2. Its final goal must refer to the selector interpreted in the new exact integration source; no equality with an older selected witness is needed or asserted.

The other upstream changes publish validation documentation and retained hosted logs. This review does not infer a new compiler pass from those additions. No compiler ran here, and the final combined source and integration recipe still require exact fresh validation and the full audit.

The [JSON companion](equation-predecessor-ce64be11-supplement.json) records the source hash, comparison scope and acceptance limits. No manuscript edit is recommended.
