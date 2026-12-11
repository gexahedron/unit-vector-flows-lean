# Uniform inverse repair 4: explicit pointwise continuity congruence

This source-only candidate addresses the sole error in genuine run48778688945/1, job149961112141, at the exact proof45d4b139efee7ea073596c27a1597043762893b4.

The existing explicit continuity proofs for addition and negation elaborated. Their composition still has the displayed form `base + (neg ∘ slope)`, while the theorem's local affine function is `base - slope`. The old `simpa only [sub_eq_add_neg]` did not identify those functions.

The replacement uses `Continuous.congr`, then the exact pointwise equality of the two CLMs. Extensionality and the current root application facts expose addition/negation/subtraction only at evaluation; the opaque underlying Lp multiplication and growing-value operators remain untouched.

Exactly one original proof line is replaced by six proof lines. Both public headers, all imports/options and the entire second theorem are byte-identical. The protected CLM application aliases in the pinned Mathlib are deprecated; the source explicitly uses the current root names.

`REPAIR.json` contains complete old/new pins, exact literal substitution and reversal, public-header/second-theorem hashes, the preserved selected diagnostic bindings, and the inspected primary APIs. `SOURCE.diff` is the exact one-hunk difference. No native execution or compilation occurred, and no acceptance or status change is claimed.
