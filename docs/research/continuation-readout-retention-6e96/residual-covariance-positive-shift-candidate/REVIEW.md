# Positive-shift proof normalization

**UNCOMPILED source revision. Independent delta review pending. No Lean failure in this source has been reproduced.**

This revision preserves every theorem statement, input, dependency, recovered Q, original chart and radius, weight, rate, constant, and conclusion in the frozen six-module covariance package at `5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95`.

The independent source reviewer identified one concrete API normalization issue in `exists_positive_actualOrdinary_residualCovariance_exp`. Its producer `exists_positive_actualOrdinary_offCentre_frame_bounds` returns domain, point, physical-germ, and two frame equalities written at `z - (R, 0)`. This consumer states and uses those facts at `z + ((-R), 0)`. The producer itself already uses explicit subtraction/product-negation normalization when moving between these spellings; the consumer should do the same rather than rely on definitional reduction of real negation of zero.

The only source change is the following line immediately after obtaining the five facts in the positive proof:

```lean
  simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hDomain hPoint hGerm hMFrame hNFrame
```

It rewrites the already proved hypotheses. It introduces no hypothesis or selection. The negative proof, all theorem statements, all remaining proof text, and the other five modules are unchanged.

Original source SHA256: `fc0304ae0674341b79e8fb6752216fc26bf0bda9587bd52362551b8a27f2db8e` (26,723 bytes; 438 lines).

Revised source SHA256: `986abe59ea72c5b2232fe5d807c1497426ffb808f4ca2fd2150dba4ff6e6ed9c` (26,815 bytes; 439 lines).

Deleting this one added line recovers the original source byte for byte. All public and private theorem headers are byte-identical. The original `5cbbdccb` source remains frozen in its existing research directory. This candidate directory supplies only the replacement version of this one logical module, to be combined with the other five frozen files if subsequently accepted.

No compiler, production file, controller, workflow, contribution manifest, or blueprint was changed or executed here. Static API correction and source mathematics remain separate from compiler acceptance.
