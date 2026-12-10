# Original identity-face count: source checkpoint

Claim: [#260](https://github.com/gexahedron/unit-vector-flows-lean/issues/260).
Action: `continuation-homotopies--identity-face-count`.

This contribution targets the native identity face at the original selected
cylindrical member, weight, full endpoint paths, and relative parameter.
It is based on the tested identity-regularity sources in PR #205 and retains
that work unchanged. The source checkpoint is not compiler acceptance.

## Mathematical work

`Index.lean` identifies a supplied actual identity state derivative with the
original certified weighted operator from its off-shell physical residual.
It transports the original full index and Fredholmness and uses the physical
translation kernel to exclude nonstationary solutions of index zero.

`Stationary.lean` derives the stationary strip's original full index zero
from the established cylindrical class/index theorem, for the same retained
outgoing and incoming profiles.

`Weights.lean` proves that the stationary strip has zero in the installed
integral coefficient class and weight one for the original continuation
character. No new normalization or replacement weight is introduced.

## Exact remaining attachment

The tested `zeroChosen` proof in PR #205 obtains a certificate and proves
`L = C.linearization`, but its exported existential retains only
surjectivity. The definition `select_retainedStageSection` consequently does
not expose an index comparison with that certificate. Onto-ness alone does
not imply such an equality.

The current bridge applies to a supplied original certificate and literal
physical readout. It is not yet a theorem about the index of the old weak
selector. An additive stronger original constructor and a chart-independent
comparison are being investigated. If a stronger initial selector is used,
the same selector must supply all downstream section and regularity
consumers; no equality with the previous `Classical.choose` is asserted.

## Validation and status

At this checkpoint the new roots are uncompiled. Fresh strict roots,
exhaustive originating-declaration and recursive-axiom audit, and independent
original-contract/evidence review are required before acceptance. The active
blueprint, manuscript, peer sources and common build controllers are unchanged.
