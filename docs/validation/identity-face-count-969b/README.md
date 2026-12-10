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

## Attachment to every original native packet

The tested `zeroChosen` proof in PR #205 obtains a certificate and proves
`L = C.linearization`, but its exported existential retains only
surjectivity. The definition `select_retainedStageSection` consequently does
not expose an index comparison with that certificate. Onto-ness alone does
not imply such an equality.

The new source proves a comparison for every originally supplied packet
`P`, including that existing selector. `RetainedComparison.lean` uses the
packet's own reference frame and compact tube to construct an auxiliary
ordinary section with the certified section's actual smooth normalizer.
`SameCompactTube.lean` identifies the literal `P.stateDerivative` from its
physical dense-core residual. `FrameGauge.lean` and `ExactConjugacy.lean`
then give an exact bounded first-jet conjugacy on the completed trace
spaces. This transfers Fredholmness and the full certified index without
changing `P`, its section, its derivative or its original weight.

`NativeCount.lean` supplies an exact equivalence between the full native
zero-neck fibre and the ordinary reading, with inverse preserving the
complete square and chord paths. Its final statements quantify arbitrary
originally supplied packet families `P(u)` and use the actual index of
`(P u).stateDerivative`. Distinct complete chords have an empty index-zero
fibre. Equal chords have exactly the stationary solution. Stationary
index zero is obtained from the two actual transverse cylindrical test
profiles, including the incoming empty proper stage; no additional chain
energy law or target-index comparison is assumed.

`NativeWeight.lean` identifies the installed relative continuation class
with the autonomous class of that same square, in the original labels.
It proves zero full class and original installed coefficient one. This
is included in the final equal-chord count theorem for the same edge units.

The earlier `Selected.lean` stronger-existence theorem remains a separate
intermediate result. The final count does not use it or select a replacement
packet. Likewise the generic supplied-operator results in `Count.lean` are
not a substitute for the final native-fibre attachment.

## Validation and status

At this checkpoint the new roots are uncompiled. The earlier eight-root
snapshot `a12d704ca6acfa7f1b806e1fa334b091135061a1` is being checked by
[run 48540325453](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48540325453).
That run cannot validate the expanded twelve-root snapshot.

The contribution manifest and Audit now cover all twelve implementation
origins, 66 public theorem/definition heads and six expanded definitions.
The runtime audit dynamically includes all private and generated declarations
from those actual origins and checks recursive axioms against the standard
three. These are intended audit requirements, not claimed runtime results.

Fresh strict roots, exhaustive originating-declaration and recursive-axiom
audit, and independent original-contract/evidence review remain required
before acceptance. The original action remains Open. The active blueprint,
manuscript, peer sources and common build controllers are unchanged.
