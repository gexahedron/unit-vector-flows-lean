# Original-weight component cut transport — uncompiled source candidate

This candidate supplies the exact algebraic attachment between the completed
unweighted cutoff data and the same original weighted strip operator.
It does not close continuation-maps--breaking-sliced-inverse.

## Exact content

The first theorem transports both source and target partitions by continuous
linear equivalences. It identifies the forward defect as the original
unweighted forward defect followed by the inverse target gauge. It identifies
the reverse defect as the unweighted reverse defect preceded by the source
gauge. These two gauge factors are deliberately different.

The second theorem bounds both directions of each actual strip gauge:
source norm at most exp(abs(delta))*(1+abs(delta)), target norm at most
exp(abs(delta)). The third theorem instantiates the first with the production
smooth-weight splice symbol and proves both corresponding norm inequalities.

All original component operators, local spaces, planes, symbols, and delta
are parameters. No new weight, local inverse, frame, phase, or selected
geometric packet is chosen. The only symbol hypothesis is the original
longitudinal principal-coefficient identity already required by the
production exact gauge theorem. The source and target partition hypotheses
are the actual completed identities supplied by the cutoff construction.

## Primary source review

At base 5cdc32f0f225d0a49e8c075f48a25482bbd55143, the production Splice module
was read in full and agrees byte-for-byte with the current-main version read
at bb4df67c3a8c4d4aa726b09c281c45eec1db7e19. Its existing final one-phase
inverse theorem requires both partitions and both commutator estimates.

StripSmoothWeightSplice.lean was read in full. The native specialization uses
its actual stripJetOperator_smoothWeightSplice_gauge theorem, retaining the
entire smooth logarithmic transition in stripSmoothWeightSpliceSymbol.
The definitions of stripWeightGauge and stripWeightTargetGauge were inspected
in their original defining module. Their inverse linear maps are the opposite
source weight gauge and target gauge with negated exponent, respectively.

## Boundaries

This is source-only work. The native execution host returned HTTP 502.
No Lean compilation, fresh audit, or native parser execution has been
performed for this candidate. No executable source has been added to the
production module graph or contribution manifest.

The file does not construct the actual cutoff data, prove the geometric
finite-carrier premise, supply the nonordinary component inverses, choose
small error budgets, or complete the original phase-slice assembly. Those
remaining attachments must use the original retained data. There is no
weighted-translation-isometry assumption, new axiom, or sorry.
