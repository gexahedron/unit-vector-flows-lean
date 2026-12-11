# Initial common readout: downstream adoption proposal

**UNCOMPILED; source-only; no production Consumer change.**

The nine initial providers already give one common parameter together with
`ChartReadoutGeometry` in every complete native regularity witness. The
existing production caller at base `5ceb6c9142e135eea4224b002142c639a39c1206`,
`ContinuationClassLocalConstancy.Consumer.exists_original_regular_parameter_with_class_constancy`,
returns only weak regularity and class constancy. Changing that proof alone
would discard the readout certificate from its public conclusion.

## Concrete new caller

`InitialReadoutConsumer.lean` adds two theorems.

1. `exists_original_readout_parameter_with_class_constancy` obtains **one**
   `c ∈ B` from the strong initial selector. It returns all strong witnesses,
   their literal weak projections, and the original class-constancy conclusion
   at that same `c`.
2. `exists_original_regular_parameter_with_class_constancy_from_initialReadout`
   projects the old weak conclusion. It makes no second parameter or chart
   selection.

The packet, prescribed open set, positive weight, family records, selected
cylindrical members, full endpoint paths, branes and represented states remain
those of the original data. All section inputs used by the proof also occur
in its conclusion or explicit assumptions.

The source imports `ContinuationClassLocalConstancy.Main`, **not** its
`Consumer` owner. Thus the existing Consumer may later import this new owner
and use the projection theorem without an import cycle. The four local
instance commands and surrounding parameters are copied from that original
consumer with fresh instance names. The new owner is separate from the
frozen nine-provider core; it adds two public theorem heads and requires its
own actual generated-origin audit.

## Exact future adoption

`Consumer.proposed.patch` is a documentation-only, unapplied patch against
the exact base Consumer. It adds one public import and replaces only the
body of the original weak common-parameter theorem by the new projection.
The old theorem statement and every other consumer are unchanged.

For the gluing construction, use the **strong** new theorem initially and
retain its `hReadout` output. Apply its forgetful map to feed existing weak
consumers at that fixed `c`. Unpack each required `C/x` once from the strong
witness, retaining geometry and all original regularity clauses. The
existing class-constancy theorem itself needs no change: it accepts weak
regularity at any supplied `c`.

Neither an old weak existential nor an independently invoked old selector
determines the same chosen chart. We prove no equality between independent
`Classical.choose` witnesses. The patch alone also does not automatically
rewrite a previously assembled breaking or phase.

## Validation and limits

The original Consumer and Main bytes, the complete common-selector source,
and all source-written parameters are pinned in `PROVENANCE.json`. The
proposed patch reverses exactly to the original Consumer and preserves its
public theorem contract. A read-only source-closure calculation finds the
nine-provider core has 3,033 project modules; adding this caller has 3,288,
including 254 additional inherited production modules and this new owner.
Every inherited project source is from exact base 5ceb. No compiler,
kernel audit, native directional inverse, gluing inverse, uniform neck
constant, phase normalization or blueprint completion is claimed.

The nine-owner core would require nine implementation roots plus an
exhaustive audit. Including this caller adds a tenth implementation root.
Applying the proposed production Consumer patch would additionally require
fresh checking that changed existing Consumer; it must not be omitted from
the planner's scope.
