# Base-chain applicability of the measured-disc inverse obstruction

## Finding and scope

The specific ordinary measured-disc obstruction does not contradict the
premises or conclusions used by `BaseForwardPhysicalCore`, `BaseRankUpper`,
`BaseRank`, or `BaseSlice`. Their arguments compare realized coordinates at
one fixed strip, prove pointwise kernel/index statements, and construct a
local quotient neighborhood. They never require a bound on the obstructed
measured-disc inverse chosen uniformly before the disc degeneration parameter.

This is a read-only review of the four proof bodies and their analytic
interfaces. It does not certify the consistency of every retained hypothesis,
replace the pending fresh compiler/audit gates, or accept a boundary gluing
action. `OriginalLocalPacket` remains a hypothesis in full. Its separate
uniform strip-gluing fields are discussed in the complementary
[packet/proper/trine review](disc-norm-applicability-d032.md); none has been
deleted or weakened here. No source or manuscript change is indicated by this
particular obstruction in the four reviewed roots.

The exact source versions, declaration locations, peer source identities,
and complementary review hashes are recorded in
[base-chain-disc-norm-applicability-d032.json](base-chain-disc-norm-applicability-d032.json).
The reviewed sources agree with the integrated branch commit
`a5e004969e549d4cb84552803d89e6c5556fcf94`.

## What the peer obstruction excludes

The peer theorem
`ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face` fixes an
actual retained disc system `W : RetainedJointOriginalDiscW P δ`, a stage,
and an existing ordinary face. Under its stated physical-domain, StageWeight,
and nonempty-dart hypotheses, every proposed bound `B ≥ 0` is eventually
violated by all right inverses of the measured derivative at
`ε = exp (-3 * R)` as `R` tends to infinity.

Its source is the unsubtracted inherited `FaceConformalW1p` norm, and its
target is `Lp Fibre 4 (faceConformalMeasure side 0 ε)`. Schematically, it says

\[
\forall B\geq 0,\quad \forall^{\mathrm{eventually}} R\to\infty,
\quad \neg\exists Q_R,\quad D_R Q_R=\mathrm{id}\;\land\;\|Q_R\|\leq B.
\]

This is compatible with surjectivity and with a continuous linear right
inverse chosen for each individual operator, whose norm may grow with the
parameter. It is also compatible with frame comparison bounds on a single
fixed chart. The operator, norms, and quantifier order all matter.

The exact peer source and review were read from main commit
`3b140f25c19b00b2156d21ca736dd4842cf9663c`:

- [Obstruction theorem](https://github.com/gexahedron/unit-vector-flows-lean/blob/3b140f25c19b00b2156d21ca736dd4842cf9663c/JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean).
- [Peer norm review](https://github.com/gexahedron/unit-vector-flows-lean/blob/3b140f25c19b00b2156d21ca736dd4842cf9663c/docs/validation/continuation-recovered-index-9cb29c/disc-norm-review.md).

## The four actual proof steps

| Source and theorem | Analytic facts actually used | Why the measured-disc obstruction is not invoked |
| --- | --- | --- |
| `BaseForwardPhysicalCore.lean`: `exists_forward_physicalCore_derivative_value` | Two realized weighted strip charts for the same actual strip, isometric ambient inclusion, exact physical derivative/value identities, and bounded frame gauges. | The result is a bounded injective multiplier on `StripLp` transporting derivative and value on the dense smooth core. It does not construct an inverse of a family of measured disc derivatives. |
| `BaseRankUpper.lean`: `baseExterior_ker_finrank_le_retained_full_index` | The packet's pair acceptance and off-center onto witnesses; actual retained factor indices; pointwise surjectivity for active factors; a fixed constant model for each stationary factor; exact dense-core transport. | An injective linear map from the actual physical kernel into the finite product of active factor kernels gives a dimension inequality. No norm estimate is required for a disc degeneration. |
| `BaseRank.lean`: `baseExterior_full_index_eq_retained_product` | Explicit Fredholmness and surjectivity of the one physical linearization, the forward derivative/value transport, and the opposite kernel inequality from `BaseRankUpper`. | Both full indices become kernel dimensions. A reverse kernel injection gives equality at the original weight and original retained product. No common bound across strips or scales is asserted. |
| `BaseSlice.lean`: `base_stage_localInterval_iff_retained_full_index_two` | One certified Fredholm physical section, pointwise onto from `baseSectionOnto`, the preceding full-index equality, an actual local phase, and a continuous reader of the same native strip maps. | The proof shrinks neighborhoods around this strip and applies the fixed-chart local interval/index equivalence. There is no uniform neighborhood radius or inverse bound as a disc bubbles. |

The physical sections in this chain have linearizations of type

```lean
StripW1p δ C.planes 4 →L[ℝ] StripLp (E := Fibre) 4
```

with `C : CompletedPhysicalSection ... u δ` fixed. The original strip,
weight, endpoint data, physical realization, and retained product are kept.
There is no replacement by the conformally measured disc operator.

## Bounds and inverses that could otherwise be confused

### Frame bounds belong to two already fixed charts

`sr_norm` supplies a positive constant after the realized chart has been
chosen. It bounds that chart's frame and inverse frame throughout its own
region and the closed strip. `BaseForwardPhysicalCore` obtains `C₁` from its
fixed source chart and `C₂` from its fixed target chart.

`exists_vertical_gauge` then bounds the resulting multiplier and its left
inverse by `C₁ * C₂`. These are real uniform bounds in the strip coordinate
within those two charts. Neither the theorem nor this use chooses one constant
before an arbitrary family of shrinking discs. The resulting multiplier
intertwines derivatives and weighted values; it is not itself a right inverse
of either derivative.

### The graph estimate is for a fixed Fredholm operator

`exists_norm_le_derivative_value` first fixes a Fredholm surjection `D` and an
injective value map `V`. It obtains a continuous right inverse `Q` of that
fixed `D` from its complemented finite-dimensional kernel. Its displayed
estimate uses

```lean
B := 1 + ‖Q‖ + ‖L'‖ * (1 + ‖V‖ * ‖Q‖)
```

and therefore allows the bound to depend on the chosen operator and its
kernel/value comparison. The ensuing closed-range/density argument gives the
kernel injection used by `BaseRank`. It does not interchange the order
“fix the operator, then choose a bound” with “choose a bound, then vary the
disc scale.”

### The base weight cap concerns end models

`BaseModelWeightCap` chooses a positive interval for the exponential weight
of normalized constant strip end operators, before the local perturbation
family. For each original chord it supplies a `NeckChart`; for every weight
with `|δ| < cap`, the constant model is invertible. This is a genuine common
weight interval, but its definition contains no uniform inverse-norm bound
and no conformal disc measure. Its `ε` parameter is the original local height
parameter, not the disc scale `exp (-3 * R)`.

`isFredholm_baseSection` and `exists_baseStage_quotientFredholmSection` use
these end models and the actual certified tails of a fixed strip. The onto
step is `BaseSectionOnto`, proved by chart independence from an already
regular product chart at that same strip. Although its interface module also
declares a later uniform **strip-pair** correction statement, this chain does
not use that correction statement to derive surjectivity.

### The actual weighted inverse is a topological chart reader

`HasActualWeightedInverse` asserts that an open compact-open neighborhood
of `u.map` has a continuous reader from actual strip maps into
`StripW1p δ C.planes 4`. The reader returns zero at the center, realizes the
same map, solves the same section equation, and is unique in the original
chart region. Its definition contains no continuous linear right inverse of
the derivative and no operator-norm bound.

`exists_completedPhysicalSection_actualWeightedInverse` constructs this
reader using a native zero-set embedding and actual nearby-strip coverage.
`BaseSlice` uses it to retain the original map and regional uniqueness while
shrinking a phase slice. Treating the word “inverse” in this name as the
obstructed uniform PDE inverse would change the statement.

## Dependency check and limits of this review

The complementary review traverses the complete implementation import graph
and records zero occurrences of the five exact measured-disc interface
symbols, including `FaceConformalW1p` and `ordinaryMeasured`. Its separately
recorded project closure sizes for these four roots are 1,365, 3,177, 3,334,
and 3,342 respectively. This report binds that review's bytes but does not
present its traversal as a second independent traversal.

The source analysis above supplies the additional mathematical check that the
similarly named inverses and genuinely uniform frame/weight assertions do not
have the contradicted disc-norm meaning. It leaves the entire packet and all
original action prerequisites intact. In particular, it does not repair the
peer's separate measured-disc inverse/coherent correction problem, establish
a uniform boundary collar, or discharge trine compactness selection.

The native interior action remains Open. The ongoing OLD-six run's individual
compiler receipts and its still-required batch inherited-byte postcheck are
separate evidence; this applicability review makes no claim that an unfinished
root or batch has passed.
