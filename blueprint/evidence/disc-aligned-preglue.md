# One disc representative for pregluing and the nodal inverse

## Mathematical purpose

The original minimal-disc preglue and the nodal inverse make independent choices of a
parametrized representative of the same one-marked disc quotient point. The preglue uses
`fibreRepresentative a = Quotient.out a.2.val`. A `DiscFaceChart` retains its own disc,
marked at `1`, together with the actual nonlinear section, sliced derivative, intrinsic
evaluation and endpoint geometry. Equality in the quotient supplies a disc automorphism;
it does not identify those parametrized maps or their completed operators.

This contribution makes one initial choice of a chart at every original ordinary-stage
face and inserts that chart's exact disc. The existing universal pregluing, residual and
class-surgery theorems apply to this representative. The actual nodal inverse is then
constructed on the same chart. No automorphism pullback or equality of independently
selected representatives is assumed.

The new family is explicitly distinct from `ordinaryPreglue` and `fibrePreglue`. Those
definitions and all other contributors' sources are preserved. Consumers of the new
family must use its new class and index theorems, not the earlier smoothing predicate
whose map is fixed to `ordinaryPreglue`.

## Constructed objects and theorem scope

All implementation files are in `JainFirst/Unconditional/DiscAlignedPreglue/`.
Here a proper ordinary stage means `s ≠ ∅`. The geometry, residual and integral-class
applications also cover the empty stage.

| Source | Result |
| --- | --- |
| `Geometry.lean` | A supplied `DiscFaceChart` gives `attachedDisc` and the actual `alignedPreglue`. Its complete original chord ends, both branes, smooth physical restriction, exact stationary tails, same-disc rescaled core and convergence away from the node are retained. The inserted disc has the original fibre's full integral class. |
| `Residual.lean` | The physical residual of that same preglue has the full existing `ResidualControl`. For any chosen family of charts over the complete ordinary face carrier, one constant works before the node, scale and weight. Every ordinary stage, including the empty stage, is covered. |
| `Class.lean` | At either side of every ordinary stage, every genuine native strip sufficiently close to the chart's actual preglue has the stationary strip class plus the original labelled disc class. The positive scale and distance thresholds are chosen before the node position. |
| `Index.lean` | At each proper ordinary stage and the original `StageWeight`, such a native strip has full index two for the derivative of its actual retained `selectedSection`. |
| `UniformIndex.lean` | After fixing the charts, one positive scale threshold and one positive distance threshold work over the complete finite proper-stage face carrier and every node position. Empty carriers are included. |
| `Selection.lean` | `selectedChart` chooses each chart before weights, nodes and scales. `selectedPreglue` uses that exact disc. `exists_selectedNodalInverse` constructs the original proper-stage nodal inverse on the same chart and proves literal equality of the resulting physical preglue at every positive scale. |
| `NodeBounds.lean` | The retained section's actual global frame comparison and completed value reader bound the defined node-evaluation composite throughout the closed strip. At the retained disc-chart centre, the existing compatibility theorems identify it with physical boundary-node evaluation. No frame or evaluation bound is added as a premise. |
| `UniformNodal.lean` | Keeping the disc inverse and evaluation lift fixed gives one nodal-inverse bound before all real attaching nodes. One bound then serves the complete proper-stage face carrier before any node assignment, on the same selected charts and preglues. |

The complete face carrier consists of every original full chord, both boundary sides,
and every element of the original Maslov-two evaluation fibre. Its finiteness is derived
from the existing native theorems, rather than supplied as a new geometric assumption.

## Quantifier order and bounds

The initial chart depends on the ordinary member, stage and face. It does not depend on
the strip weight, boundary node or insertion scale. The full disc class, brane,
representative, marked section and evaluation remain attached to that same chart.

For each fixed stage, one physical residual constant serves its whole face carrier.
The weighted fourth-root residual bound has the form

\[
 C K\exp\bigl(\delta(|s_0|+1/4)\bigr)\sqrt{\varepsilon},
 \qquad 0<\varepsilon\leq 1,\quad \delta\geq0.
\]

Here `K` is the existing absolute profile constant. This is the original frame-free
physical residual estimate. Its `StripLp` clause applies to a measurable framed
representation dominated by a specified frame bound; this contribution does not
construct uniform scale-dependent frames for the completed preglue equation.

The initial `Selection.lean` API retains a bound chosen after a node assignment. The
stronger `UniformNodal.lean` theorem chooses its bound **before every node assignment**.
Its proof uses the global frame comparison already contained in the actual section's
`SectionRealized` witness and the bounded value reader of that same completed tube.
These bound the physical node evaluation independently of its position. The disc
inverse and the lift of marked evaluation are kept fixed while applying the nodal
matching formula. Taking a finite maximum then covers every face simultaneously.

The generic norm estimate bounds a chart-reading composite for any fixed brane-chart
point. Its physical interpretation also requires the point and plane compatibility
in the existing `nodeEvaluation_spec`. In the actual application, the retained
disc chart's `centre_embedding` and the stationary strip's endpoint identities
supply point compatibility at every longitudinal node; the lower and upper
evaluation specifications provide the physical identification. The specialized
theorem does not add these as new hypotheses.

For fixed component inverses `Q`, `Q'`, disc evaluation `ev`, lift `K` and a proved
uniform physical node-evaluation bound `B`, the resulting bound is

\[
 \bigl(1+\|K\|(\|\mathrm{ev}\|+B)\bigr)
 \max(\|Q\|,\|Q'\|).
\]

The underlying nodal right inverse sends a target pair `(η, η')` to

\[
 \bigl(Q\eta-K(\mathrm{ev}Q\eta-\mathrm{ev}'_{s_0}Q'\eta'),\;Q'\eta'\bigr).
\]

The lift lands in the disc operator's kernel and reads back under disc evaluation
as the identity. Thus the correction imposes the actual node-matching condition
without changing either equation value. Only the physical evaluation term varies
with the node; `NodeBounds.lean` supplies its uniform bound. The original nodal
constructor and its norm formula are reused, with no supplied right inverse or
node-bound premise in the specialized ordinary-family theorem.

The common class/index neighbourhood thresholds are also uniform in node position,
by the original class-surgery theorem. None of these nodal estimates asserts a
scale-dependent inverse for the actual preglued operator.

## Correspondence with the paper

The current [paper's fixed-boundary Floer discussion](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex)
defines `n_B(p; J_L)` using unparametrized minimal discs with one boundary marked point
mapped to `p`. The subsequent equation `eq:pair-square` uses the Maslov-two boundary
disc contributions to the one-dimensional strip boundary. This argument does not
prescribe `Quotient.out` or another parametrized representative.
Choosing one representative/chart before both pregluing and inversion agrees with those
quantifiers. No mathematical statement in the manuscript needs to be changed for this
construction.

This resolves a choice mismatch for the new coherently selected family. It does not
prove an operator transport theorem for the older independently selected preglue.

## Remaining geometric work

`uniform-right-inverse` remains Open. The current nodal attachment covers proper
ordinary stages; the separately owned base and local-trine constructions retain their
own scope. The generic geometry here can consume a trine chart, but this package does
not select or attach an actual local-trine chart family.

The geometric cut, patch and commutator estimates in scale-dependent norms, the
uniform inverse for the actual inserted operator, completed nonlinear remainder
estimates, existence of native corrections, and disc collars and coverage remain
separate obligations. A theorem about all supplied native strips in a neighbourhood
does not assert that a correcting strip exists.

Before the splice estimates, the completed nonlinear section at the literal inserted
map must itself be constructed. The [next-construction handoff](disc-aligned-preglue/next-construction.md)
identifies existing geometric-core, transport, first-jet and coefficient-section
constructors that can be reused, and states their remaining disc-specific obligations.
It does not assume a scale-uniform background bound or an inserted right inverse.

## Verification

Source publication: draft PR #83. Strict compilation is pending.

`Audit.lean` directly imports all eight implementation origins both publicly and with
private declarations available. It requires 40 specific exported heads, comprising
35 theorems and five definitions, verifies their originating modules and declaration
kinds, and checks every originating private/generated declaration as well. Recursive
axioms are restricted to `propext`, `Classical.choice` and `Quot.sound`.

Independent mathematical source review found no change of the original datum, full
chords, branes, disc class, retained strip weight or analytic representative between
the asserted clauses. Exact-source compiler and axiom-audit acceptance remains
required before this draft is merged or any proof status is changed.

The [selector-scope review](disc-aligned-preglue/referee/SelectorScope.md) identifies
the existing producers of the original family, common admissible weight and retained
stationary inverse. Their existence does not use the local selector's final
matrix-square antecedent, and this contribution adds no such hypothesis.
