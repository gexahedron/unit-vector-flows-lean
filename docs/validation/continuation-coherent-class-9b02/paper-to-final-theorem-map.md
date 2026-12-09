# Manuscript correspondence of the final continuation-class theorem

This maps the original action to the consolidated source. It is a statement
and source review, not compiler acceptance. The governing contract remains
the unchanged [original action](original-action.json). All new declarations
named below are in
[Implementation.lean](../../../JainFirst/Unconditional/ContinuationCoherentClass/Implementation.lean),
namespace `JainFirst.Unconditional.ContinuationCoherentClass`.

## The manuscript assertion being supplied

In [the simplified manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex),
§3 (`sec:intersection`), **Compatible weights for strips**, the class lies
in degree-two integral mapping-cone chains modulo degree-three boundaries.
Its remaining boundary records the complete parametrized chord ends. Sewing
matching ends adds classes, and a longitudinal reparametrization fixing both
ends preserves the class. Equation `eq:pair-weight` relates the same labelled
class to caps. Thus the relevant intermediate identity is a signed integral
class identity before coefficient evaluation.

The same manuscript's `subsec:cobordism`, proof of `prop:cone`, gives the
moving lower boundary the fixed coefficient label `ℂ × P′` throughout its
isotopy. The closing continuation argument then uses multiplicative weights
at every broken end. These are the paper locations supplied by the class
comparison. `ContinuationStrip.polygonClass` is the native class in
[ContinuationNativeLabelledClass.lean](../../../JainFirst/Pairwise/ContinuationNativeLabelledClass.lean);
the inherited `ContinuationStrip.sewClass_eq_add` in
[HamiltonianImageContinuationWeights.lean](../../../JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean)
is the literal sewing identity to which the new geometric comparison reduces.

## Exact quantifiers and the original coherent family

`finite_paper_breakings_common_neck` takes a finite index type `ι`, an
original `PaperContinuation` problem for each index, the caller's exact
`RetainedPaperFrames` family `T i`, a `PaperBreakingChoice` `q i`, and an
arbitrary original neck bound `N`. It concludes

\[
 \exists M\ge N\;\forall R\ge M\;\forall i,
 \quad \operatorname{PaperBreakingClassAt}(\mathrm{problem}_i,T_i,q_i,R).
\]

`PaperBreakingChoice` stores an original Hilbert member and a negative or
positive matched pair. Its component records contain the original strips
and full paths, with no class equation or homotopy field.
`PaperBreakingClassAt` dispatches all nine constructors of the same original
packet, including both moving directions. Each pointwise predicate includes
an admission proof `hR : start ≤ R`, then quantifies over **every** state in
that exact frame's region and every native strip whose map equals the
literal tube readout of that state. Its class conclusion is

\[
 [g]=[u^{\mathrm{cont}}]+[w]\quad\text{(negative breaking)},
 \qquad
 [g]=[w]+[u^{\mathrm{cont}}]\quad\text{(positive breaking)}.
\]

Here the continuation view of `u` is exactly `Strip.toContinuation`. The
source retains the complete paths as well as their endpoint points. In Lean, the negative compactified
edge is named `output` and the positive edge `input`; the formulas retain
the original geometric order despite that naming convention.

To apply this to the action's already supplied coherent family `C`, retain
its `T`, positive weight `δ`, matched pairs, and bound `N`. For each
`R ≥ M`, instantiate the universal regional state with its existing
`x_{i,R}` and use its original recovery conclusions. No new inverse,
one-phase slice, common analytic constant, zero or correction is selected.
The theorem does not introduce a replacement coherent-family record: its
universal state quantifier covers the original chosen family directly.
The zero and decay clauses are unnecessary for this stronger topological
identity. The original coherent producer remains a separate prerequisite.

The index type may enumerate the finite disjoint union of the allowed
carriers for different constructors, members, signs and chord pairs within
the fixed original packet. `paperBreakingChoice_tail` supplies each tail;
`eventually_all` combines the finite set; the proof chooses `M = max N N₀`.
It does not assert one bound uniform over unselected infinitely many
Hilbert parameters, graphs, packets or weights. The canonical retained
specialization is `retained_finite_paper_breakings_common_neck`; the
principal theorem accepts the exact family refined by `C`.

## The three original native-recovery predecessors

For `g = tube.map x`, the class predicate accepts the literal native strip
constructed by `ContinuationJets.nativeRecovery` in
[CentralRecovery.lean](../../../JainFirst/Unconditional/ContinuationJets/CentralRecovery.lean).
Its map equality is `nativeRecovery_map`, proved by reflexivity. Its inputs
are exactly:

| Original predecessor | Exact source input on the same `g` |
| --- | --- |
| `continuation-maps--breaking-smooth-recovery` | `ContinuationSmoothRecovery.RecoveredMap`: closed-strip smoothness, full boundary tracks including corners, full chord paths and uniform end limits; see [Interfaces.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean). |
| `continuation-maps--breaking-physical-equation` | `RecoveryEquation K g`, the original continuation equation on `openStrip`, with the same continuation datum `K`. |
| `continuation-maps--breaking-finite-energy` | `IntegrableOn (continuationDensity K g) openStrip`. |

`CompactBreakingClassAt.negative_nativeRecovery` and its positive analogue
instantiate these three conclusions at the same admitted neck and state.
`MovingBreakingClassAt.negative_nativeRecovery` and its positive analogue
do so with the original variable analytic lower track and coefficient view.
Each applies its class predicate to `nativeRecovery ...` with map equality
`rfl`; none establishes the three predecessor conclusions itself.

The final moving branch directly returns
`SelectedMovingInstalledBreakingClassAt`. Its universal native-strip
quantifier likewise accepts `nativeRecovery ...` with `rfl`, so no further
neck is required. `selectedMovingInstalledBreakingClassAt` transports the
proved sum along the existing exact label-presentation equality to
`installedMovingCoefficientClass`. This is the manuscript's already
installed common evaluation module: the upper support, analytic lower
track, physical map and original component classes are unchanged.

## Limits and correspondence outcome

The source establishes the class consumer relative to the original supplied
analytic data and predecessor conclusions. It does not construct coherent
corrections or their inverses, prove finiteness of the supplied carrier,
or establish the native equation and finite energy anew. The original
action's prerequisites remain recorded even where the stronger regional
argument does not use a decay or physical-jet estimate.

No mathematical mismatch requiring a manuscript amendment was found in
this action. In particular, the planar-free moving coefficient label is
explicitly the manuscript's label; it does not replace the analytic
Lagrangian boundary. Strict compiled types, contract bodies, recursive
axiom evidence and their independent acceptance are still required before
the action can be promoted from Open.
