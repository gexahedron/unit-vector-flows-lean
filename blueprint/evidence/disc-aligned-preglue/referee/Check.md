# Aligned disc pregluing: consumer and statement review

## Review status and authorship

Source review completed on 7 December 2026. **Compilation of `Check.lean` and
the implementation remains pending.** This report grants no executable
acceptance or blueprint status change.

Reviewer: the `gap_audit` subagent in session `725bb83b14d7`.
The reviewer authored `Class.lean`, `Index.lean` and `UniformIndex.lean`.
Accordingly, this is **not an independent implementation review of those
three files**. Their implementation was separately read by the root and
`disc_transport` agents. This reviewer independently read `Geometry.lean`
(written by `disc_transport`), `Residual.lean` / `Selection.lean` (written
by the root), and the subsequent `NodeBounds.lean` (`disc_transport`) /
`UniformNodal.lean` (root) strengthening. This reviewer wrote the separate
consumer applications in `Check.lean`.

## Concrete mathematical change

The former preglue uses `fibreRepresentative a = Quotient.out a.2.val`.
The disc inverse uses a representative retained by a native marked disc
chart. Equality of their quotient points does not make these parametrized
maps identical.

The new construction selects one chart for each original face before any
strip weight, boundary-node assignment or insertion scale. It inserts
that chart's literal marked disc through the existing physical cutoff-Cayley
formula and original Hamiltonian flow. The nodal inverse is constructed
on the same chart. Thus no automorphism transport is silently assumed and
no independently chosen representative is substituted in a downstream
consumer.

This is an additive jointly selected pregluing family. It does not assert
equality with the previously published `fibrePreglue` / `ordinaryPreglue`,
and the original definitions and their smoothing predicates are preserved.

## Independent source checks

- `Geometry.lean` retains the full original chord on both ends and both
  original branes. The attached disc has the same quotient point and
  integral class as the original evaluation-fibre element. Its rescaled
  core is literally the centre of the retained analytic chart.
- The generic residual theorem is applied to that exact attached disc.
  Ordinary frozen-side holomorphicity is derived from the existing round
  boundary-structure identity, including at the empty stage.
- `selectedChart` has no weight, node or insertion-scale argument. Its
  dependency on the original member, stage and face is explicit.
- The common residual constant precedes all node, scale and weight
  choices. The weighted estimate still contains its explicit dependence
  on node position; no all-node norm bound is inferred from this constant.
- `exists_selectedNodalInverse` constructs the data on precisely the
  initially selected charts and unchanged stationary strip operator.
  This historical API selects its common bound after a node assignment.
- `NodeBounds.lean` uses the last conjunct of the existing
  `StripSectionChart.SectionRealized` predicate. That conjunct bounds
  the inverse frame at every point of the closed strip and every chart
  parameter in the region. The proof specializes to the retained
  centre `0`, using `C.tube.zero_mem_region`; it does not supply a new
  frame-bound hypothesis. Composing with the actual bounded tube-value
  reader and the fixed `braneChartReading B y` gives one bound for the
  defined chart-reading composite for arbitrary fixed `B, y` and all
  closed-strip points. Its intrinsic physical meaning additionally uses
  the point and plane compatibility in the existing `nodeEvaluation_spec`.
- At the actual retained face centre, `DiscFaceChart.centre_embedding_face`
  places `c.evaluation.centre` over the original chord's side endpoint.
  `stationarySection_endpoint_lower` / `stationarySection_endpoint_upper`
  identify that endpoint with the retained section's value at every
  longitudinal boundary node. Thus `lowerNodeEvaluation_spec` /
  `upperNodeEvaluation_spec` apply at every node; their existing proofs
  supply the valid brane, retained boundary-plane equality and completed
  value-in-plane conditions. This establishes the physical interpretation
  of the very composite bounded and used by `UniformNodal`, with no new
  hypothesis. Sources: [Disc.lean](../../../../JainFirst/Unconditional/DiscRightInverse/Disc.lean)
  and [NodeEvaluation.lean](../../../../JainFirst/Unconditional/DiscRightInverse/NodeEvaluation.lean).
- `UniformNodal.lean` chooses the disc right inverse and its kernel
  evaluation lift from the retained disc chart's existing surjectivity,
  Fredholm and kernel-evaluation results, before any node is chosen.
  The strip inverse is the original `stripInverse` of the retained
  stationary section. Their node-matching estimate is bounded by
  `(1 + ‖K‖ * (‖ev_disc‖ + B)) * max ‖Q_disc‖ ‖Q_strip‖`,
  where `B` is the derived all-node bound. The abstract adapter retains
  these three chosen component maps by explicit equalities.
- `exists_selectedNodalInverse_uniform_node` then takes a finite
  common bound over the complete original carrier. Its quantifier
  order is `∃ C, 0 ≤ C ∧ ∀ nodeAssignment, ∃ data, ...`.
  No nonempty-carrier premise is introduced. This is a genuine
  strengthening of the earlier per-assignment estimate.
- The final map equality follows from the actual equality of retained
  charts. It does not use a supplied equality between unrelated physical
  maps or identify arbitrary choices in the same conformal quotient.

The new inverse bound is uniform over all longitudinal attaching nodes
for a fixed original member, proper stage and weight. Each matched inverse
solves the operator at its assigned node; no single inverse is claimed to
solve distinct matching kernels. The retained chart generates the same
`selectedPreglue` at every node and scale, including other nodes. Neither
the node bound nor this map identity establishes an inverse for an
inserted, scale-dependent operator.

## Separate consumer applications

`Check.lean` imports `Selection`, `UniformIndex` and `UniformNodal` and checks
four original consumer shapes without copying the implementation proofs:

1. `selected_base_residual` applies the actual residual theorem at the
   empty stage, with the complete original carrier and no proper-stage
   or weight premise.
2. `selected_residual_and_original_nodal_chart` fixes one residual
   constant before arbitrary node assignments. For each assignment it
   obtains the actual nodal inverse data, transfers the same residual
   estimate along the proved chart equality, and checks equality of the
   inverse chart's preglue with `selectedPreglue` at every node and scale.
   The inverse bound remains after the node assignment.
3. `selectedPreglue_common_index_two` specializes the finite-carrier
   index theorem to the literal `selectedChart` family. One positive
   scale threshold and one positive sup-distance threshold precede
   every face, node and scale. The conclusion is the full index of the
   original retained `selectedSection` derivative, with no supplied
   class or index conclusion.
4. `selected_residual_and_original_nodal_chart_uniform_node` fixes
   **both** the residual and inverse constants before every assignment
   of nodes to the full original carrier. It checks the actual matched
   right-inverse equation, its explicit bound and norm bound, the same
   retained-chart residual, and equality with `selectedPreglue` at
   every node and scale. The assigned-node inverse equation is exposed
   explicitly in this consumer, rather than only carried as a field.

The uniform index theorem derives finiteness of the complete carrier.
Its finite positive-lower-bound argument does not require the carrier
to be nonempty.

## Paper correspondence

The current manuscript, `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`,
Section 3, defines the one-marked disc counts on unparametrized discs and
uses the corresponding boundary/gluing calculation. It does not prescribe
`Quotient.out` or another parametrized representative. Its product-disc
discussion selects an active-factor slice for the linearized problem.

Selecting one chart representative consistently for the physical insertion
and the nodal inverse agrees with those mathematical requirements. No
change to the paper's theorem is required for this choice. Any prose
clarification must continue to distinguish this alignment from the
remaining nonlinear gluing construction.

## Scope and remaining obligations

The geometry, residual and integral-class applications cover all ordinary
stages, including the empty stage. The produced nodal inverse, its common
bound before all node assignments, and retained full index-two statements
in this package cover proper ordinary stages.
The generic geometry can be used by a future trine application, but this
package does not supply an actual selected trine chart family or attach
the trine inverse/index.

Still separate and unproved here are the scale-dependent geometric splice,
uniform right inverses for the inserted operators, completed nonlinear
remainder estimates, existence of native Floer corrections, and disc
collars with injectivity and coverage. A native strip in the class/index
theorems is a supplied genuine solution satisfying a neighbourhood
condition; those theorems do not construct such a solution.

The weighted residual estimate retains its explicit factor depending
on node position. The new uniform nodal-inverse bound does not remove
that factor or supply uniformity across weights or ordinary-family
members. No analytic input contract was changed by the node-uniform
strengthening; it derives consequences of the existing realized section
and actual component-operator facts. Compilation and the separate
exhaustive axiom/origin audit still have to verify the implementation.

If a later consumer insists on the earlier independently selected
`ordinaryPreglue`, it still needs actual representative transport or a
fresh application to the new common-choice family. It cannot inherit a
statement about the old smoothing predicate by renaming the new map.

The broad `uniform-right-inverse` action therefore remains open. Any
accepted narrower action must describe the actual alignment construction
and retain these separate analytic obligations.
