# Next construction after the aligned minimal-disc family

## Status and purpose

Read-only handoff analysis, 7 December 2026, by the `gap_audit` subagent in
session `725bb83b14d7`. This document records no new action claim, theorem,
acceptance or status promotion. The aligned-family implementation was still
awaiting compilation when this analysis was written.

The next substantive construction is **the actual completed nonlinear
section at the literal inserted disc preglue**. Constructing that section
precedes proving estimates for its derivative. The eventual goal remains
the actual scale-dependent right inverse, not another implication whose
hypotheses assume the missing geometric estimates.

## What is already available

The current additive family uses one original disc chart throughout:

- `JainFirst.Unconditional.DiscAlignedPreglue.selectedChart` chooses the
  chart before the strip weight, attaching node and insertion scale.
- `JainFirst.Unconditional.DiscAlignedPreglue.selectedPreglue` inserts
  that chart's literal marked disc.
- `JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedResidualControl`
  supplies its physical residual control at every ordinary stage.
- `JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedNodalInverse_uniform_node`
  supplies, at a fixed proper stage and weight, one nodal-inverse bound
  before all node assignments to the complete original finite face carrier.
- `JainFirst.Unconditional.DiscAlignedPreglue.exists_common_ordinaryAlignedSmoothing_index_nhd`
  applies to the selected chart family, but concerns a **supplied native
  strip** close to the preglue. It does not construct a strip or a section
  at the trial map.

Sources: [Selection.lean](../../../JainFirst/Unconditional/DiscAlignedPreglue/Selection.lean),
[UniformNodal.lean](../../../JainFirst/Unconditional/DiscAlignedPreglue/UniformNodal.lean),
and [UniformIndex.lean](../../../JainFirst/Unconditional/DiscAlignedPreglue/UniformIndex.lean).

The new family is not asserted equal to the old `fibrePreglue` or
`ordinaryPreglue`. A follow-on should retain `selectedPreglue` literally.

## The first missing object

The inspected source does not construct a completed section specifically
at `selectedPreglue`, `ordinaryPreglue`, or the generic raw minimal-disc
insertion. There are two nearby constructions whose input types matter:

- `JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection`
  takes an actual `Strip A i o`. The raw preglue is a trial map with a
  measured residual, so it cannot be supplied as that strip before the
  correction has been constructed.
- `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue` is tied to
  `OriginalConstruction`, whose base and height constructors concern two
  matching native strips. It is not a minimal-disc insertion packet.

See [SelectedSection/Interfaces.lean](../../../JainFirst/Unconditional/SelectedSection/Interfaces.lean)
and [OrdinaryStagePreglueEquation.lean](../../../JainFirst/Pairwise/OrdinaryStagePreglueEquation.lean).
The generic coefficient construction below does accept a non-solution
centre and is the appropriate reuse point.

### A concrete route to the inserted equation

1. **Package the literal geometric map.**
   `JainFirst.Pairwise.MixedStageCompatibleCoreMap` requires only a
   compactified map, smoothness on the closed strip, and the original
   lower and upper brane conditions. For the selected disc chart, these
   facts are supplied by
   `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_smooth`,
   `alignedPreglue_atLower`, and `alignedPreglue_atUpper`.
   Its original full end paths are given by `alignedPreglue_atOutput`
   and `alignedPreglue_atInput`.
   Sources: [MixedStageCompatibleCoreMap.lean](../../../JainFirst/Pairwise/MixedStageCompatibleCoreMap.lean)
   and [Geometry.lean](../../../JainFirst/Unconditional/DiscAlignedPreglue/Geometry.lean).

2. **Construct its transport and actual first-jet background.**
   The reusable declarations are
   `JainFirst.Floer.V4.exists_stripProductTransport`,
   `JainFirst.Floer.V4.StripProductTransport.certifiedTails_of_constantEnds`,
   and
   `JainFirst.Pairwise.exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails`.
   The preglue equals the stationary chord exactly outside the insertion
   region (`DiscFaceChart.alignedPreglue_eq_chord_of_far`). Its original
   Hamiltonian straightening therefore gives a route to constant ends
   and the required tail facts. The relevant source files are
   [StripProductTransport.lean](../../../JainFirst/Floer/V4/PairExistence/StripProductTransport.lean),
   [MixedStageRelativeCoreTransportCertificate.lean](../../../JainFirst/Pairwise/MixedStageRelativeCoreTransportCertificate.lean),
   and [MixedStageCompatibleCoreSpatialFeatureTail.lean](../../../JainFirst/Pairwise/MixedStageCompatibleCoreSpatialFeatureTail.lean).

   **The specialization to this disc family is unproved.** In particular,
   the cited background theorem still needs its actual chart-tail
   hypotheses discharged. Boundedness at each fixed positive scale
   does not establish a bound uniform as the scale tends to zero.

3. **Construct the actual tube and nonlinear coefficients.**
   Apply
   `JainFirst.Pairwise.OrdinaryStagePreglue.exists_coefficientSection_of_jetBackground`.
   Its inputs are the geometric core, chosen transport, original
   Hamiltonian identity, nonnegative weight, bounded first-jet background,
   and the proved range/jet identities. Its output is the actual
   `CoefficientSection` on the original moving-plane completion.
   Source: [OrdinaryStagePreglueSection.lean](../../../JainFirst/Pairwise/OrdinaryStagePreglueSection.lean).

4. **Restore the measured centre residual.**
   `JainFirst.Unconditional.DiscResidual.exists_stripLp_frame_residual`
   constructs an actual `StripLp 4` representative of the weighted
   physical residual after the chosen frame comparison and
   measurability have been proved. These frame/measurability
   specializations also remain to be done. Use the same literal disc
   and tube, then apply
   `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.chart_realized`
   and `CoefficientSection.equation_hasFDerivAt_zero`.
   These identify the whole physical section and its actual derivative
   at the preglue; the restored centre value is the measured residual,
   not an arbitrary offset.
   Sources: [DiscResidual/Main.lean](../../../JainFirst/Unconditional/DiscResidual/Main.lean)
   and [OrdinaryStagePreglueSection.lean](../../../JainFirst/Pairwise/OrdinaryStagePreglueSection.lean).

A useful first deliverable is a constructor retaining this exact map,
the actual completed equation, full end paths, physical realization,
centre residual and derivative. It must derive the necessary geometric
facts rather than accept a completed section or operator-identification
predicate as a new hypothesis.

## The subsequent physical splice

For a fixed original face and assigned node, write:

| Space/operator | Existing or required object |
| --- | --- |
| `X_d` | The retained `DiscFaceChart.source`, its actual normalized compact-disc Sobolev slice |
| `X_s` | The retained stationary-strip weighted completion |
| `X_0` | `(nodeDifference ev_disc ev_node).ker` in `X_d × X_s` |
| `Y_0` | The original disc and strip equation spaces, with their product norm |
| `D_0` | The actual product derivative restricted to `X_0` |
| `R : Y_0 →L[ℝ] X_0` | The already constructed `N.nodal.inverse` |
| `X_ε`, `Y_ε`, `T_ε` | The source, target and actual derivative of the inserted section still to be constructed |

Sources for the existing operators:
[DiscChart.lean](../../../JainFirst/Unconditional/DiscRightInverse/DiscChart.lean),
[Nodal.lean](../../../JainFirst/Unconditional/DiscRightInverse/Nodal.lean), and
[NodalData.lean](../../../JainFirst/Unconditional/DiscRightInverse/NodalData.lean).

Construct physical continuous linear maps
`cut_ε : Y_ε →L[ℝ] Y_0`,
`patch_ε : X_0 →L[ℝ] X_ε`, and
`merge_ε : Y_0 →L[ℝ] Y_ε`.
Their proofs must retain the literal Cayley insertion, rescaling
Jacobians, moving boundary traces, normalization slice and actual frame
changes. Required estimates include an exact target partition
`merge_ε.comp cut_ε = id`, quantitative bounds, and a vanishing
operator commutator

`‖T_ε.comp patch_ε - merge_ε.comp D_0‖ → 0`.

The scale-dependent norms and comparisons are part of this construction.
For an ordinary two-dimensional dilation, the first-derivative `L^p`
term scales by `ε^(2/p - 1)`; at `p = 4`, a naive separate patch norm
can therefore grow. The existing all-node nodal bound does not itself
control such rescalings. Either construct and justify the intended
scale-dependent norms/comparisons, or prove a uniform bound directly
for the composite approximate inverse
`S_ε = patch_ε.comp (R.comp cut_ε)`.

`JainFirst.StripGluing.stripCut` and `stripPatch` use translations and
fixed strip planes. They are useful examples, but are not the required
disc-insertion maps. See [StripGluingSplice.lean](../../../JainFirst/StripGluingSplice.lean).

## Existing final inverse correction

- `JainFirst.Unconditional.DiscRightInverse.NodalInverseData.bound_feeds_splice`
  retains the exact stored nodal inverse. Once the actual maps, their
  uniform bounds, partition and commutator convergence are proved, it
  gives the bound `2 * (A * C * B)`.
  See [Canonical.lean](../../../JainFirst/Unconditional/DiscRightInverse/Canonical.lean).
- `JainFirst.Native.Gluing.eventually_exists_uniform_rightInverse_of_nodal_splice`
  is the corresponding generic nodal assembly theorem.
  See [GluingNodalMatchingNorm.lean](../../../JainFirst/Native/GluingNodalMatchingNorm.lean).
- `JainFirst.StripGluing.exists_rightInverse_of_approx_half` can instead
  be applied pointwise if the actual completion varies with scale.
  A proved bound for `S_ε` and defect at most `1/2` gives an actual
  right inverse with norm at most `2 * ‖S_ε‖`. This avoids treating
  varying source spaces as definitionally fixed.
  See [StripGluingInverse.lean](../../../JainFirst/StripGluingInverse.lean).

These are reuse endpoints, not replacements for the missing estimates.
The weighted residual still has its explicit node-position factor.
No scale-uniform first-jet background, inserted inverse, nonlinear
remainder, corrected strip or collar is proved by this handoff. The
base-stage and local-trine nodal inverse applications also remain
separate from the current proper-stage result.
