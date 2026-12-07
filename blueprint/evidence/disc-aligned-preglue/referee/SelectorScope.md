# Original-family and weight scope

Read-only source review, 7 December 2026, by the `gap_audit` subagent in
session `725bb83b14d7`. This note traces the existing producers consumed
by the aligned-disc package; it introduces no theorem, action claim or
new compilation acceptance.

## The specialized theorem adds no geometric premise

`JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedNodalInverse_uniform_node`
takes the original `OrdinaryStageFamily`, its original `StageWeight`, and
the proper-stage hypothesis `s ≠ ∅`. It does not ask the caller to supply
a disc chart, a disc inverse, an evaluation lift, a node bound, or a
regularity hypothesis for all strips.

`JainFirst.Unconditional.DiscAlignedPreglue.selectedChart` constructs the
disc chart for each original face from
`JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_face`.
That choice has no strip-weight, node or insertion-scale argument.
Sources: [Selection.lean](../../../../JainFirst/Unconditional/DiscAlignedPreglue/Selection.lean),
[UniformNodal.lean](../../../../JainFirst/Unconditional/DiscAlignedPreglue/UniformNodal.lean),
and [DiscRightInverse/Disc.lean](../../../../JainFirst/Unconditional/DiscRightInverse/Disc.lean).

## Concrete producers of the original inputs

| Input | Existing declaration | Quantifiers and scope |
| --- | --- | --- |
| Generic axes followed by an ordinary family | `JainFirst.Unconditional.OrdinaryStage.exists_genericHeightAxes_forall_packet_nonempty` | Chooses axes first. For every local packet with `0 < ε` and `ε < Real.pi`, the class of coherent families is nonempty. Each family contains every stage. |
| An actual family witness | `JainFirst.Unconditional.OrdinaryStage.ordinaryStageWitness` and `ordinaryStageFamilyNonempty` | Constructs the stage data, protected base/final branches, height Hamiltonians, boundary values and round ends. |
| A uniform admissible weight cap | `JainFirst.Unconditional.SelectedWeight.heightWeightCap_exists` | The cap depends on generic axes before the packet or member; it serves every member and every height stage. |
| `StageWeight` at the chosen weight | `JainFirst.Unconditional.SelectedWeight.stageWeight_of_cap` | Every positive weight below the cap is a weight of every member. The disjoint full stage is handled by chordlessness. |
| Stationary-strip invertibility | `JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedLinearizationInvertible` | Every original member, every `StageWeight`, every `s ≠ ∅`, and every stationary strip; no all-strip regularity assumption. |
| The exact strip inverse used in nodal matching | `JainFirst.Unconditional.DiscRightInverse.stripInverse_spec` | Applies the preceding invertibility result to the original stationary strip and retained completed section. |

Sources:
[OrdinaryStage/Main.lean](../../../../JainFirst/Unconditional/OrdinaryStage/Main.lean),
[OrdinaryStage/Selection.lean](../../../../JainFirst/Unconditional/OrdinaryStage/Selection.lean),
[SelectedWeight/Main.lean](../../../../JainFirst/Unconditional/SelectedWeight/Main.lean),
[StationaryIndexZero.lean](../../../../JainFirst/Unconditional/DiscFaceIndex/StationaryIndexZero.lean),
and [NodeEvaluation.lean](../../../../JainFirst/Unconditional/DiscRightInverse/NodeEvaluation.lean).

The family constructor uses `Nonempty E`. Whenever a proper stage
`s ≠ ∅` is supplied, nonemptiness of `E` already follows from that stage.
For a given family `P`, its field `P.axes_generic` supplies the weight-cap
theorem's hypothesis; any positive weight below the resulting cap gives
`StageWeight G φ P δ`. Thus `hw` is not an unresolved weight-existence
assumption.

The definition of `StageWeight` contains substantive spectral,
Fredholm-section and decay information, but the cap theorem derives that
information for the original family class. Every proper stage is either
a height stage or satisfies `s = Finset.univ ∧ FinalDisjoint G`, by
`SelectedWeight.stage_trichotomy`. The cap supplies the height-stage
obligations. In the disjoint full-stage branch, `isEmpty_chords_final`
makes the chord and face carriers empty, so assertions quantified over
them are vacuous. These two branches cover **all** `s ≠ ∅`; a nonempty
full stage with `¬ FinalDisjoint G` belongs to the height-stage branch.
See [SelectedWeight/Interfaces.lean](../../../../JainFirst/Unconditional/SelectedWeight/Interfaces.lean),
the trichotomy in the main file, and
[OrdinaryStage/ChordFiniteness.lean](../../../../JainFirst/Unconditional/OrdinaryStage/ChordFiniteness.lean).

## Retaining the local selector's packet and weight

`JainFirst.Unconditional.SelectedWeight.selectedWeightOrder` has the
order axes, cap, local selection, then ordinary member. It preserves
the local selector's entire conclusion at the same chosen weight and
packet. Its generic selector premise is supplied by the existing theorem

`JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_sourceGluing`

in [TrineKleinHilbertHeightSourceGluing.lean](../../../../JainFirst/Pairwise/TrineKleinHilbertHeightSourceGluing.lean).
The explicit numerical inputs of this concrete producer are
`0 < ε`, `ε < Real.pi`, and a positive weight cap. It produces the
family, weight and its stated regularity/gluing data below that cap.

**The weighted-count qualification is different.** The same producer's
final weighted-count clause still requires
`nativeHeightFiniteMatrix * nativeHeightFiniteMatrix = 0` before it
concludes vanishing of the weighted sum. This identity is an antecedent
inside that final conclusion. It is not a premise of the family/weight
existence theorem, and the aligned-disc nodal theorem does not use it.
The new package does not prove that matrix identity or the full Jain
conjecture by selecting this data.

For later consumers that require regularity of all original strips,
`JainFirst.Unconditional.StageRegularity.mixedRegularityAll` and
`mixedRegularityAllOrder` select a member whose retained derivatives
are onto at every proper stage, preserving the protected branches.
See [StageRegularity/Main/AllStrips.lean](../../../../JainFirst/Unconditional/StageRegularity/Main/AllStrips.lean).
The stationary-strip nodal theorem already holds for every member, before
making this additional selection.

## Boundaries of the conclusion

The new inverse bound is chosen for a fixed original member, weight and
stage. It is uniform over that stage's full face carrier and every node
assignment. It is not asserted uniform across members, stages or weights.
It concerns the nodal limit operator; the completed inserted operator,
its scale-dependent inverse, nonlinear correction and collars are still
separate constructions.

Base-stage and local-trine **nodal inverse applications** remain outside
this package. This should not be confused with base-weight existence:
`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_jointSelectedWeight`
and `JainFirst.Unconditional.ContinuationWeight.exists_ordinaryAllStages_cap`
already provide stronger joint/all-stage weight results. The former
retains the chosen local selector's conclusion; the latter supplies one
cap before the local packet and ordinary member, including the base stage.
Sources: [OrdinaryStageBaseJointWeight.lean](../../../../JainFirst/Pairwise/OrdinaryStageBaseJointWeight.lean)
and [ContinuationWeight/OrdinaryAllStages.lean](../../../../JainFirst/Unconditional/ContinuationWeight/OrdinaryAllStages.lean).

Read-only documentation note: the older “Not proved” comment beside
`BaseStageNativeAdmissible` in `SelectedWeight/Interfaces.lean` is stale
relative to these later producers. No source owned by that lane was
changed for this review.
