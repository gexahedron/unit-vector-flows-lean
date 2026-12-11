# Independent review of the merged designated-boundary route

Reviewed on 10 December 2026 against main
`b8a70fa9593ce6608692b0c32701b776537c02a9`.

## Verdict

Preserve the merged route and apply only the two additional, source-bound
retirements of disc nonstationarity and disc-collar parameter convergence.
The merged route does not require the stronger, disproved arbitrary-building
exhaustion contract. The retained `strip-gluing` action has a real remaining
class-preserving boundary/count correspondence, so it should remain active.

This corrects the earlier reviewer's recommendation to retain
`face-list--disc-limits` and use `CompactificationFibreAcceptance`. Those
requirements are not suitable for the published designated face assignment.

## Exact source distinction

`JainFirst/Unconditional/DiscLimits/Rerooting.lean` proves:

- `fullConverges_rerootedFaceBuilding` (line 768): a sequence converging to the
  designated stationary-disc building also converges to its rerooting.
- `rerootedFaceBuilding_ne` (line 789): those are different points of the
  existing full-building quotient.
- `not_compactificationFibreAcceptance` (line 858): the stronger fibre
  acceptance fails for a face assignment with no corresponding disc-rooted
  value, once the stated face exists.
- `not_hexh` (line 887) and `not_gate3_and_gate4` (line 914): the older
  arbitrary-building exhaustion cannot coexist with the required realized
  disc limits for the published assembly.

The existing independent referee record is
`blueprint/evidence/rerooting-finding-referee.md`. Its non-vacuity checks cover
the retained local datum and a base stage with an edge. No change to
`FullConverges`, its quotient, or any Lean source is required by the reduced
designated-boundary route.

## What the actual counting argument needs

`FaceCollars.exists_compactification` in
`JainFirst/Unconditional/Gluing/CollarAssembly.lean:466` quantifies over a
convergence predicate on the disjoint union of the original interior and
the finite tagged face carrier. Its hypotheses are the original locally
real Lindelof interior, interior convergence equivalence, the same-collar
tail equivalence for arbitrary interior sequences, uniqueness among those
designated points, and existence of a strictly increasing subsequence with
a designated limit for every interior sequence.

It does not require every other `FullConverges` building to be in the chosen
assignment. Applying it with convergence to the designated buildings is
therefore compatible with the rerooting result.

`JainFirst/PSSClassCounts.lean:46` defines `BoundaryCompactification` using
only the actual class fibre, its supplied interior topology, compact
Hausdorff half-line charts, open dense original interior, and boundary
equal to the range of the tagged-face inclusion. The existing
`boundaryEven_of_compactification` (line 58) and
`classCount_zero_of_boundaryEven` (line 73) consume precisely this data.
The native full-building acceptance is not an implicit premise.

The merged `strip-gluing` action still owes a class-preserving equivalence
between those tagged ends and the configurations appearing in the actual
count, including the original positive-face multiplicities. Keeping that
action prevents a hidden loss of the native counting attachment.

## Preserved unfinished work

The merged compactification remains Open and explicitly requires the
designated subsequence-existence and arbitrary-sequence collar-tail
hypotheses. Its prerequisite closure still contains trine compactness
selection, the critical disc witness, shape and source energy, marked-node
control, disc area, exterior mass, critical source class, and disc coverage.
The two additional retirements neither remove these inputs nor assert a
new proof of the compactification.

The pending patch must retain this scope and the existing merged
continuation promotions. Its numerical change relative to this main is
779 to 777 active nodes and 155 to 153 Open actions, with 615 Proved and
9 Conditional unchanged.
