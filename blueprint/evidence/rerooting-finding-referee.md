# Coordinator's record of the independent review of the re-rooting finding (referee rrref, 8 Dec 2026)

Subject: `JainFirst/Unconditional/DiscLimits/Rerooting.lean` (commit 96e8bdc8). The referee is an independent agent
that did not write the sources. It delivered its report to the coordinator as a message; this record is written by
the coordinator from that report. The referee's compiled check is
`research/agents/disc_limits/referee/RefereeCheck.lean` (leanq check, agent rrref, exit 0, no warnings).

## Verdict: the finding is correct as stated

Scope: the compiled refutations cover the published face assembly and every face map with no disc-rooted value.
They do not refute the bare existential `PaperFaithful.NativeCompactificationAcceptance` for every possible face
map (that would need a face map containing both rootings of one face; injectivity and face realization rule this
out except in a degenerate case — the referee's argument, not formalized).

## What was checked

1. The negated predicates are the published constants (`BoundaryExhaustionAcceptance`, `FullConverges`,
   `FullBuildingData.Valid`, `Gate3Accepted`, `Gate4Accepted` of `assembledFaceBuildings` with the published disc
   face buildings), not local copies. Only propext, Classical.choice and Quot.sound occur. Receipts for the four
   modules match.
2. The lane's `ConvergesAlong` is the body of the published `ParametrizedConverges` (`Iff.rfl`, compiled by the
   referee).
3. `nodeData_valid_swap` has only the original validity as hypothesis: every clause of `Valid` is symmetric for
   one node link. `fullConverges_swap` has no extra hypothesis. `mk_ne_mk_swap` needs different end lists of the
   two components, which holds for a main component against a disc. `not_gate3_and_gate4` uses only the
   limit-existence conjunct of Gate 4 and the exhaustion conjunct of Gate 3, with an explicit stationary face.
4. Non-vacuity, compiled by the referee: for the retained local datum S (0 < ε < π) and for the base stage of any
   graph with an edge, a stationary face exists, so Gate 3 ∧ Gate 4 of the published assembly is false there
   (`RefereeRR.trine_gates_false`, `RefereeRR.base_gates_false`). Proper stages were not checked (they need one
   chord and one Maslov-two disc). Independently of Gate 4, the exhaustion hypothesis of
   `gate3Accepted_of_assembled` is false as soon as one admissible sequence converges to one disc-face building.
5. No published clause excludes a disc root: not `Valid`, not the external clause of `ParametrizedConverges`, not
   the face or interior realization predicates, not the gates; `BuildingReparametrizes` pins the root.

## What remains true

No Formalized Lean result becomes false or vacuous. The consumers of the gates and of exhaustion are conditional
adapters. Unaffected: the disc face buildings, face-building injectivity (its image is rooted at a main component
with the output end), the realization predicates, every proved convergence TO a designated building (native strip
convergence, broken-collar full convergence, the interior limit identity). Broken-pair faces are not affected (the
literal reversal is invalid). The Open action `face-list--disc-limits` is false as recorded until the repair; its
consumer `face-list`, and through it `strip-gluing`, waits for the repair.

## Recommended repair

Preferred: in the external clause of `ParametrizedConverges` (`JainFirst/NativeInterface/V2/Boundary.lean`) add
`external 0 = (0, 0)` — the output end of the sequence is end 0 of the root, the standard convention. This removes
every disc- or sphere-rooted limit and every re-rooting of a node building, and changes only the inner structure of
one conjunct. The published constructors already satisfy it by `rfl` (the strip-chain convergence and the
disc gauge clauses). Copies to update: the gauge-clause regrouping in `DiscGaugeClauses/Interfaces.lean` and
`ObsConverges` in `NativeStripConvergence/ReparamConvergence.lean`; the users that pass the clause through are
recompiled. `Rerooting.lean` is then retired; its swap theorems become the regression test.

Alternative or complement: a clause in `Valid` that the root has a nonempty end list. Every published constructor
satisfies it; it shifts the positional destructurings of `Valid`; it does not stop re-rooting of main–main trees.

Not recommended: identifying re-rootings in `BuildingReparametrizes` (heavier; it removes the root invariants that
face-building injectivity reads).
