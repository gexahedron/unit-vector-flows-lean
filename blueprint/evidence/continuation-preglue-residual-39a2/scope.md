# Original continuation preglue residual — accepted

This contribution closes exactly `continuation-maps--breaking-preglue-error`.
The original statement and assumptions are preserved in `original-action.json`.
The independent referee accepts proof `f02f13163d0743de61a7ad85c40cfc55db97dc4c`;
see `independent-final-review.md` and `independent-final-evidence.json`.

## The proved statement

For every required original continuation problem, every member of its stored
family, both breaking signs and every allowed matched breaking, the actual
retained restored completed section satisfies

```text
exists κ > 0, exists C ≥ 0, exists R₀ ≥ T.start,
  for every R ≥ R₀ and every hR : T.start ≤ R,
    norm ((T.frames R hR).sectionMap 0) ≤ C * exp (-(κ * R)).
```

The norm is the original `StripLp 4` norm. The positive weight, full endpoint
chords, selected problem, preglue, supplied retained frame family, and encoded
phase/correction choices remain fixed. Constants may depend on the fixed
breaking and family; they are chosen before the neck length. Only the
admissible threshold needs to increase.

`paperResidualBounds` applies to every supplied original `RetainedPaperFrames`.
`retainedPaperResidualBounds` specializes it to the exact existing
`retainedPaperFrames` choice. `ResidualDecay.centreEstimate` supplies the
explicit nonvacuous threshold, and `ResidualDecay.mono` permits its increase
while retaining the same sections and constants.

## Complete original paper coverage

The dependent match covers every original `PaperContinuation` constructor:
`ordinary`, `compactPhysical`, `compactFinal`, `ordinaryToIncoming`,
`incomingToOrdinary`, `selectedCompact`, `ordinaryToSelectedIncoming`,
`selectedIncomingToOrdinary`, and `selectedMoving`. Every stored member is
quantified. The selected moving branch includes both original directions;
all compact and moving conclusions include both breaking signs.

The final paper theorem takes the original geometric/problem parameters,
`EndMembers`, test window and `OriginalPacketCylindricalWeight`. Its proof
discharges endpoint-rate suppliers, raw coordinate tails, physical residual
bounds and frame-norm estimates. None is added as a new final hypothesis.

## Mathematical argument

1. The original packet weight supplies endpoint decay rates. For each fixed
   matched breaking, their minimum gives a common rate λ strictly above the
   same retained δ.
2. Full-chord relative first jets transfer to the original inverse-flow
   coordinates. The chord's time derivative is retained; no constant-chord
   substitution is made.
3. The actual Hamiltonian flow equation cancels the Hamiltonian term. A
   fixed compact coordinate ball bounds the remaining coefficient, including
   for the noncompact moving target.
4. The original preglue has its physical defect supported in the literal
   width-two window centered at either −R/2 or R/2. Only the autonomous
   partner is translated. The defect is bounded by a fixed multiple of
   exp(−λR/2), using the exact original collars and preglue certificates.
5. The retained readout identity and its compact feature carrier give a
   uniform bound for the actual centre frame. The restored section's
   almost-everywhere identity transfers the physical estimate to its actual
   weighted L4 norm.
6. On either window, exp(δ|s|) ≤ exp(δ) exp(δR/2), and the window measure is
   two. This yields κ = (λ−δ)/2 > 0, with fixed factors exp(δ) and 2^(1/4)
   alongside the physical and frame constants.

## Exact validation

[Hosted run 48248844443](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48248844443),
attempt 1, job `148113938160`, checked the exact proof using controller
`399abc9d6dca5c268b15f92975cb2b77b5c3da51`.

- All **12 owned roots passed freshly**, with warnings as errors, stable
  source/import hashes and all **72 output companions**.
- The inherited cache was source-qualified through the unchanged native
  no-build/rehash gate: **3,084 project modules**, **40,092 companion records**,
  and no cached owned outputs.
- The exhaustive audit checked **243 actual-origin declarations** in all
  **11 implementation origins**, including **124 private declarations**.
- It required **58 public heads**: 45 theorems and 13 definitions, and printed
  their complete types plus all five contract definition bodies.
- Every recursive axiom dependency is among `propext`, `Classical.choice`
  and `Quot.sound`.

The independent reviewer corroborated provider metadata, ran the separate
verifier directly on the untouched original ZIP, and read all 58 printed
types and five bodies against the original contract and manuscript.
The result has `mechanical_checks_passed: true` and no errors; the separate
mathematical report accepts this original action.

The original provider artifact is `16258454438`, 11,710,249 bytes, SHA-256
`99c216b746d6330488417c00e2e4b48080676b5dae0c9d28c9b40a31ff463a9d`.
Its exact bytes are preserved as consecutive binary parts. `REPLAY.md`
explains reconstruction and independent evidence checks. Earlier failed
checkpoints remain diagnostic; no missing success receipt is filled from a
different run.

## Manuscript and remaining scope

The manuscript alignment and complete original-contract reviews found no
mismatch requiring a paper amendment. This fills the quantitative residual
estimate used by the paper's continuation construction in §3, using the
original fixed common weight.

The action retains its seven original prerequisites. Global prerequisite
selection, neck continuity, inverse operators, correction families, gluing
solutions, orientations and counting identities remain separate actions.
Existing peer sources and ownership are preserved; the downstream coherent
correction-family action is not promoted by this contribution.
