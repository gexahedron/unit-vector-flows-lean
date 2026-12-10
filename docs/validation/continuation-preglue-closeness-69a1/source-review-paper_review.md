# Independent source review: continuation preglue closeness

Reviewer: `paper_review`, separate from the authors of the modules listed
below. Date: 2026-12-10. Action:
`continuation-maps--breaking-preglue-closeness`; coordination claim: #217.

## Scope and finding

The listed sources match the original action at source level. They compare
the original continuation sequence with the literal retained negative or
positive preglue on the **entire compactified square**, including both
infinite tails and the complete joining neck. The comparison retains the
supplied central component, autonomous representative, full endpoint paths,
chord-flow coordinates and normalized neck sequence. The central component
is not translated. Every analytic confinement input is discharged for all
nine original `PaperContinuation` constructors and every stored family
member.

This document records mathematical and statement review. It does **not**
certify Lean elaboration, complete compiler receipts, exhaustive axiom/type
audit results, checkpoint compatibility, or blueprint acceptance. Those
require separate source-qualified evidence. In particular, the initial
two-root energy checkpoint does not certify the later final paper theorem.

I did not author the modules in the following table. My own
`EnergyExhaustion`, `NativeResidual`, `Readings`, and `NormalizedControl`
modules are excluded from this independent-review claim; another agent
reviewed those sources.

## Reviewed source identity

The checkout HEAD at this review was
`88d7ad67de4a5692d968bf14b8a15c47be021f30`. The final `NativeProperty`,
`Paper`, and `OriginalConvergence` modules were present in the worktree and are identified by their
full hashes below. All paths are under
`JainFirst/Unconditional/ContinuationPreglueCloseness/`.

| Module | SHA-256 |
| --- | --- |
| `TwoLevelControl.lean` | `f9b7430b2cf0a90d1d23d40fa0aba275b9740751d80a0db1d000a8a014a4a9ea` |
| `NativeControl.lean` | `bb1bfa8f5e982455ac9e9be87c774cb441e02f0d87e863624e7fc6418c88858b` |
| `NativeConfinement.lean` | `32bb803e60962fec5a4950c69d8ed91f77d8022266f6d5221436743e26288eec` |
| `CompactControl.lean` | `720547f926f19659792b5ec2cd17b7429128e218ecce15c1db58e6dedfda7a05` |
| `MovingControl.lean` | `79285c320a2452e2adfd6fe59da65c63778ab0a68cb04d5bc2cfc3830b0db75c` |
| `PaperControl.lean` | `577b3a447fa7d5879f29f787839a3453ae77a5d43e58000809548ac749565200` |
| `Windows.lean` | `6ea3882ef2ac6d69dfc25af47db4a3832a8fbeda1e256f2b2b0713c0b633351e` |
| `PreglueValues.lean` | `85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51` |
| `NativeComparison.lean` | `490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16` |
| `NativeProperty.lean` | `fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575` |
| `Paper.lean` | `7dbcb0c933355b83b5604b8d6211a6075344ccf7cdb77503899c1ef654ae5b89` |
| `OriginalConvergence.lean` | `5886245a0594eaec89ef8701549dd16643cb5187d91aa26f60f1967df92b111b` |

## Original contract and exact assumptions

The original blueprint action fixes the same selected problem and allowed
breaking used by `continuation-maps--breaking-preglue`. The latter explicitly
fixes a native continuation component and a fixed autonomous representative;
its coordinates are selected once from the endpoint datum and matched full
chord. The existing preglue producers are universal in the actual matched
component pair. Therefore a result universal in the supplied coordinate
object and component pair applies to those exact retained objects without
choosing a replacement.

`NativeBreakingPreglueCloseness` quantifies over each of those actual
objects before its hypotheses. For each sign its inputs are:

1. The original source sequence `w`, central component `centre`, endpoint
   component `u`, full input/output and matching Hamiltonian chords, and
   chord-flow coordinate object `C`.
2. The original endpoint centres `a`, escaping to the correct signed end;
   the supplied necks `R` tending to positive infinity; and precisely the
   physical phase normalization error `R n - |a n| → 0`.
3. Original `SmoothReading` convergence on compact subsets of the closed
   physical strip, at centre zero for `centre` and at `a` for `u`.
4. Convergence of the original physical energies to
   `centre.energy + u.energy`.
5. The eventual actual `NegativeBreakingPreglueAtLength` or
   `PositiveBreakingPreglueAtLength` certificate for this same `C`, `centre`
   and `u`.

These are the declared outputs of the action's original convergence,
normalization and preglue prerequisites. The finite-dimensional retained
chart models satisfy the explicit `ProperSpace` chart-model requirement.
There is no new assumed no-neck estimate, local proximity hypothesis,
energy-density convergence hypothesis, endpoint extraction theorem, choice
of subsequence, or analytic confinement property in the paper conclusion.
The original convergence and phase-normalization construction nodes remain
upstream obligations; this contribution does not prove or silently assume
that the whole Jain proof is unconditional.

The final conclusion is convergence to zero of the metric distance in
`ContinuousMap` from `(w n).map` to the actual
`negativeBreakingPreglue C centre u (R n)` or
`positiveBreakingPreglue C centre u (R n)`. On the compactified source square
this is the uniform metric, not merely convergence on finite strip windows.

## Mathematical checks

### Native confinement keeps the actual sequence and centres

`NativeControl` derives a bound for the full original energy sequence from
its convergent original total-energy sum. Its call to the existing
`eventually_slice_near_chord` theorem uses exactly the two centres `0` and
`a`; the far-window energy hypothesis comes from the energy-exhaustion
modules, rather than a new no-neck premise. The extraction input yields
actual endpoint chords of the same signed datum, including their full
transverse paths.

`TwoLevelControl` uses finite separation of those full chord sets and the
two supplied component readings to identify the chord in each remaining
region. Its clipping of a finite prefix to order the two centres is
internal: eventual equality restores the original `a` in every conclusion.
The negative conclusion controls the output tail, matching neck and input
tail at the correct signed positions. The positive conclusion reverses
the component order while preserving the original full outer paths.

`CompactControl` supplies endpoint extraction and exact collars from the
same stored compact continuation family and selected member.
`MovingControl` uses the original selected cylindrical data and moving
lower track, with its compact target window and original complete finite
endpoint-chord sets. Neither changes the continuation datum or replaces
moving boundary conditions with fixed ones.

### The comparison covers all longitudinal regions

`Windows.twoLevel_comparison` takes two arbitrary centres `a` and `b` with
gap tending to infinity. It enlarges a fixed component window until all
four limiting component ends and the complementary controls have the
required bound. The condition `b - a ≥ 2T + 2` puts the entire midpoint
window inside the joining interval. Each exterior is partitioned into its
outer tail, finite component window and inner end. All of these regions
are checked; no bounded-neck restriction replaces the full neck.

`compactReading_uniform_slices` turns the original closed-strip compact
reading into convergence in the metric of complete transverse paths,
uniformly over the bounded longitudinal interval. The use of half the
tolerance makes the passage from pointwise slice bounds to the continuous
map supremum estimate valid even when a supremum is attained only as a
limit.

### The literal retained preglue is used

`PreglueValues` proves small displacement of the flowed chart splice from
the actual common full chord. Only the two original common-face identities
are needed for this estimate; no fixed-boundary assumption is added.
The negative and positive splice formulas are read from the actual
`AtLength` certificate, preserving the original moving tracks.

The global assembly checks each finite physical point against the exact
exterior formulas and treats both compactified end faces separately using
their full path identities. The negative exterior uses `u(s + R, t)`;
the positive exterior uses `u(s - R, t)`. These are the signs specified
by the original preglue action.

`NativeComparison` combines the unchanged central compact reading, the
same autonomous reading at its normalized centre, and the transported
three-region controls. The error budget is explicit: component and splice
bounds at `ε/4` give every point distance below `ε/2`, which gives the
uniform distance at most `ε/2 < ε`. Its conclusion therefore includes
the entire compactified square, not merely its dense finite part.

### All original paper constructors are present

`PaperControl.paperBreakingConfinement` discharges the native confinement
inputs for ordinary, compact physical, compact final, both incoming
comparison directions, selected compact, both selected incoming
directions, and selected moving problems. It quantifies over every member
of the same stored family. The ordinary constructor includes the empty
stage, and the selected-moving constructor keeps either original moving
direction.

`Paper.paperBreakingPreglueCloseness` applies the native comparison to
that same per-constructor confinement. It introduces no new selections.
The statement remains universal in the original chart object, so it
specializes to exactly the coordinate choices already retained by
`ContinuationBreakingPreglue.Paper`.

## Quotient convergence and manuscript correspondence

The fixed-representative strip-level input in the active action is exactly
what the final native property consumes. The existing
`ContinuationLimitUniqueness.NegativeConverges` and `PositiveConverges`
definitions additionally package their autonomous representative and
centres existentially, together with the original quotient identity.
`OriginalConvergence.negativeConverges_preglue_closeness` and its positive
counterpart unpack those witnesses exactly once. Their conclusions retain
the same representative, centres, quotient equality, original smooth
readings and energy convergence, followed by uniform closeness for every
supplied coordinate object and normalized neck sequence. Neither equates
the original witness with a different preselected representative of the
same quotient. The two short proofs call the corresponding sign of the
same native property with those exact witnesses. This additional direct
interface is faithful to the existing convergence definitions.

In `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, the continuation
paragraph in section 3 passes from compactness up to breaking to the chain
maps and inverse chain homotopies by breaking and gluing. The reviewed
action supplies a concrete part of that passage: the complete uniform
comparison needed to put a nearby broken sequence into the retained
preglue neighborhood. I found no conflict with the manuscript and no
manuscript correction required by this action. The theorem does not claim
the later local surjectivity, inverse, gluing count, or chain-map identity.

## Acceptance still required

Before promoting the action, bind the final source hashes to successful
fresh checks of every owned root, verify exhaustive actual-origin
declaration coverage and standard-axiom closure, and independently review
the recovered producer evidence and cache provenance. Re-review source
changes after the hashes recorded above. A successful raw-evidence
collector is transport evidence only and does not discharge these gates.
