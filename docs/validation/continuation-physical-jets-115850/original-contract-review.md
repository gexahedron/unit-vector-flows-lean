# Independent original-contract review: continuation physical jets

Reviewer: `ownership_review`, session `115850e0e6c5`, 9 December 2026.

Action: `continuation-maps--breaking-physical-jets`, claimed in issue #152.
This document reviews the original contract and the proposed reduction. It is
not acceptance of an implementation or compiler evidence.

## Original mathematical obligation

Fix the same selected continuation problem, original positive weight, full
endpoint chords, retained preglue and frame family, and a supplied coherent
correction family. For every allowed breaking and every sequence of its necks
tending to infinity, the literal corrected maps must converge to the central
continuation component without translation and to the autonomous component
after the prescribed end translation. Every chart derivative must converge
uniformly on every compact subset of the closed strip whose limit image lies
in the chart domain. This is a whole-sequence conclusion, including both
boundary lines; a subsequence or interior-only conclusion is insufficient.

Correction existence, original smooth recovery, the original pointwise equation
and original finite energy remain the action's explicit predecessors. The
argument may consume their actual conclusions on the same maps. It may not
assume convergence of the corrected maps, new gradient bounds, a replacement
family, or a more favorable completion as additional final premises.

## Exact shifts

The original `ContinuationBreakingPreglue/Main.lean` supplies these equalities.

| Breaking | Central formula | Exterior formula | Recover the end component by evaluating |
| --- | --- | --- | --- |
| Negative | `g_R(z) = w(z)` when `-R/2 + 1 <= z.1` | `g_R(z) = u(z + (R,0))` when `z.1 <= -R/2 - 1` | `g_R(z - (R,0))` |
| Positive | `g_R(z) = w(z)` when `z.1 <= R/2 - 1` | `g_R(z) = u(z - (R,0))` when `R/2 + 1 <= z.1` | `g_R(z + (R,0))` |

The source shift convention is therefore `-R` at the negative end and `+R` at
the positive end. Both central components remain untranslated. The half-neck
splice location must be respected in compact-window threshold estimates.

## Same-family coverage

`RetainedPaperFrames` and `ContinuationSmoothRecovery.PaperSmoothRecovery`
dispatch over exactly these nine original constructors:

1. `ordinary`
2. `compactPhysical`
3. `compactFinal`
4. `ordinaryToIncoming`
5. `incomingToOrdinary`
6. `selectedCompact`
7. `ordinaryToSelectedIncoming`
8. `selectedIncomingToOrdinary`
9. `selectedMoving`

The first eight use compact retained frame families. `selectedMoving` retains
the supplied `forward : Bool`, so both moving directions must be covered.
Every branch quantifies every member of its stored family and both breaking
signs. A proof for an arbitrary supplied `RetainedPaperFrames` value is stronger
and safer than one that silently chooses `retainedPaperFrames` again: the
equation-continuity construction may supply a jointly certified selection.

The accepted smooth-recovery interface quantifies every zero in the full
original tube region. `RecoveredMap` provides physical closed-strip smoothness,
the complete original boundary tracks including all four corners, complete
endpoint paths, and uniform end limits. It does not contain equation, energy,
or convergence-to-breaking fields. Its coherent-state consumer uses the same
state function and original threshold; it needs only region membership and
the original restored zero equation.

There is no general coherent-continuation correction record in those recovery
interfaces. A universal lemma for supplied regional zeros with a decaying norm
is legitimate supporting work, but the final public contract must explicitly
derive that decay from the original correction clause. An assumed vanishing
norm must not become an unexplained additional final hypothesis.

## Bootstrap review gates

The main reduction should establish the following in order.

1. Derive a uniform physical displacement modulus for the original full-radius
   tube from its actual coefficient/readout control and weighted value bound.
2. Use the original correction size bound and the exact central/exterior
   preglue equalities to prove closed-strip compact-uniform value convergence.
3. Upgrade these same maps by their actual continuation equation and boundary
   geometry to every physical chart derivative.
4. Dispatch the result over all nine families without reselecting frames,
   changing weights, or narrowing the physical target claim.

Existing `compact_native_window_smooth_and_jets` and
`native_moving_window_smooth_and_jets` in
`ContinuationCentralEquationPassage` include a uniform embedded gradient
premise on compact windows. If used, that premise must be proved internally.
The ordinary `nativeStageStrip_smooth_convergence_of_locallyUniformly` has no
caller-supplied gradient premise, but applies to global autonomous strips. A
translated continuation recovery is only eventually autonomous on each fixed
window. It must not be reclassified as a global autonomous strip by changing
its datum.

At the moving end, retain the original graph gauge and boundary track. A
proof for a straightened map must include the actual smooth physical readback.
Passing from complex to real coordinates must preserve `iteratedFDerivWithin`
on the full closed strip. Eventual local identities must hold on neighborhoods
before they are used to identify derivatives.

## Manuscript correspondence

The manuscript invokes ordinary continuation chain equivalences in Section 3
and breaking/gluing of both moving comparison directions in Section 3.1.
Physical-jet convergence is a precise analytic component of those gluing
claims. The inspected original contract does not require a manuscript change.
No assertion is made here that the remaining gluing, collar, compactification,
or weighted count identities have been completed.

## Reviewed source identity

The original preglue, retained-family dispatch and manuscript were read from
checkout `c6294c2b1f74f15914a39510a0366fac4b9535ad`.

| File | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean` | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean` | `3e6b137d1954fb301e3a1480b8c6a5383a56b214023326625dae8136c8314dbd` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |

The current accepted smooth-recovery files were also read directly through
GitHub; their Git blob IDs are:

| File within `JainFirst/Unconditional/ContinuationSmoothRecovery/` | Git blob |
| --- | --- |
| `Interfaces.lean` | `24fc0b031212e0bf4365dd72e92e0c5b83e2011f` |
| `Consumer.lean` | `798aa4e0c69c26fb51999b7fc2698389794e145f` |
| `Paper.lean` | `2001b571a71ee0aa4616e1fbd03dafe547436d95` |

## Review status

Original scope, sign conventions, same-family interfaces and manuscript fit:
reviewed. Implementation completeness, exact final exported theorem types,
fresh strict compilation, exhaustive origin/axiom audit and executable-artifact
acceptance: pending. The blueprint action remains Open.
