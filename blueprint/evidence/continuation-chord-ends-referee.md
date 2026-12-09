# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--central-level-chord-ends

Source: `research/agents/weight_actions/chordends/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee cceref, 8 Dec 2026)

Action `continuation-maps--central-level-chord-ends`. The referee is an independent agent that did not write the
sources. It delivered its report to the coordinator as a message (subagents cannot write report files in this
setup); this record is written by the coordinator from that report. The referee's own compiled check is
`research/agents/continuation_chord_ends/referee/cceref_Check.lean` (leanq check, agent cceref, exit 0, warnings as
errors), with its output in `cceref_check2.txt`.

### Verdict: YES, with changes to the record only

The action may be marked Formalized. No code change is needed and nothing is blocking. The published theorems state
the recorded statement with honest hypotheses, and every required selected problem is covered with nothing left to
discharge. Three record changes were required and are applied with this status change: the inputs (finding 1), the
wording on the finite-neck homotopy data (finding 2) and the wording on the adapter from the producer's output
(finding 3).

### Findings

1. MUST-FIX (inputs; applied). `continuation-analysis--end-jets` is not used: the record itself says end jets
   assume endpoint chords and are not the endpoint-existence argument, so that input was over-listed. Results the
   proof uses: the local gradient estimate of `continuation-analysis--end-window-passage`; the tangent domination
   of `continuation-maps--small-energy`; the final-frame nondegeneracy and branes of
   `continuation-analysis--common-weight` (already an input); the stage nondegeneracy of `ordered-levels` (every
   stage, the base stage included); the chord-flow nondegenerate pairs of
   `cylindrical-test-curves--end-nondegeneracy`; the complementary tangents of
   `cylindrical-test-curves--label-transversality`; the zero Hamiltonian and the collar fields of
   `cylindrical-test-curves--selected-comparison-endpoints`; the exact collars of `continuation-data`; the problem
   type of `continuation-regularity`. None of them descends from this action.
   `continuation-maps--central-removable-singularities` is not an input: the theorem starts from its output, and
   the consumers list it.
2. MUST-FIX (wording; applied). "The Lean object of H_τ does not exist" was inaccurate. The selected H_{τ,c*} of
   the Open action `continuation-analysis--parameter-data` is not constructed, but a published candidate exists
   (`translatedData` with `translatedData_exact_tails`, and the round-trip track with its collar lemmas), whose
   exact tails are the generic theorem's collar hypotheses. Leaving the exact tails to the action that constructs
   the datum is consistent with the record: all three consumers of the finite-neck case have that action upstream.
3. MUST-FIX (wording; applied) and a recommended adapter. The hypotheses on the map are literally the producer form
   of `CentralContinuationLimits`. The whole-strip map now comes from the Formalized removable-singularity action,
   whose outcome is in another form (the equation as ∂ₜ − X = J∂ₛ, traces indexed by s, confinement in a compact
   carrier, density integrable on the closed strip). A consumer owes a short adapter (J² = −1, re-indexing of the
   traces, closure inside the carrier, equal densities); the referee compiled it in about 25 lines with no new
   hypothesis. Similarly, a consumer that wants a `Strip` of an autonomous datum owes the converse of
   `Strip.toContinuation`, also compiled by the referee from the lane's public lemmas.
4. NOTE. `EndpointRegime` renders "retained nondegenerate asymptotic operators" by the published
   `NondegeneratePair`, in two regimes: zero Hamiltonian with the identity flow on any target, or a compact target
   with the chord flow. The dichotomy is a restriction not in the record; every required endpoint datum falls in
   it (stages and compact cylindrical ends: compact; final frames: zero Hamiltonian; the retained moving ends:
   zero Hamiltonian, noncompact). A noncompact target with a nonzero endpoint Hamiltonian is not covered and not
   required.
5. NOTE. Compact image closure and finite energy are literally in the record; neither amounts to a conclusion. The
   input is a map on the whole closed strip. No chord, end convergence, tail estimate or end jet is assumed.
6. NOTE. Orientation is correct: the output of the `ContinuationStrip` is the end s → −∞ and is the chord of the
   negative end datum; this matches `continuation-data` and the regularity and removal predicates.
7. NOTE. Not packaged, all instances of the generic or collar theorem with published regime lemmas: the final-time
   families that the removable action also completes, the seed moving families, per-constructor autonomous end
   levels. None is a `PaperContinuation` constructor.
8. NOTE. The statement quantifies over every member of each family, so it covers the selected one; the completed
   map is the given map; the chords are unique uniform limits; nothing is reselected.
9. NOTE. The embedding of the target into a complete normed space is an auxiliary hypothesis, discharged by the
   sphere-product inclusion and by the cylindrical ambient inclusion.
10. NOTE (soundness). No sorry, axiom, native_decide, unsafe or admit. `Audit.lean`: 119 guards, exactly the 119
    public declarations. `AuditScan.lean`: 267 constants. Receipts: twelve modules, all match.

### Coverage

All nine `PaperContinuation` constructors, every member, no remaining hypothesis: ordinary; compactPhysical;
compactFinal; ordinaryToIncoming and incomingToOrdinary; selectedCompact; ordinaryToSelectedIncoming and its
reverse; selectedMoving. Autonomous data: `exists_continuationStrip_of_autonomous`. Recentered window limits: the
same two forms. Finite-neck homotopy data: the generic theorem only.

### Compiled check

Five constructor applications of `paperLimitLevelsComplete` (ordinary with the full conclusion, compactFinal,
selectedCompact, ordinaryToSelectedIncoming, selectedMoving), the autonomous form on a stage datum, the adapter
from the removal outcome and the converse of `Strip.toContinuation`. All depend only on propext, Classical.choice
and Quot.sound.
