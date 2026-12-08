# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--level-chord-matching

Source: `research/agents/weight_actions/chordmatching/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee clmref, 8 Dec 2026)

Action `continuation-maps--level-chord-matching`. The referee is an independent agent that did not write the
sources. It delivered its report to the coordinator as a message (subagents cannot write report files in this
setup); this record is written by the coordinator from that report. The referee's own compiled check is
`research/agents/continuation_chord_matching/referee/clmref_Check.lean` (leanq check, agent clmref, exit 0, warnings
as errors).

### Verdict: YES

The action may be marked Formalized as recorded, for all nine `PaperContinuation` constructors. Nothing is
blocking. One wording fault of the lane was to be kept out of the record (finding 3); findings 4–6 concern the
fit with later consumers. After the review the lane was completed accordingly before publication: the wrong
docstring was corrected, the referee's four producer compositions and its uniqueness theorem were moved into the
lane, and the level energies were exposed.

### Findings

1. NOTE — the neck proof gives FULL chord paths, not only endpoints. `eventually_slice_near_chord` concludes
   closeness of slices to a chord in the sup metric of paths; `matched_of_readings` turns it into equalities of
   paths; `Matched` is equality in C(ChordInterval, M). The argument is the manuscript's, by contradiction instead
   of an explicit regularity constant: bad points escape every centre; the published escaping-limit theorem gives
   a limit along a further subsequence; no concentration, because every window mass tends to zero; Fatou and the
   density readout give a zero-energy limit; chord ends and zero-energy rigidity make it a full chord; uniform
   convergence on a slice gives the contradiction. The further subsequences occur only inside this proof by
   contradiction.
2. NOTE — the same levels. The subsequence, centres, central limit and its punctures are literally the given
   ones. The escaping levels are the profile witnesses of the given energy budget, passed through the published
   removal packets; each is pinned by its recorded `NativeEscapingProfile` along the same subsequence at the same
   centre. The referee proved that a completed level at a centre is unique (equal strip maps off the punctures,
   equal full end chords), so any profile witness at that centre is the same completed level; the record's "very
   same selected finite-energy levels" holds.
3. MUST-FIX wording (corrected in the lane before publication). The lane's notes and a docstring said that no
   ordered-levels producer statement exists for compactPhysical, compactFinal, ordinaryToIncoming and
   incomingToOrdinary. That was wrong: the published producers cover them at the member p = 0 through the
   published equality of the end data. The referee compiled all four producer statements in the literal end data
   and their compositions with the matching theorem. The ordered-levels record is accurate, there is no producer
   gap, and this action is closed for all nine constructors.
4. NOTE (consumer fit; addressed). The chain is returned existentially; a consumer holding other witnesses relates
   them through the profile clause. The uniqueness theorem is now in the lane. Equality of the concentration sets
   across witnesses is not proved; attaching bubbles at the same punctures will need it.
5. NOTE (consumer fit; addressed as far as direct). Level energies were dropped in three places; they are now
   exposed.
6. NOTE (consumer fit; open). There is no refinement lemma for a matched chain under a further subsequence; it is
   mechanical (a profile refinement lemma is published, and the chords do not change).
7. NOTE. The final theorems do not take the realization clause or the bound N·χ ≤ B; they hold for every witness.
8. NOTE (soundness). No sorry, axiom, native_decide, unsafe or admit; the audit guards every public declaration
   and the scan pins the constant count (figures of the published state are in the action's evidence); receipts
   all match; no tracked file was edited.
9. NOTE. The three recorded inputs are all really used; other results used directly are transitive ancestors of
   them.

### Hypotheses

`paperLevelsMatch` has no hypothesis beyond the parameters of the problem type. Through its statement it
quantifies over the published ordered-levels output (the sequence with its energy bound, the centre refinement,
the central level, the vanishing escaping-window clause and the energy budget), every witness. The class theorems
take brane facts, chord-end statements and chord finiteness, all published and discharged per constructor. No
hypothesis amounts to a conclusion: no chord, neck estimate, matching or re-selected object is supplied.

### Coverage

All nine constructors: the matching theorem with no hypothesis left, and its composition with the published
producer statement (ordinary, selectedCompact, the two selected-incoming constructors and selectedMoving in the
lane from the start; compactPhysical, compactFinal, ordinaryToIncoming and incomingToOrdinary through the member
p = 0, compiled by the referee and now in the lane). The finite-neck homotopy data belong to the separate Open
action `continuation-homotopies--parameter-level-chord-matching`.

### Compiled check

The matching theorem applied to compactPhysical, compactFinal, ordinaryToIncoming and selectedMoving; four
producer compositions; uniqueness of a completed level at its centre; every producer witness gets the matched
chain for the same witnesses. All depend only on propext, Classical.choice and Quot.sound.
