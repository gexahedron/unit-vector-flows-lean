# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--breaking-preglue

Source: `research/agents/weight_actions/breakingpreglue/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee cbpref, 8 Dec 2026)

Action `continuation-maps--breaking-preglue`. The referee is an independent agent that did not write the sources.
It delivered its report to the coordinator as a message (subagents cannot write report files in this setup); this
record is written by the coordinator from that report. The referee's own compiled check is
`research/agents/continuation_breaking_preglue/referee/cbpref_Check.lean` (302 lines; leanq check, agent cbpref,
exit 0, warnings as errors), with its output in `cbpref_Check.out`.

### Verdict: YES, with changes to the record only

The action may be marked Formalized as recorded once the record's inputs are corrected (finding 1) and its
assumptions say what is proved and which coordinates are retained (findings 2 and 3). The Lean code needs no
change. Nothing is blocking. All three changes are applied with this status change.

### Points checked

1. Signs and conventions. `ContinuationStrip.map` at `chordStart` is the output end (s → −∞). Negative breaking:
   the map equals w for s ≥ −R/2 + 1 and u(s + R, t) for s ≤ −R/2 − 1; its faces are the output chord of u and the
   input chord of w. Positive breaking: w for s ≤ R/2 − 1, u(s − R, t) for s ≥ R/2 + 1. Only u is translated.
   Off the window on the side of w the map is exactly w, also where K differs from the end datum.
2. Continuity. `continuous_raw` is a proved field (from `continuous_compactifyStrip`); for R ≥ R₀ the retained
   family is the raw compactified formula, so the fallback in its definition is never taken there.
3. Coordinates. `ChordFlowCoordinates` records the jointly smooth Hamiltonian flow of the end datum, a smooth
   inverse family and the full chord γ t = flow t (γ 0); ONE chart, centred at γ 0 only, flattens L₀ and
   flow 1 ⁻¹' L₁. No chart covering the chord is assumed. Zero-Hamiltonian data use the identity flow; the moving
   class lives on the noncompact ambient and needs no compactness.
4. Every matched pair instead of allowed breakings: nothing is lost. The family is a function of the coordinates,
   w and u; index, nonstationarity and isolation are not used by the construction and are supplied to the
   consumers by their own inputs.
5. The three unused inputs mean the record over-listed its inputs, not that the proved statement is narrower: the
   C⁰ splice, smoothness and the equation off the window follow from the collar, continuity of the compactified
   pieces and the coordinates.
6. The three uncovered classes are not required: the regular member is selected only over `PaperContinuation`
   (`exists_oneParameter_for_paperContinuations_mem_ball`), and none of the three is one of its constructors.

### Findings

1. MUST-FIX (inputs; applied). Not used: `continuation-analysis--end-jets`, `mixed-regularity--selected-end-jets`,
   `decay`. Used: the problem type `PaperContinuation` (`continuation-regularity`); the selected charts at the
   stage chords (`strip-gluing--stage-preglue`); the base-stage chord nondegeneracy
   (`mixed-regularity--base-stage`); the final-frame nondegeneracy and the zero-Hamiltonian end witnesses
   (`continuation-analysis--common-weight`); the complementary tangents of the retained cylindrical labels
   (`cylindrical-test-curves--label-transversality`); the exact collars (`continuation-data`). None of the new
   inputs descends from this action. The consumers that need jets and decay list them themselves.
2. MUST-FIX (wording; applied). The record must say that the construction is proved for every matched pair and
   that index zero, index one, nonstationarity and the isolated class are not used; the threshold R₀ ≥ 4 is
   existential and may be increased.
3. MUST-FIX (wording; applied). The coordinates are separate choices per presentation, so a consumer that
   re-derives them gets a different family. The record names the exact definitions per constructor:
   `stageCoordinates` (ordinary); `stageCoordinatesOn … (compactIncoming_support_eq edge hR s).symm` (ordinary end
   of the incoming constructors); `cylCompactCoordinates … (paperEnd hQ i)` (physical ends);
   `cylCompactCoordinates … (hQ p i).2.2.2.2.2.1` (selected ends); `cylFinalCoordinates … rfl i (paperEnd hQ i)`
   (final ends); `movingCollarCoordinates … chordStart (!forward)` / `… chordFinish forward` (selected moving).
4. NOTE. The selected-moving statement uses `ContinuationData.movingLowerTrack`; the regularity selection uses
   `NativeCylindricalSelectedComparison.movingLowerTrack`. The two are definitionally equal (compiled).
5. NOTE. Continuity of R ↦ U_{b,R} and bounds uniform in R are not proved here; they are not in the record. The
   consumers can derive them from the exposed definitions, formula and window.
6. NOTE. The values of the family for R < R₀ carry no information; consumers must use R ≥ R₀.
7. NOTE. The frame normalization of the stage charts is dropped; a linear change of chart leaves the splice
   unchanged.
8. NOTE. A few private published lemmas are reached through `import all`. Sound, but dependent on private names.
9. NOTE. The author's plan note still says the wrapper is not claimed; `Paper.lean` supersedes it.
10. NOTE (soundness). No sorry, axiom, native_decide or unsafe. `Audit.lean`: 205 guards, exactly the 205
    non-internal, non-private constants of the seven modules (name sets compared). `AuditScan.lean`: 397 constants,
    equal to the referee's own count. Receipts: nine modules, all match. No tracked file changed.
11. NOTE (coverage). "Their exact final-time transports" in the end-window passage names endpoint data used inside
    that proof, not further continuation problems. The breakings of the homotopy data belong to the separate
    action `continuation-homotopies--end-breaking-preglue`.

### Coverage

Every member of the family of each constructor, both sides, with no remaining hypothesis: ordinary (every stage,
the base stage included); compactPhysical; compactFinal; ordinaryToIncoming and incomingToOrdinary;
selectedCompact; ordinaryToSelectedIncoming and its reverse; selectedMoving. Classes of `continuation-data` that
are not selected problems: arbitrary compact pairs and cross-stage pairs (conditional on coordinates); final-time
frame pairs (not covered); the baseline cylindrical family (covered for edge ∉ s given the end certificate; not
covered for edge ∈ s).

### Compiled check

The referee applied `paperBreakingPreglue` to the constructors ordinary (negative side, every clause read at
T ≥ R₀), ordinary at the base stage (positive side), compactFinal (both sides), compactPhysical,
ordinaryToSelectedIncoming (both ends) and selectedMoving (both sides, typed with the regularity's own track), and
checked that `w.equation` is literally the vanishing of `continuationNativeResidual`, that the retained map is the
raw formula for T ≥ R₀, and the positive end swap. All final theorems depend only on propext, Classical.choice and
Quot.sound.
