# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: collar-coverage--disc-native-convergence

Source: `research/agents/weight_actions/discnativeconvergence/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee dncref, 8 Dec 2026)

Action `collar-coverage--disc-native-convergence`. The referee is an independent agent that did not write the
sources. It delivered its report to the coordinator as a message; this record is written by the coordinator from
that report. The referee's compiled check is `research/agents/disc_native_convergence/referee/dncref_Check.lean`
(leanq check, agent dncref, exit 0, no warnings).

### Verdict: YES, with two wording changes

No new mathematics is required. The record names one retained reading per family (finding 2), and a module
docstring that cited two nonexistent names was corrected and the affected modules rebuilt before publication
(finding 3). The inputs the proof uses are added (finding 4).

### Findings

1. NOTE. The statements match the record clause by clause. The strips are the retained native strips of the
   configurations, nonstationary for every m; no prefix is discarded and no subsequence is taken. Nodes; positive
   scales tending to zero; the translated maps converge to the stationary strip away from the node with every
   chart derivative within the closed strip, uniformly on compact sets off the node; the side-coordinate
   rescalings, in the published insertion convention, converge on every compact subset of the closed upper
   half-plane with every chart derivative; the limit is literally the face's own representative in the marked
   half-plane coordinate, with no re-choice; the energies tend to 2π, from area = π·Maslov on every label. All of
   these are fields of one structure with the strips as its parameter. The gauges are read as translations and
   rescalings by proof, not by assumption; no disc is re-extracted and no converse is asserted.
2. MUST-FIX record wording (applied). The readings are separate chosen terms. The carrier reading and the family
   reading of the same face are the same object (compiled by the referee for the stages); the generic reading has
   a different type and its nodes and scales are not proved equal to the family readings. The record designates
   the carrier readings as THE retained readings, so that consumers never mix readings.
3. MUST-FIX docstring (applied). Two names cited in the module docstring of `Main.lean` did not exist.
4. NOTE (inputs). All three recorded inputs are used. Used but not recorded: the native strip convergence (the
   observation form of convergence, two-point charts, the Möbius lemmas), the disc-vertex map clauses (the moving
   composition lemma for chart derivatives), the disc gauge clauses (the smooth locus of the disc building), the
   punctured-level clauses (the predicate of convergence off a set), the round minimal-disc charts (the area
   identities) and the disc residual (the carrier types). None descends from this action. No input is unused.
5. NOTE (re-rooting). The premise is convergence to the strip-rooted designated building. The theorem is true and
   meaningful before the planned repair and stays true and non-vacuous after it; one destructuring pattern must
   then gain a conjunct.
6. NOTE (consumer fit). The slice normalization takes exactly the named structure as its premise. The preglue
   closeness of another session uses the same conventions (fixed node, the complex form of the rescaled point, the
   closed half-plane, the same marked disc); small bridges (translating the strips so that the node is fixed,
   passing to locally uniform convergence, the area of the unnormalized representative) belong to the consumer.
7. NOTE. Not provided and not required: energy capture inside the rescaled windows, a comparison of two readings,
   the preglue's own rescaled convergence. The equation and class clauses of the convergence are unused.
8. NOTE (soundness). The Möbius normal form needs no label hypothesis. No sorry, axiom, native_decide, unsafe; 170
   guards covering every declaration and structure field; the scan pins 258 constants; receipts for the twelve
   modules match; no existing file edited.

### Hypotheses

The generic theorem: a compact target, two-point charts, the disc-face inputs, distinct designated labels — all
discharged for the required families — and the convergence to the designated building, which is the record's
premise. The family and carrier theorems: only the data and that convergence. No extra mathematical assumption;
nothing assumed amounts to a conclusion.

### Coverage and compiled check

Every proper stage, the base stage and the local datum; every native face is a carrier face; both sides. The
referee applied the generic theorem with the published discharges for a proper stage, the family theorems for the
base stage and the local datum, the carrier forms on both sides, and proved the coincidence of the carrier and
family readings for the stages. Only propext, Classical.choice and Quot.sound occur.
