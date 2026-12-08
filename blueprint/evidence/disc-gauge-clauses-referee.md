# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: ordinary-low-dimensional-compactification--disc-gauge-clauses

Source: `research/agents/weight_actions/discgauge/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee dgcref, 8 Dec 2026)

Action `ordinary-low-dimensional-compactification--disc-gauge-clauses`. The referee is an independent agent that did
not write the sources. It delivered its report to the coordinator as a message (subagents cannot write report files
in this setup); this record is written by the coordinator from that report. The referee's own compiled check is
`research/agents/disc_gauge_clauses/referee/RefereeCheck.lean` (leanq check, agent dgcref, exit 0, warnings as
errors), with its output in `research/agents/disc_gauge_clauses/referee/check-RefereeCheck.txt`.

### Verdict: YES — the action may be marked Formalized as recorded

Nothing blocking and nothing that must be fixed. The published theorems are the recorded statement with honest
hypotheses.

### What was checked

1. The predicate `GaugeClauses` (Interfaces.lean) is the literal copy of the domain, node-collapse, landing,
   breaking-collapse, external-end and side clauses of `ParametrizedConverges` (Boundary.lean:341–343, 360–395).
   Text comparison, and compiled: equality at reducible transparency with a copy extracted mechanically from
   Boundary.lean, and the six clauses obtained as the conjuncts 2, 4, 5, 6, 7, 8 of `ParametrizedConverges` at the
   same gauge family. The regrouping lemma `parametrizedConverges_iff_gaugeClauses` has the five other clauses
   literally.
2. The gauges `discBuildingGauges` are spelled exactly as the sibling actions spell them
   (`levelGauge (u m).val.1 d′ (c m)` at the root, `boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ)
   (ε m)` at the disc vertex).
3. The building is every building of the recorded shape: any `⟨1, comp, parent, link⟩` with the root
   `.main 1 X x z d′ w`, the child `.disc l δ`, the link `.node q 1` and validity. The parent map is arbitrary
   (validity forces `parent 0 = 0`). Nothing about the maps of the building is assumed.
4. The window centre, recomputed by hand and compiled: the image of the disc point −1 is
   `unaryFullStripChart d (σ, t₀)`, so the record's centre hypothesis is equivalent to σ_m − c_m → s
   (`tendsto_windowCentre_sub_iff`).
5. The relative gauge, recomputed: `upperGL d′ · shiftGL (σ − c) · rescaleGL κ ε · cayleyGL⁻¹`. Both halves of the
   node-collapse clause are proved for all compact subsets of the sphere, the point at infinity included.
6. Conventions, in the sources and compiled: `sideLabels X 0 = X 1`, `sideLabels X 1 = X 0`; side 1 has strip time 0
   and side 0 has strip time 1; hence t₀ = 0 ↔ centre −1 ↔ label l₀ and t₀ = 1 ↔ centre +1 ↔ label l₁.
7. Generality: every native geometry, general labels and ends, both sides; the recorded case is
   `gaugeClauses_unaryDiscBuilding`.

### Hypotheses

No hypothesis is an extra mathematical assumption. In `gaugeClauses_discBuilding`: the sequence, the shape of the
building (`hcomp0`, `hcomp1`, `hlink`), `t₀ ∈ {0, 1}`, positive scales tending to 0 and σ − c → s are in the
record; validity is the membership of the building in `ParametrizedBuilding`. Nothing assumes a collapse, a landing
or a side property, and there is no hypothesis on the maps of the sequence. In `parametrizedConverges_discBuilding`
the five extra hypotheses are exactly the clauses the record excludes; they belong to other actions and are not used
to prove the gauge clauses.

### Fit with the consumers and siblings

Compiled by the referee: one `ParametrizedConverges` assembled from the lane's clauses and the map, smooth and
equation clauses spelled as `PuncturedLevels` (root) and `DiscWindowData` (disc) output them, at the same gauges;
`DiscWindowData.discVertex_equationConverges_boundaryWindow` applied directly at vertex 1 with the lane's gauge
(supplied: the member and stage, `UnaryStripData`, the pair datum, the round structure on the disc label, the disc
component, `1 ∈ nodeFlags`, the scales). The minimal-disc consumer's normalization (σ_n = c_{k_n} + Re center_n,
ε_n = π · scale_n) turns the lane's centre hypothesis into Re center_n → s, which the witness supplies with
s = Re z₀; the node flag of the root is then the boundary point of strip coordinates (Re z₀, t₀).

### Notes (none requires a change)

1. `gaugeClauses_discBuilding_of_centres` takes the strip time of q as a hypothesis where the record has
   t₀ ∈ {0, 1}. No loss: under the record's hypotheses the time component of the centre sequence is constantly t₀,
   so the time of q is t₀. The referee's compiled `record_literal` assumes only the record's hypotheses, derives the
   time of q and concludes the gauge clauses.
2. The label of the disc is derived from validity, not assumed. This is stronger than the record.
3. The theorem covers the disc node flag 1, as recorded. A representative attached at another mark must first be
   normalized to 1.
4. The minimal-disc consumer must use the same root level centres c_{k_n} and place q at strip coordinates
   (Re z₀, t₀).
5. `parametrizedConverges_discBuilding` is an assembly lemma; it must not be cited as proving the map, smooth,
   equation, energy or class clauses.
6. The record's evidence text and file list were those of an Open action and are replaced with this change.

### Soundness

No sorry, admit, axiom, native_decide, unsafe, implemented_by, extern or opaque in the lane. `Audit.lean`: 54
enforced guards, one per public declaration of the four modules (name comparison: none missing). `AuditScan.lean`:
every constant of the four modules, private and generated included, 91 constants, only propext, Classical.choice and
Quot.sound; the author's negative test fails on a wrong count and on a wrong guard. Receipts: six modules, all
match. No tracked file was modified.
