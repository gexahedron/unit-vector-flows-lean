# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: ordinary-low-dimensional-compactification--disc-vertex-map-clauses

Source: `research/agents/weight_actions/discvertex/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee dvmref, 8 Dec 2026)

Action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`. The referee is an independent agent that
did not write the sources. It delivered its report to the coordinator as a message (subagents cannot write report
files in this setup); this record is written by the coordinator from that report. The referee's own compiled check
is `research/agents/disc_vertex_map_clauses/referee/RefereeCheck.lean` (leanq check, agent dvmref, exit 0, warnings
as errors), with its output in `research/agents/disc_vertex_map_clauses/referee/check-RefereeCheck.txt`.

### Verdict: YES, with a wording change to the record only

The action may be marked Formalized as recorded once the record's assumptions name the one extra hypothesis (the
embedding parameter of the witness is inducing). No Lean file needs to change. Nothing is blocking. The wording
change is applied with this status change.

### Findings

1. NOTE — the statement matches the record. The witness is literally a `PhysicalFirstBubbleWitness` of
   `m ↦ (unaryConfigurationStrip … (u m)).val.longitudinalShift (c m)` with disc component d; `w.sub`, `w.center`,
   `w.scale` and d are used unchanged; the gauges are `boundaryWindowGauge (u (w.sub n)).val.1
   (c (w.sub n) + Re (w.center n)) (2t₀ − 1) (π · w.scale n)`, t₀ = 1 on the upper side and 0 on the lower. The map
   clause equals the referee's verbatim copy of Boundary.lean:338–340; `SmoothClauseAt` is definitionally the
   verbatim copy of Boundary.lean:344–359. Both sides compile (window centre −1 with the disc on the first label,
   +1 with the disc on the second). The corollary `discBuilding_discVertexClauses` is literally in the spelling
   `discBuildingGauges … 1` of the gauge-clause action.
2. NOTE — the normalization, recomputed by the referee, is correct and the limiting coordinate change is the
   identity: the window gives the strip coordinate σ + stripLog(κ + εζ) with ζ = i(1 + z)/(1 − z) and ε = π·s; on
   the lower side this is c + center + sΘ, on the upper side c + center − sΘ (using Im center = t₀), with
   Θ(s, ζ) = ζ · log(1 + κπsζ)/(κπsζ) → ζ, jointly smooth near s = 0 and preserving the closed upper half-plane.
   The plus sign below and the minus sign above are those of the published affine chart of the witness; the Cayley
   readout (ζ − i)/(ζ + i) = z gives the vertex map d itself. With ε = scale in place of π · scale the change would
   tend to ζ/π, so the factor π is needed.
3. MUST-FIX wording (applied) — the hypothesis `Topology.IsInducing e` on the witness's embedding parameter was not
   in the record's text. The referee classes it as a property of the witness's own parameter, not an extra
   mathematical assumption, and verified in the sources that every retained witness named by the record has one of
   the two embeddings discharged in `Concrete.lean`, with the same side convention: the proper-stage and base-stage
   witnesses (`SelectedDiscAlternative`) use the sphere-product inclusion, an isometry; the local-S witness uses
   the trine spatial inclusion. The published general constructor of witnesses assumes an embedding.
4. NOTE — the gap that the hypothesis repairs is real for the recorded data and for any proof through the
   coordinate change: the witness fixes chart jets and jets of e composed with the rescaled maps, and nothing
   places the rescaled maps in M or makes their chart readings smooth near the moved points; the hypothesis
   supplies this through the order-0 embedded jets. The author's two-copies example is sound for what it shows
   (the witness fields can hold with the rescaled maps in the wrong component when e is not inducing). It does not
   refute the clauses themselves; the referee found neither a proof without the hypothesis nor a counterexample.
   The hypothesis is honest and costs nothing for every retained witness; it has not been shown to be necessary.
5. NOTE — an adapter that the consumer owes. The retained witnesses are over the original Floer strips,
   `n ↦ (u (σ n)).longitudinalShift (shift n)`; the theorem takes the converted native strips of configurations.
   The consumer needs a native geometry whose pair datum and labels are the retained ones, configurations whose
   converted strips are the retained strips (the conversion is a choice; if only available up to translation, the
   translation must be absorbed into the shifts, which needs additivity of `longitudinalShift`, not found
   published), and the transport of the witness along the equality of source sequences, which keeps `sub`,
   `center`, `scale` and the component (compiled by the referee). The record's assumption ("the witness source is
   exactly m ↦ strip(u_m).longitudinalShift(c_m)") already puts this on the consumer.
6. NOTE — the disc collars have no first-bubble witness. The witness-free published entry points are
   `solution_boundaryWindow_eq`, `tendstoUniformlyOn_discRead_core` and `smoothClauseAt_of_allChartMapConverges`;
   the evidence names them.
7. NOTE — "this same d" is `δ.val.toFun = d.val.toFun`, an equality of maps with no type transport. It is enough:
   both clauses see the vertex only through that map. The consumer must put at the vertex a disc with literally
   the map of d; a differently normalized representative would need the disc automorphism the record forbids.
8. NOTE — fit. The referee's compiled example assembles one `ParametrizedConverges` with
   `parametrizedConverges_discBuilding`: from this lane the vertex-1 halves of the map and smooth hypotheses; from
   the witness the positivity and limit of the scales and the limit of the centres (s = Re z₀); still needed from
   other actions: the node link at the boundary point of strip coordinates (Re z₀, t₀), the root component, the
   root clauses, the equation clause at both vertices, energy, class and validity. The main theorem does not use
   the gauge-clause action; only the corollary does. No new arrow is needed and there is no cycle.
9. NOTE — soundness. No sorry, axiom, native_decide or unsafe. `Audit.lean`: 43 enforced guards, one per public
   declaration. `AuditScan.lean`: every constant of the five modules, 66, only propext, Classical.choice and
   Quot.sound. Receipts: seven modules, all match. No tracked file was edited.

### Hypotheses

In the record: the sequence, the shifts, the witness, its disc component, the disc vertex, "this same d", the node
flag 1. Structural: the geometry, the labels and chords; `hData`, exactly the hypothesis of the published native
strip of a configuration (needed even to state the witness type); the witness parameters. The inducing embedding:
a property of the witness's own parameter, discharged for every retained witness. Nothing assumes a conclusion: no
convergence of the rescaled maps or of the coordinate change is supplied.
