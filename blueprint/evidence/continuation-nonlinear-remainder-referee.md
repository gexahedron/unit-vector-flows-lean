# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--breaking-nonlinear-remainder

Source: `research/agents/weight_actions/nonlinearremainder/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee cbnref, 8 Dec 2026)

Action `continuation-maps--breaking-nonlinear-remainder`. The referee is an independent agent that did not write
the sources. It delivered its report to the coordinator as a message; this record is written by the coordinator
from that report. The referee's compiled check is
`research/agents/continuation_breaking_nonlinear/referee/RefereeCheck.lean` (leanq check, agent cbnref, exit 0).

### Verdict: YES, after two changes to the record

No Lean change is required. The mathematics is correct and the statement is the recorded one for the retained
family. The two record changes (findings 1 and 2) are applied with this status change.

### Findings

1. MUST-FIX wording (applied): the carrier clause. The finiteness of the retained breaking carrier is the separate
   action `continuation-maps--breaking-carrier-finite`, which is not an input of this action (it is an input of
   the consumers that instantiate the uniformity). The index type of this lane is, for one member of one problem,
   every matched pair on both sides — a superset of the allowed breakings. The lane proves: for every finite set of
   such pairs there are one ρ > 0, one C ≥ 0 and one neck threshold. Instantiated at the carrier this is exactly
   the record's "uniform over the finite retained breaking carrier and neck lengths". Uniformity across members or
   across several problems is not required by the record. The record states the form proved in its assumptions.
2. MUST-FIX inputs (applied). The proof applies a result of `nonlinear-estimates--proper-stage` (the quadratic
   estimate of an offset section on a sub-ball, and its remainder predicate), which the record named only as a
   template. That action is proved and does not descend from this action; the arrow is added.
3. NOTE. The preglue and the continuation sections enter only as the retained objects (the centre of the tubes and
   the section); no theorem of theirs is applied. They stay as inputs because the statement is about those objects.
4. NOTE ("actual tubes, physical coefficients"). The generic core holds for every framed section over fixed
   coefficient data; its hypotheses are discharged from the fields of the frames (compact background set inside the
   open coefficient domain, smooth coefficient maps, the section identity, the background membership, the radius).
   The dependence on the strip position and the moving tracks enter through the fixed maps on the fixed compact
   background set and through the trace planes. The final theorem is on the retained frames, whose sections are
   the physical ones. The constants depend on the fixed coefficient data and δ only, never on the neck length.
5. NOTE (consumer fit, value uniqueness). The stage template uses the fibre-Lipschitz package rather than the
   quadratic estimate; the consumer obtains it in one line from the frames' coefficient data.
6. NOTE (consumer fit, coherent corrections and sliced inverse). They want constants common to the finite carriers
   of all required problems; this lane is per problem and member, and its abstract finite-maximum lemma combines
   finitely many of them. The Newton shape fits the published zero-finding step (ball inside the region, the
   quadratic remainder with the same derivative that the sliced inverse inverts). The class-level theorems cover
   every member of the admissible types, so also a neck-continuous re-selected member, with that member's
   constants.
7. NOTE (granularity). The carrier-finite record gives finiteness per pair of full chords; a consumer that reads
   the carrier across all chord pairs also needs finiteness of the chord pairs.
8. NOTE. A docstring calls the index type "allowed breakings" although it is all matched pairs; harmless, since
   the set is any finite set.
9. NOTE (soundness). No sorry, axiom, native_decide, unsafe; 97 guards covering every declaration of the three
   content modules; the scan pins 208 constants; receipts for the five modules match; no existing file edited.

### Hypotheses

Only the parameters of the continuation problem, the problem itself, and the weight δ ≥ 0 (the index of the
retained family). The finite-uniformity theorems take the finite set, which consumers discharge from the carrier's
finiteness. No extra mathematical assumption; nothing assumed amounts to a conclusion.

### Coverage and compiled check

All nine constructors, every member, both sides. The referee applied the final theorem to all nine branches and
derived, on a compact branch and on the moving branch, common ρ, C and threshold for one negative and one positive
pair; it checked that the per-pair radius and constant are by `rfl` the named functions of the pair's fixed
coefficient data. Only propext, Classical.choice and Quot.sound occur.
