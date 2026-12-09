# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--breaking-boundary-traces

Source: `research/agents/weight_actions/boundarytraces/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee cbtref, 8 Dec 2026)

Action `continuation-maps--breaking-boundary-traces`. The referee is an independent agent that did not write the
sources. It delivered its report to the coordinator as a message; this record is written by the coordinator from
that report. The referee's compiled check is `research/agents/continuation_breaking_traces/referee/RefCheck.lean`
(leanq check, agent cbtref, exit 0, no errors or warnings).

### Verdict: YES, with changes to the record only

No Lean change is required and there is no blocking finding. The theorems state the recorded claim with honest
hypotheses for all nine `PaperContinuation` constructors. The record's inputs, files, assumptions and evidence are
updated in this publication (findings 1 and 2).

### Findings

1. MUST-FIX record, inputs (applied). The record listed only `continuation-maps--breaking-uniform-frames`. The
   proof also applies results of six Formalized actions, none of which descends from this action:
   `continuation-maps--breaking-preglue` (the preglue clauses, chord-flow coordinate lemmas, the splice windows and
   the boundary values of the strip map), `continuation-maps--central-level-chord-ends` (closedness of the
   supports of the cylindrical lower and upper branes), `mixed-regularity--base-completed-sections` (one generic
   norm-bound lemma for a compact family of injective maps), `continuation-analysis--sections` (the planar gauge
   motion identities), `cylindrical-test-curves--actual-brane-attachment` (the support and range of the lower
   brane) and `cylindrical-test-curves` (the complex shear identity and smoothness of the test profile).
   Everything else is vocabulary or unowned shared infrastructure. The missing inputs mean that the record
   under-listed them, not that the proved statement is narrower.
2. MUST-FIX record, files and evidence (applied). The record's file is replaced by the eight lane modules and its
   evidence by the text of this publication.
3. NOTE (usability, passed). Through the retained object the referee derived the plain statement for an ordinary
   problem (lower track, upper track and brane form; also the form with some radius at most the tube radius, for
   every neck length, on the positive side) and for the selected moving problem (moving lower track, moving lower
   brane, moving upper brane), and the consumer form for a second K-strip. All are one-line term proofs. Consumers
   must activate the local instances inherited from the frames lane (`compactFramesJetProper` …
   `movingFramesTraceManifold`).
4. NOTE (statement against the record, clause by clause). "Each retained breaking tube": the retained frames of
   every problem, member, side and pair. "Uniform radius, independent of the neck": a field with positivity and a
   bound by the fixed tube radius, chosen before the neck length is quantified. "Eventual neck threshold": a field
   bounded below by the family's start; only thresholds are raised. "A point in either slice lies on the actual K
   brane at that source position iff its inverse tube coordinate belongs to the retained trace plane": the two
   equivalences at the lower and upper slice, for every source position and every vector of the radius ball,
   against the family's tracks, with brane forms for the actual brane supports. Quantifying over the vector is
   correct because the tube is injective on the tube ball; the referee compiled uniqueness of the inverse
   coordinate. The reverse implication is proved; the forward implication is the fibre clause of the frames.
5. NOTE (soundness of the converse). Read in full and sound: mean-value bounds of the fixed readout, uniform over
   the compact feature set; a Lebesgue-number argument for uniform local connectedness of the embedded brane near
   a compact set of boundary positions, where embeddedness is used exactly once; a closed and relatively open
   subset of a preconnected plane neighbourhood; the dimension count from the tangent clause at the centre. The
   radius depends only on the embedding, the brane, the readout, the feature set, the compact set of boundary
   positions and the tube radius.
6. NOTE (threshold and compact positions). For the compact classes the compact sets of boundary positions are
   built from the preglue clause and do not depend on the neck length. For the moving class the compact set is the
   pull-back of the compact image of all long preglues intersected with a closed range; no compactness of the
   moving brane is assumed. The gauge reduction to the fixed branes is sound, and the branes are the actual ones.
7. NOTE (coverage). Exactly the classes of `PaperContinuation`, as in the frames and preglue actions. Class-level
   theorems also cover any retained datum with fixed boundaryless embedded branes, or with moving gauge images of
   closed-range embeddings.
8. NOTE (retained object). One witness per member, side and pair, selected by cases on the problem; proof
   irrelevance holds by reflexivity. A consumer with a general problem must case on it, as with the frames.
9. NOTE (soundness). No sorry, admit, axiom, native_decide, unsafe or implemented_by; 106 guards covering every
   public declaration of the six content modules; the pinned scan count 227 agrees with the referee's own scan;
   receipts for the eight modules match; all lane files are new and no existing file was edited.

### Hypotheses

Only the parameters of the continuation problem, the problem itself, and the weight δ ≥ 0, which is the index of
the retained frames (consumers use the original weight). The class-level hypotheses (boundaryless embedded branes,
supports, compact boundary positions, closed ranges, the base readout clauses) are all discharged in the final
theorem from published facts. No extra mathematical assumption; nothing assumed amounts to the conclusion.

### Coverage and compiled check

All nine constructors, with no remaining hypothesis. The referee applied the final theorem to ordinary,
compactFinal, selectedCompact, ordinaryToSelectedIncoming and selectedMoving, and derived the plain statements of
finding 3 through the retained object. Only propext, Classical.choice and Quot.sound occur.

### Consumer fit

The only direct consumer is `continuation-maps--breaking-nearby-coordinates`. It receives one retained radius and
threshold per retained family, about the same tube and planes, with both trace conditions in literal-coordinate
form; nothing has to be re-chosen. Keeping its inverse coordinates inside the radius and above the threshold is
its own job.
