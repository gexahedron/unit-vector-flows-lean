# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--breaking-native-zero-readback

Source: `research/agents/weight_actions/zeroreadback/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee cbzref, 8 Dec 2026)

Action `continuation-maps--breaking-native-zero-readback`. The referee is an independent agent that did not write
the sources. It delivered its report to the coordinator as a message; this record is written by the coordinator
from that report. The referee's compiled check is
`research/agents/continuation_breaking_zero_readback/referee/RefCheck.lean` (leanq check, agent cbzref, exit 0).

### Verdict: YES, with changes to the record only

No Lean change is required. The only condition was that the input `continuation-maps--breaking-uniform-frames` be
Formalized, which it is.

### Findings

1. NOTE. The statement is exact. The final theorem is about THE retained family `retainedPaperFrames`, not a
   re-chosen one; it covers all nine constructors, every member, every negative and positive matched pair and
   every neck length from the start of the family on, with no new threshold. "Coordinate region" is the tube
   region; "its literal tube map is a native solution of K" is equality, as continuous maps of the compactified
   square, with the map of a continuation strip of the family's K, tracks and full ends; "F = 0 in the L⁴ target"
   is equality in `StripLp 4`. The section is the actual restored section: the identity is re-derived through
   `section_eq`, which includes the offset, and `offset_ae`, so the nonzero centre value is not dropped.
2. NOTE. The chain is sound: the core clause of the frames, then the restored physical identity (the weight
   centred at the original s = 0 times the tube's own frame applied to the native K residual of the tube map),
   then the strip's equation, which is literally the vanishing of that residual on the open strip; almost-everywhere
   vanishing gives equality in Lp. The widened clause assumes only smoothness of the literal map on the closed
   strip and almost-everywhere vanishing of the native residual — both weaker than being a K-strip, neither
   presupposing anything about the section.
3. MUST-FIX record (applied). The record's files and evidence are replaced by the lane's files and the evidence
   text of this publication.
4. NOTE (inputs). Used directly: the frames action; `continuation-analysis--native-local-zeros` in the widened
   clause only. `continuation-analysis--sections` is not applied directly — it enters only through the frames,
   which list it. None of the actions used descends from this action.
5. NOTE. One module reads a private published lemma through `import all`; harmless.
6. NOTE (consumer fit, `continuation-maps--breaking-slice-closeness`). The consumer's readback step has exactly the
   hypotheses of the `native` clause, about the same retained objects. The tracks agree with those of the
   index-one strips of the regularity data; the widened clause needs no tracks or ends. A neck-continuous
   re-selection is covered by the form for every retained datum and by the generic theorem for every framed
   section.
7. NOTE (soundness). No sorry, axiom, native_decide, unsafe; 46 guards covering all 46 public non-internal names;
   the referee's own scan found 72 constants, the pinned count; receipts for the five modules match; no existing
   file edited.

### Hypotheses

Only the parameters of the continuation problem, the problem itself, and the weight δ ≥ 0, which is the index of
the retained family. No extra mathematical assumption; nothing assumed amounts to a conclusion.

### Coverage and compiled check

All nine constructors. The referee applied the final theorem to an ordinary problem (negative side), a final
compact problem (positive side), a selected compact problem with a raised threshold, and the selected moving
problem (negative side with a native strip; positive side with the widened clause), and checked that the centre
value is the offset. Only propext, Classical.choice and Quot.sound occur.
