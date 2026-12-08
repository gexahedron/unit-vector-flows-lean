# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: strip-gluing--broken-end-acceptance

Source: `research/agents/weight_actions/brokenendacceptance/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee bearef, 8 Dec 2026)

Action `strip-gluing--broken-end-acceptance`. The referee is an independent agent that did not write the sources.
It delivered its report to the coordinator as a message; this record is written by the coordinator from that
report. The referee's compiled check is `research/agents/broken_end_acceptance/referee/RefereeBEA.lean` (leanq
check, agent bearef, exit 0, no warnings).

### Verdict: YES, with changes to the record only

Nothing blocking. The record changes (findings 2 and 3) are applied with this status change; the docstring of
finding 2 was corrected and the lane rebuilt before publication.

### Findings

1. NOTE. The statements match the record clause by clause. The same chosen collar: the argument is the collar
   itself and the radius is literally 1 / neck, with no further restriction. Transport through the unary
   configuration homeomorphism: the field `chart_transport`; the retained quotient homeomorphism equals it at
   every mark. Homeomorphism onto an open subset of the one-dimensional polygons: the fields `chart`,
   `isOpen_image`, and `isOpenEmbedding_chart`. The class of the designated face: the type index is the class of
   the published positive face building, with `moduliClass_chart` for every point. Representation by the literal
   coherent recovery: `native_moduliPoint`, the read-back strip, and the collar's strip at parameter t being the
   coherent recovery at neck 1/t. Passage back: the quotient homeomorphism of the chart point is the collar point.
2. MUST-FIX wording (applied). `acceptancePrefix` is a projection of the second conjunct of the published
   end-gluing acceptance, not "its first clauses": the first conjunct and the Sobolev and frame data are not part
   of it. Its witnesses are the retained fields, so nothing a consumer needs is only an existence statement.
3. MUST-FIX inputs (applied). The proof uses results of `collar-coverage--native-strip-convergence` (the
   designated isolated face and its classes, the transports, the strip point of a configuration) and of
   `ordinary-low-dimensional-compactification--chain-native-convergence` (the native configuration of a strip and
   its read-back, and the class into labels), which were not inputs. Neither descends from this action. All four
   recorded inputs are used; the two class-addition inputs enter only through the collar's retained field.
4. NOTE. No hidden re-choice: the class proof combines the collar's class-addition field with the classes of the
   face's rigid points, for the same representatives as the collar; the face is literally the face of the
   published broken-collar full convergence (compiled by the referee).
5. NOTE. The topology is the native subspace topology of the class fibre, not a transported one.
6. NOTE. `Consumer.lean` is a fit check only: it keeps the convergence and coverage conclusions of other actions
   as hypotheses and must not be cited as evidence for strip-gluing.
7. NOTE (cosmetic). The selected-collar theorem states the radius with the common neck; it omits the
   open-embedding clause, which holds through the stage and trine theorems applied to its two fields. The
   base-stage theorem lists three clauses; the full list for the base stage is the stage theorem at that member.
8. NOTE (re-rooting). No final theorem mentions full convergence or validity of buildings; the class of the
   positive face is unaffected by the planned added clause in the convergence definition.
9. NOTE. The face and the fill use the same mark; the forward map and the class do not depend on it.

### Hypotheses

Only data: the collar family, the carrier member, a mark and the structures. For the local datum the two weight
inequalities are type indices of the collar. The generic constructions take attachments that are `rfl` or
published on the retained geometry, and a name for the class discharged by the published class theorem. No extra
mathematical assumption; nothing assumed amounts to a conclusion.

### Coverage and compiled check

Every proper stage, the base stage and the local datum; both coherent collar types and the selected common collar
family. Not covered and not required: disc ends, and the convergence, coverage, Sobolev and frame clauses. The
referee compiled applications to a proper-stage member on the selected collar, to a base-stage member, and to the
local datum; that the native configuration is by `rfl` the configuration of the published broken-collar full
convergence; the composite with that convergence theorem; and the embedding into the native moduli space. All
depend only on propext, Classical.choice and Quot.sound.

What strip-gluing still owes: the first conjunct of the end-gluing acceptance, the converse direction of the
parameter criterion, the coverage clause, the Sobolev realizations of the same fills, the frame comparison, the
disc ends, and the matching of each positive face of a fibre to a carrier member.
