# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: collar-coverage--broken-collar-full-convergence

Source: `research/agents/weight_actions/brokencollarfull/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee bcfref, 8 Dec 2026)

Action `collar-coverage--broken-collar-full-convergence`. The referee is an independent agent that did not write
the sources. It delivered its report to the coordinator as a message; this record is written by the coordinator
from that report. The referee's compiled check is
`research/agents/broken_collar_full_convergence/referee/bcfref_Check.lean` (leanq check, agent bcfref, exit 0).

### Verdict: YES, with changes to the record only

No Lean change is required. The three retained theorems state the recorded statement on the retained geometry: the
same collar, the same coherent recoveries, the same full chords and component representatives, the published
positive face building, every stage (proper and base) and the local datum. No hypothesis amounts to a conclusion.
The record changes (findings 1–4) are applied with this status change.

### Findings

1. MUST-FIX inputs (applied). The proof uses results of `collar-coverage--native-strip-convergence` (the
   identification of the published face building with the chain of the orbit representatives, the isolated faces
   and their classes, the transfer from chartwise to uniform convergence with two-point charts, the strip point of
   a configuration), which was not an input. It does not descend from this action.
2. MUST-FIX wording (applied). The levels of the face building are the ORBIT representatives of the two classes,
   fixed translates of the designated representatives. The translation transfer is sound (jets, energy and class
   move through fixed translations; the chain centres are −R_m + α and R_m + β). The record must not say "chain of
   its two designated representatives".
3. MUST-FIX wording (applied). The local-S theorems carry the hypothesis that the original rate is positive. It
   is a datum of the original selection, required also by the collar constructor and by the coherent physical-jet
   theorem, and it is contained in neither the packet nor the collar family, so it stays a hypothesis.
4. MUST-FIX wording (applied). "The configurations representing the collar points" is proved in two forms: for
   every configuration sequence whose native strip is the recovery (this includes the fills at any mark), and as
   native convergence of every represented sequence, with exactly the representation hypothesis of the published
   converse. Arbitrary per-m reparametrized representatives are not covered and the record does not require them.
   The quotient form is what the consumer needs; the referee compiled the forward clause of the end-gluing
   acceptance with the fills, and the equivalence with the published converse is compiled in the lane.
5. NOTE. Inputs applied directly: the collar (its recoveries, nonstationarity, exact energy and class addition),
   the retained native geometry, the coherent physical jets of both families, and the components of the shared
   chain-convergence bridge. The four energy and class-addition inputs are not applied directly: they enter only
   through the collar's addition fields. The record over-listed them.
6. NOTE. The core theorem hides no conclusion: its jets, energy and class hypotheses are discharged from
   published theorems about the same family, collar and pair.
7. NOTE. The theorems are universal in the coherent family and its collar; the selected common collar family has
   fields of exactly those types. The end-to-end instantiation with the selection theorem was checked by type,
   not compiled (its build outputs were not available locally).
8. NOTE. One public copy of a private published lemma; no second extraction bridge.
9. NOTE. The equivalence with the published converse in the lane is a fit check, not the consumer action.
10. NOTE (soundness). No sorry, axiom, native_decide, unsafe or admit; 32 of 32 public declarations guarded; the
    scan pins 54 constants; receipts for the seven modules match; no existing file edited.

### Coverage and compiled check

Proper stages, the base stage and the local datum; the consumer form on the retained geometry with rfl
attachments. The referee applied the three retained theorems and the consumer form; all depend only on propext,
Classical.choice and Quot.sound.
