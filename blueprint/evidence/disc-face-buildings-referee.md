# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: ordinary-low-dimensional-compactification--disc-face-buildings

Source: `research/agents/weight_actions/discfacebuildings/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee dfbref, 8 Dec 2026)

Action `ordinary-low-dimensional-compactification--disc-face-buildings`. The referee is an independent agent that
did not write the sources. It delivered its report to the coordinator as a message (subagents cannot write report
files in this setup); this record is written by the coordinator from that report. The referee's own compiled check
is `research/agents/disc_face_buildings/referee/RefCheck.lean` (leanq check, agent dfbref, exit 0, warnings as
errors).

### Verdict: YES, with changes to the record only

No code change is needed and nothing is blocking. The proved theorems are the recorded statement with no hypothesis
beyond the data, for every stage (the base stage included) and for the local trine datum, on both sides. The record
changes are applied with this status change: the meaning of "on the side of f" is stated (finding 2) and the inputs
and evidence are corrected (finding 3).

### Findings

1. NOTE (checked, correct) — the new stabilizer theorem `eq_refl_of_disc_stabilizer`. The published automorphism
   group ranges over biholomorphisms of the sphere, hence Möbius maps (the reflection is not in it); it requires
   the source to be preserved and every mark to be fixed. After the Cayley conjugation such a map is w ↦ λw + β
   with λ > 0 and β real; a disc automorphism fixing a boundary point is parabolic or hyperbolic, never elliptic,
   so there is no nontrivial finite-order symmetry fixing 1 (a multiply covered disc has only rotation symmetries,
   which move 1). If (λ, β) ≠ (1, 0), iterates carry every point to a fixed point, so invariance of a map
   continuous on the closed disc forces it to be constant; holomorphy is not needed. The Lean proof handles both
   dynamical cases. The disc is nonconstant, so the stability inequality is vacuous for the disc vertex.
2. MUST-FIX wording (applied) — "every nonpuncture boundary point q on the side of f" is the open boundary arc of
   the root domain at the strip time of the face: the arc of time 0 for a disc on the first label at z(0), the arc
   of time 1 for a disc on the second label at z(1). The two arcs together are all nonpuncture boundary points. On
   the required pairs the two labels differ, so the arc is the labelled side. When the two labels coincide
   (auxiliary pairs only) excluding the other arc is correct and necessary: the node map clause would require
   z(0) = z(1), and even then the building would not be the face's.
3. MUST-FIX inputs and evidence (applied) — nonconstancy does not use `round-minimal-disc-charts`: it follows from
   additivity of the actual native Maslov functions (a constant disc has class 0 and Maslov 0 ≠ 2). This covers
   every element of every Maslov-two fibre, so the statement is not narrower; the record over-listed that input.
   Used but not recorded: `equation-convergence--physical-data` (invariance of the native data under the level
   gauge, for the one-form and structure clause on the root). The gauge-clause action is used only in the consumer
   fit, not in the final theorems.
4. NOTE (consumer fit) — no building with an unnormalized representative attached at its actual mark is given;
   the record allows the normalized form, and the reference representative is tied to the same chosen
   representative as the published disc-face preglue. A consumer that keeps the actual mark needs one rotation
   step.
5. NOTE (consumer fit) — the gauge-clause fit is stated for a face presented with canonical labels and inputs;
   consumers need a cheap repack, and the limit identification of `face-list--disc-limits` is consumer work.
6. NOTE — two fields of the input bundle quantify over all label pairs; harmless, discharged.
7. NOTE (soundness) — no sorry, axiom, native_decide, unsafe, implemented_by or opaque; 127 enforced guards (all
   121 declarations and the 6 constants of the input structure); exhaustive scan of 197 constants; receipts all
   match; no tracked file changed.

### Clause map

One building per face (a single assignment for all arities); the stationary strip at the chord filled on the
domain (energy 0, class 0); a representative normalized to 1 with node flags (q, 1); validity (parent order, node
clauses, distinct flags, finite stabilizers of root and disc, stability); independence of the domain, the point
and the representative by ONE reparametrization step (strip translation on the root, the Möbius extension of the
disc reparametrization on the disc), every clause checked including energy and class; realization of the face by
the published predicate; class equal to the published stationary-bubble class.

### Coverage and compiled check

Every stage of every member, the base stage and the local trine datum, both sides, every label pair; every
positive arity in the shape of the published acceptance hypothesis. The referee applied the three final theorems
on both sides, checked the side and time conventions, and probed the stabilizer theorem with a triple cover. All
depend only on propext, Classical.choice and Quot.sound.
