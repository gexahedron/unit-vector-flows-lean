# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: face-list--face-building-injectivity

Source: `research/agents/weight_actions/facebuildinginjectivity/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee fbiref, 8 Dec 2026)

Action `face-list--face-building-injectivity`. The referee is an independent agent that did not write the sources.
It delivered its report to the coordinator as a message; this record is written by the coordinator from that
report. The referee's compiled check is `research/agents/face_building_injectivity/referee/fbiref_Check.lean`
(leanq check, agent fbiref, exit 0, no warnings).

### Verdict: YES, with changes to the record only

No Lean change is required. The compiled theorems are the recorded statement under the recorded assumptions, with
no hypothesis beyond the data, and they fit the only consumer (`face-list`). The record changes (findings 6 and 7)
are applied with this status change.

### Findings

1. NOTE. The statement matches the record clause by clause. Every required pair: `stage_faceMap_injective` (every
   stage), `base_faceMap_injective`, `trine_faceMap_injective`; each covers every fibre (n, X, x, z), auxiliary
   labels included. The face map is literally the published `faceMap` with `Stage/Trine.componentStable` and the
   single assignment `stageDiscFaceBuilding` / `trineDiscFaceBuilding`. The reference representative is the
   normalized `Quotient.out`; `faceData_mk_injective` covers any domain, flag and normalized representative.
   `buildingSetoid D J = Relation.EqvGen.setoid (BuildingReparametrizes D J)` holds by `rfl`. The three items
   recorded as missing are proved: distinct middle chords or rigid orbit pairs (`positiveFaceBuilding_injective`),
   a disc face against a broken pair (`positiveFaceBuilding_ne_discFaceBuilding`, by the link kind, which a
   reparametrization preserves), distinct sides or distinct fibre elements (`faceBuildingAt_injective`).
2. NOTE (generated equivalence). Every invariant is read from the published `NativeStripConvergence.ReparamData`,
   which is produced by each generating step and closed under reflexivity, inverse and composition
   (`nonempty_reparamData_of_eqvGen`, `nonempty_reparamData_of_mk_eq`). Nothing is proved for one step only.
3. NOTE (side argument). The level matrix fixes 0 and ∞, hence is w ↦ c·w; the interior point gives Re c ≥ 0;
   side points are real, positive on one side and negative on the other, so the side cannot change. Labels are
   not used: the two arcs are separated even when the two labels are equal (the referee compiled this case).
4. NOTE (`sphereDiscAut`). Correct: finite on the closed disc, interior to interior, boundary to boundary, the
   two readings inverse to each other, holomorphic by the local Möbius form. The disc class comes from
   `disc_relClass_eq_of_eqOn` and `Disc.relClass_reparametrize`.
5. NOTE (rooting). Nothing depends on a rooting convention. Every building in the image of the face map is rooted
   at a main component carrying the output end. If `Valid` is later restricted to such roots, these buildings
   stay valid and the quotient only gets finer, so injectivity persists; only recompilation is needed. The
   re-rooting finding concerns exhaustion and limit identification, not injectivity.
6. MUST-FIX inputs (applied). The proof uses results of `collar-coverage--native-strip-convergence` (the
   reparametrization data, the half-plane reading, the isolated and unary faces) and of
   `equation-convergence--punctured-level-clauses` (the local Möbius form and smoothness of the affine reading),
   which were not inputs. Neither descends from this action. Both recorded inputs are used. Definitions of the
   strip gauge (`affineRead`, `upperGL`) are also used; their action is already an ancestor through
   `ordinary-low-dimensional-compactification--disc-face-buildings`.
7. MUST-FIX files (applied). The seven lane modules are added to the record's files.
8. NOTE (consumer fit). The lane keeps the same face map, the same disc assignments, the same orbit
   representatives and the same component stability. `gate3Accepted_of_assembled` applied to the published
   `stage/trine_discFaceBuilding_hstat` and this lane's `stage/base/trine_toFull_injective` elaborates for the
   stages, the base stage and the local datum; only the exhaustion hypothesis remains. (By the re-rooting finding
   that hypothesis cannot be discharged before the carrier is repaired; that is outside this action.)
9. NOTE (robustness). Some proofs read published bodies through `import all`; upstream body changes would need a
   recompilation. Not a soundness issue.
10. NOTE (soundness). No sorry, axiom, native_decide, unsafe, implemented_by or extern; 49 of 49 public
    declarations guarded; the scan pins 71 constants; receipts for the seven modules match; no existing file
    edited.

### Hypotheses

The final theorems have no hypothesis beyond the data. The consumer adapters carry only the consumer's own
quantifiers (`Nonempty (FullBuilding …)`, `0 < n`, the class). Nothing assumed amounts to a conclusion.

### Coverage and compiled check

Every stage (every fibre, the designated unary fibre, the carrier members, the adapter), the base stage and the
local datum. The referee compiled: a stage with equal labels on both arcs (disc on arc 0 ≠ disc on arc 1); the
same side with distinct fibre elements; a base-stage broken pair against a disc face; trine broken pairs and both
sides; the Gate 3 consumer fit for the stages, the base stage and the local datum. All depend only on propext,
Classical.choice and Quot.sound.
