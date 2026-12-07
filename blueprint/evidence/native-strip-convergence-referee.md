# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: collar-coverage--native-strip-convergence

Source: `research/agents/weight_actions/nativestrip/REFEREE-RECORD.md`

## Coordinator's record of the independent statement review (referee nscref, two passes, 7 Dec 2026)

Action `collar-coverage--native-strip-convergence`. The referee is an independent agent that did not write the
sources. It delivered both reports to the coordinator as messages (subagents cannot write report files in this
setup); this record is written by the coordinator from those two reports. The referee's own compiled checks are
`research/agents/native_strip_convergence/referee/nscref_Check.lean` (first pass, leanq check 2026-12-07 20:27:57,
exit 0) and `nscref_Check2.lean` (second pass, 21:03:34, exit 0), warnings as errors.

### First pass (chain-building modules only) — verdict: NO

Reviewed: GaugeData, Mobius, Transfer, HalfPlane, Centres, Main, SphereCharts, Applications, Audit,
ReparamRelation, ReparamConvergence, Reparametrization.

1. BLOCKING. The theorems read FullConverges to the class of a two-level `stripChainBuilding` of given levels; the
   record speaks of the building of a contributing broken face (`positiveFaceBuilding`, assembled by
   `assembledFaceBuildings`) and of its designated pair, and the consumer hypothesis is `hdictRead` of
   `Gluing.gluingAtFace_of_stripGluing`. Missing: the identification of the face building with the chain building
   (and that every unary positive face has that shape); independence of the chosen representatives; the designated
   pairs of the broken-collar carriers with the original datum; the consumer hypothesis verbatim.
2. MUST-FIX wording. The lane called the chain-building reading "the action".
3. NOTE. `UnaryComponentStable D J` is a structural attachment needed to form the building (the published face
   building requires it too); it must be in the record's assumptions.
4. NOTE. The authors' finding that native convergence is chartwise only (charts take arbitrary values off their
   sources, so chartwise convergence alone does not give convergence in M) is real. The repair — compactness and
   two-point charts, proved for `TrineProduct` and for `Dart E → UnitSphere` — is sound and costs nothing for the
   required pairs.
5. NOTE. The authors' finding that with equal labels and equal end chords the two ends may be matched in swapped
   order is real. The repair `a ≠ b ∨ end chords differ` is sound; for the required pairs `L a ≠ L b` is proved
   (`globalTrine_ne_globalEquators`; `vertexConstraint_ne_edgeStage` for every stage including ∅, on a cubic graph
   with a vertex).
6. NOTE. No hypothesis amounts to the conclusion: no centres, strip-level convergence, reparametrization
   invariance or face identity is supplied.
7. NOTE. The labels are closed sets (checked for the stage branes and the trine branes).
8. NOTE. Convergence is C⁰ on compact subsets; the equation clause of FullConverges is never used. Both are within
   the record.
9. NOTE. The audit header said "every declaration" while it guards the public ones.
10. NOTE. Hygiene and receipts clean; an exhaustive scan of all constants of the eleven modules finds only
    propext, Classical.choice and Quot.sound.

Clause check of the chain reading: witnesses with the right strip points, centres and shifts tending to infinity,
uniform convergence on compact subsets of the closed strip, orientation (output-side level at c − σ, input-side
level at c + σ, as `StripBrokenConverges` and the consumer order them), energies converging to the sum (proved from
the energy clause of FullConverges) — all correct.

### Between the passes

Agent F added FaceBuilding, FaceReading, Dictionary, Carriers and AuditFace. The coordinator reworded the doc
comments of Main and Applications ("chain-building reading (input of the action)"), corrected the Audit header and
added AuditScan (every constant of the eleven modules, private and generated included).

### Second pass (face-building part) — verdict: YES, after one wording fix

1(a) Face identification exists with honest hypotheses: `exists_unaryFace` (a real case analysis: every unary
positive face is a two-level chain), `positiveFaceData_unaryFace`, `positiveFaceBuilding_unaryFace`,
`exists_positiveFaceBuilding_eq_stripChain`. Only hypothesis: `hU`.
1(b) Representative independence exists: `stripBrokenConverges_of_translate`,
`stripBrokenConverges_of_stripPoint_eq`, `moduliBrokenConverges_of_stripPoint_eq`.
1(c) Designated pair and original datum: `hdictRead_stageCarrier` is stated on `AllStageBrokenConfigurations`
(every member, base members included) with the pair `(b.left, b.right)` the ordinary collars use;
`hdictRead_trineCarrier` on `TrineHeightBrokenConfigurations` for every pair in the member's classes, which covers
the collar's own designated representatives (checked in Lean). The attachment hypotheses (`hA`, `h₀`, `h₁`, `hData`,
`hU`, `stat`, `[Nonempty (FullBuilding D J)]`) are structural, and `hf` only names the face: for every carrier
member the face exists by construction (`isolatedFace`, `exists_isolatedFace`; checked in Lean).
1(d) `hdictRead_assembled` is word for word the `hdictRead` of `gluingAtFace_of_stripGluing` for
`assembledFaceBuildings`, with π = `unaryPolygonStripPoint` (injective).
2. No final theorem assumes the reading or an equality of buildings for the published face buildings (the only
building equality is the explicit hypothesis of `hdictRead_of_face_eq` for a general F). Orientation is consistent.
3. The universal quantification over native geometries D attached to Q is honest: the record presupposes "native
configurations of Q" and does not ask this action to construct the geometry; that construction is
`ordinary-low-dimensional-compactification--native-geometry`. Whichever consumer instantiates D for the actual Q
must depend on that action.
4. Hygiene, audit coverage and receipts clean (all modules match). The count 283 of AuditScan against the
referee's 277 is a difference of attribution of six generated equation lemmas and does not matter.

Wording fix required: the header of AuditFace claimed a consumer-fit example for the stage carrier that it did not
contain. Done by the coordinator: the referee's own theorems `trine_designated_hdictRead`, `trine_face_exists`,
`stage_gluingAtFace` and `stage_general_reading` were ported verbatim into the tracked module `Consumer` (audited
in `ConsumerAudit`), and the AuditFace header now points there. All 20 modules rebuilt; receipts match.
