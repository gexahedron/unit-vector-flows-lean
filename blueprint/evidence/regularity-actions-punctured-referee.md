# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: equation-convergence--punctured-level-clauses

Source: `research/agents/weight_actions/punctured/referee/REPORT.md`

## Referee report: new action `equation-convergence--punctured-level-clauses` (agent `plref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `plref_Check.lean`
(sha256 `0aab39b7f4b8536e…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T20:16:57+0100; an earlier receipt
failed only on a missing `open` in the referee's own non-vacuity lemma) with 16 enforced three-axiom guards and the
theorems `smoothClauseAt_literal`, `literal_of_parametrizedConverges`, `feed_vertex`, `feed_member`,
`nonvacuous_general`, `configuration_energy_pos`, `stationary_energy_zero`, `stationary_vertex_not_configuration`.

### Verdict

**Accurate with wording.** No high-severity finding. The Lean proves what is claimed, with no hidden hypothesis;
its map and smooth clauses are token for token the conjuncts of `ParametrizedConverges` (checked with reducible
transparency and by feeding the conclusions back into verbatim copies of the conjuncts). A separate action is
justified, with two limits: it should state only the map and smooth clauses at the vertex, and it should have one
consumer, `ordinary-low-dimensional-compactification`. Three committed texts must be replaced, not appended to.

Integrity: the five source sha256 prefixes (`7eecfbbb` Interfaces, `61460c8e` Jets, `c20a69f9` MapClause, `e676b8de`
Members, `ca506c04` Audit) match the strict build receipts of agent `pl` (19:47–20:00); no `sorry`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`; `Audit.lean` has 29 enforced three-axiom guards,
one for each theorem of Jets, MapClause and Members.

### Findings

- **M1. The arrow into `strip-compactness--index-one-sequential-compactness` is not justified.** That action owns
  concentration exclusion itself (its evidence: "Extraction, concentration exclusion, complete-end control and
  convergence in the original compactified quotient topology"). The manuscript excludes bubbles at index one by
  index restrictions (tex 822–823), using the principal limit, energy and class, not the native map clause at a node
  flag. Once concentration is excluded every level has Z = ∅ and `principalLevel_clauses` (or
  `principalLevel_clauses_of_punctured`, `Members.lean:138`) applies. Do not add the arrow; give that record a
  pointer instead.
- **M2. The proposed statement bundled a duplicate and an intermediate conclusion.** The equation clause at the
  vertex does not depend on Z, the jets, the C⁰ hypothesis or the node-flag hypothesis: `Members.lean:123–124`
  calls `principalVertex_equationConverges` (`EquationData/ConsumerFit.lean:96–118`), the consumer fit of the proved
  action `equation-convergence--physical-data`, valid at every unary main vertex of any building. The strip jets
  (`StripJetConvergesOff`) restate part (a) of `equation-convergence` for the level maps (`levelJetsOff`,
  `Members.lean:83–111`); they are the input of the conversion. State the map clause on the building locus and the
  smooth clause within the smooth building locus (one conversion: the smooth clause is derived from the map clause,
  `smoothClauseAt_of_allChart`, `MapClause.lean:450–469`); move the jets and the equation clause to the evidence and
  drop the need on `equation-convergence--physical-data`.
- **M3. Committed texts become false when the action is added.** `equation-convergence`, assumptions: "the
  compactification actions own … at a level with Z ≠ ∅ the punctured map and smooth clauses of the native
  convergence"; `ordinary-low-dimensional-compactification`, evidence: "these are not formalized and belong to this
  action". Replace these sentences (texts below); appending a correction would leave the record contradicting itself.
- **L1.** The geometry-free form (`PuncturedVertexMapClause` / `PuncturedVertexSmoothClause`,
  `Interfaces.lean:137–178`) belongs in the evidence; it is accurate only together with the node-flag hypothesis.
- **L2. Threshold wording.** Lean quantifies over every δ with `MemberPassage G φ a F aL P δ`
  (`Interfaces.lean:219`), literally the member body of `PrincipalEquationPassage` (`principalEquationPassage_iff`,
  `Iff.rfl`, `Members.lean:49–52`). Write "every threshold δ at which the member statement of equation-convergence
  holds for P (in particular the one it provides)". A consumer obtains δ once (`exists_memberPassage`,
  `Members.lean:55–57`) and uses the same δ in `ordered-levels`.
- **L3.** "Along the level gauges the strip-coordinate derivatives … converge" was wrong: the jets are in translated
  strip coordinates; the gauges enter only the native clauses.
- **L4. The author's observation is correct; one published sentence needs a precision.** The
  `equation-convergence` evidence says `principalLevel_clauses` works "at a principal vertex without node flags"; its
  vertex must also carry a unary configuration (`ConsumerFit.lean:171–172`), so it has positive energy. Not a
  material inaccuracy: in a valid building a stationary unary vertex with translation-invariant data always carries
  a node flag (the translations lie in its stabilizer, the only marks are node flags, and
  `FullBuildingData.Valid` requires a finite stabilizer; referee's reasoning, not compiled). Add the precision
  "carrying a unary configuration".
- **L5 (cosmetic).** `MapClause.lean:33` names `mapClause_of_parametrizedConverges`, which does not exist (the shape
  is returned by `smoothClauseAt_of_parametrizedConverges`, :479–489); `Interfaces.lean:11–12` names the index-one
  action as a consumer.
- **L6. Two equivalent forms of the node-flag hypothesis.** Record: "every point of Z in the closed strip is the
  strip position of a node flag"; Lean: "every point of `buildingLocus` has strip coordinate outside Z"
  (`Interfaces.lean:244–245`); equivalent by `stripCoord_avoid_buildingLocus_iff` (`MapClause.lean:422–438`). Extra
  flags are allowed, and points of Z outside the closed strip impose nothing.

### Answers

1. **What the Lean says; non-vacuous.** `StripJetConvergesOff` (`Interfaces.lean:60–66`): uniform convergence of the
   maps and of all chart derivatives taken within the closed strip on every compact K ⊆ complexStrip \ Z; for Z = ∅
   it is `StripJetConverges` (`Jets.lean:55–57`); it is what the last conjunct of `PrincipalLimit` supplies
   (`principalJetBridge`, `Jets.lean:78–92`). `SmoothClauseAt` (`Interfaces.lean:114–130`) is token for token
   `Boundary.lean:344–359` with the vertex fixed (`smoothClauseAt_literal`; `literal_of_parametrizedConverges`
   shows the referee's verbatim copies of :338–340, :344–359, :396–401 are the 1st, 3rd and 9th conjuncts;
   `feed_member`, `feed_vertex`: for any vertex gauges equal to the level gauges at the vertex, the action's
   conclusions are the verbatim conjuncts there). The map clause matches :338–340 literally (same source maps, same
   target `(component vtx).map D J`, same locus). `ParametrizedConverges` uses one gauge family for all clauses; the
   domain, landing, side and node-collapse clauses at the vertex stay with the consumer. The node-flag hypothesis is
   the weakest honest form and satisfiable (minimal-disc face: Z = {z₀}, the stationary vertex has its node flag at
   the chart point of z₀). `buildingLocus` removes the parent-side and child-side node points; breaking links remove
   nothing (`Boundary.lean:327–331`; `notMem_buildingLocus_iff`, `MapClause.lean:394–416`); the punctures are never
   in the locus. No junk values (`stripCoordC` only on the surface; the ∞ branch of `w.elim` never reached; Z on a
   boundary line handled by closed-strip balls; the stationary polygon enters only through its solution and its
   smoothness). Non-vacuity: Z = ∅ re-proves the published type (`Audit.lean:234–236`, `type_of%`);
   `nonvacuous_general`: for every unary domain, smooth limit map and point p all hypotheses of `puncturedMapClause`
   hold with Z = {p} (constant sequence; relative openness and avoidance proved).
2. **The proof is the original local argument.** A diff of `LevelChartConvergence.lean:259–414` against
   `MapClause.lean:77–234` shows only: the new hypotheses on Z (:113); the ε-ball intersected with Zᶜ (:121–129),
   giving L ⊆ complexStrip \ Z (:134–137); the jet hypotheses applied with that inclusion (:142, :189); an unused
   hypothesis dropped. The relative openness of Λ is needed to change the derivative domain
   (`MapClause.lean:255–266`) and is proved for `buildingLocus` (`buildingLocus_relOpen`, :366–379, from
   `isOpen_nodeFree`, :307–329). The smooth clause is the original `affine_of_allChartMapConverges` applied with
   A = `smoothBuildingLocus` (`MapClause.lean:463–469`).
3. **Base observation: confirmed and compiled.** `Configurations` require positive energy for n = 1
   (`GeometricCounts.lean:62–64`; `configuration_energy_pos`); `RepresentsStationaryBubble` at n = 1 requires main
   energy 0 (`Boundary.lean:474–481`; `stationary_energy_zero`); hence no vertex of the shape used by
   `principalLevel_clauses` realizes the `.inr` face (`stationary_vertex_not_configuration`). No published Lean
   statement is wrong.
4. **Separate action: justified.** The designated minimal-disc limits of
   `ordinary-low-dimensional-compactification` are buildings with a stationary principal vertex carrying a node
   flag; `ParametrizedConverges` needs exactly these two clauses there. Broken-strip limits have no node flags.
   Needs actually used: `equation-convergence` (`MemberPassage`, its threshold, `levelStripMap_eqOn_shift`),
   `ordinary-stage-data` (the class); the generic Extraction lemmas go in the files, no arrow. Consumer: only
   `ordinary-low-dimensional-compactification`. One action: the member fit, stating the map and smooth clauses.
5. **Record text.**
   - id `equation-convergence--punctured-level-clauses`; title "Read punctured principal limits as native vertex
     clauses"; group Stable extraction; status proved.
   - Statement: For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data and every threshold δ at which
     equation-convergence holds for P (in particular the one it provides): let D be a native geometry whose unary
     marked data on a pair of labels (l₀, l₁) are the strip data of its pair datum P(s), with L(l₀) the vertex brane
     and L(l₁) the stage brane of s; let u_m be unary configurations of D on (l₀, l₁) with fixed end chords, c_m
     real centres and Z ⊂ ℂ finite; and let v be a unary main vertex with labels (l₀, l₁) and domain d′ of a
     building of D, carrying any filled unary polygon, stationary strips included. Suppose the translated strips
     have no energy concentration at level δ outside Z, their level maps converge locally uniformly on the closed
     strip minus Z to the level map of the polygon at v, and every point of Z in the closed strip is the strip
     position in d′ of a node flag of v. Then, along the level gauges from d′, the map clause of the native
     convergence holds at v on its building locus, in every sphere chart, and its smooth clause holds within its
     smooth building locus.
   - Assumptions: P is any member, at any stage, the base stage included. δ is any threshold of the member statement
     of equation-convergence; a consumer takes it once and uses the same δ for the absence of concentration
     (ordered-levels). The gauges at v are the level gauges. The consumer supplies: the native geometry with the
     actual unary marked data, pairData = P(s) and the two branes; the building and its vertex; the absence of
     concentration outside Z; C⁰ convergence of the level maps on the closed strip minus Z to the level map of the
     polygon at v; node flags of v at the strip positions of the points of Z in the closed strip (further flags are
     allowed; points of Z outside the closed strip impose nothing). Nothing is claimed at Z, about the bubbles or
     the other vertices, or about the node-collapse, domain, side, end, energy and class clauses. The equation
     clause at v is not part of this action: it is principalVertex_equationConverges
     (equation-convergence--physical-data).
   - Needs: `equation-convergence`, `ordinary-stage-data`. Consumer: `ordinary-low-dimensional-compactification`.
   - Replacement texts. `ordinary-low-dimensional-compactification`, evidence — replace the passage from "At a
     principal vertex without node flags" to "The equation clause there is principalVertex_equationConverges." by:
     "At a principal vertex without node flags carrying a unary configuration, principalLevel_clauses
     (EquationPassage/ConsumerFit.lean) gives the map, smooth and equation clauses for the level gauges. At a
     principal vertex with node flags (Z ≠ ∅; the stationary strip of a minimal-disc limit),
     equation-convergence--punctured-level-clauses gives the map clause on the building locus and the smooth clause
     within the smooth building locus for the level gauges; the equation clause there is
     principalVertex_equationConverges. This action still owns: the centres, the sets Z and the absence of
     concentration at the threshold of equation-convergence, with the same δ (through ordered-levels); identifying
     each principal limit as the level map of the filled polygon at the vertex (removal of singularities at Z; the
     stationary strip in the minimal-disc face) and the C⁰ convergence of the level maps on the closed strip minus Z
     to it; forming the building with node flags of that vertex at the strip positions of Z; the bubbles themselves,
     with their gauges and map clauses; the node-collapse clauses between the level gauges and the bubble gauges;
     the domain, landing, side, end, energy and class clauses; and the validity of the building."
     `equation-convergence`, assumptions — replace "and at a level with Z ≠ ∅ the punctured map and smooth clauses
     of the native convergence" by "; the map and smooth clauses at a principal vertex with node flags are
     equation-convergence--punctured-level-clauses."
     `strip-compactness--index-one-sequential-compactness`, evidence (no arrow) — replace "the punctured map and
     smooth clauses are needed only if bubbles at a principal level are not excluded before the limit building is
     formed" by "Concentration exclusion belongs to this action; with it every level has Z = ∅ and
     principalLevel_clauses applies. If a building with bubbles at a principal level were formed first, its
     punctured clauses would be equation-convergence--punctured-level-clauses (not a prerequisite of this route)."
   - Source checks: `PuncturedPrincipalLevelClauses`, `StripJetConvergesOff`, `SmoothClauseAt`, `MemberPassage`
     (definitions); `puncturedPrincipalLevelClauses` (none); `levelJetsOff`; `exists_memberPassage` (none);
     `principalLevel_clauses_of_punctured`; `principalJetBridge`; `allChart_off_core`; `puncturedMapClause`;
     `buildingLocus_relOpen`; `puncturedVertexMapClause`; `puncturedVertexSmoothClause`;
     `smoothClauseAt_of_allChart`; `stripCoord_avoid_buildingLocus_iff`; `smoothClauseAt_of_parametrizedConverges`;
     `principalEquationPassage`; `levelStripMap_eqOn_shift`; `principalLevel_clauses` (Z = ∅; the vertex carries a
     configuration); `allChartMapConverges_of_stripJet`; `affine_of_allChartMapConverges`; `buildingLocus`,
     `smoothBuildingLocus`, `ParametrizedConverges`, `RepresentsStationaryBubble`; `Configurations` (unary
     configurations have positive energy).
