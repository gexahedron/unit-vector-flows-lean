# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: equation-convergence--physical-data

Source: `research/agents/weight_actions/equation/referee/REPORT.md`

## Referee report: action `equation-convergence--physical-data` (agent `ecref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `RefereeCheck.lean`
(sha256 `3c22a20d…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T15:27:37+0100).

### Verdict

**Accurate with wording.** The Lean statement `PrincipalWindowDataConverges` is non-vacuous and proved with no
hypothesis. It covers every principal clause the existing native producer needs. It does not cover the disc-vertex
clause, which no active action owns (H1).

Sources read directly: `JainFirst/Unconditional/EquationData/{Interfaces,Translation,Main,ConsumerFit,Audit}.lean`.
The author's receipts match the current hashes of all five modules; `build_missing.py --list` reports 0 stale modules.

### Findings

- **H1 (blueprint gap, not a defect of the Lean).** The equation clause of `ParametrizedConverges` holds at every
  vertex (`Boundary.lean:396-401`, `∀ v`), so also at the `.disc` vertex of the minimal-disc limits
  (`FaceRealization` `.inr`, `Boundary.lean:491-505`; `RepresentsStationaryBubble` :474; `RepresentsDiscFibre` :467).
  There the target one-form is `0` and the target structure is the label structure (`Boundary.lean:108,114`); the
  gauge is a bubble rescaling and the clause is a genuine C^k limit. `ordinary-low-dimensional-compactification`
  needs it (`Extraction/Interface.lean:116-139`, `Gate4Accepted`). No active action states it: checked in the whole
  "Stable extraction" group, `round-minimal-disc-charts*`, `ordinary-index-two-bubble-control*`,
  `strip-compactness*`, `cross-block-bubbles*`, `collar-coverage`, `mixed-regularity--native-quotient-coverage`.
  Missing action: `equation-convergence--disc-window-data` (below).
- **M1.** Remove the arrow `equation-convergence--physical-data → small-energy`. The small-energy route is
  `exists_uniform_smallEnergy_strip` (`SmallEnergy/StripSmallEnergy.lean:336`), whose data hypotheses are strip
  readings `HalfChartDataConvergeWithin`, discharged for one fixed datum by the committed library lemmas
  `stripLower/Upper_halfChartDataConvergeWithin_const` (`SmallEnergy/StripCharts.lean:243,252`).
  `equationConverges_almostComplexInChartAt` has no consumer in the repository. `StripReadingDataConverges` is a
  separate conclusion and must not be recorded under this action.
- **L1.** The main theorem is the geometry-free, sub-locus form of the committed lemma
  `equationConverges_levelGauge` (`Extraction/StripChainConvergence.lean:126`); cite both.
- **L2.** Coverage holds where producers use level gauges. The only existing producer
  `parametrizedConverges_stripChain` does so at every level (:197, :260-262); no producer of minimal-disc limits
  exists yet. Every Möbius map between unary discs respecting the punctures is a level gauge, so level gauges are
  always available at a unary main vertex. The record should say that principal vertices are produced with level
  gauges.
- **L3.** Membership in the class is never used (`Main.lean:39-40` is `levelGaugeDataConverges (P.data s)`); the
  statement holds for every strip datum. Record this.
- **L4.** The native clause needs a geometry bridge that is not part of this action: `UnaryStripData D l₀ l₁` and
  `D.pairData l₀ l₁ = P.data s` (`ConsumerFit.lean:96`).
- **L5 (outside this action).** `memberStripSmallEnergy` (`ConsumerFit.lean:148`) discharges every data hypothesis
  of `exists_uniform_smallEnergy_strip` for `P.data s`: `hends` from `roundBoundaryData`
  (`ordinary-stage-data--round-boundary-data`, missing from the needs of `small-energy`), `hlow`, `hupp` from the
  library lemmas. What remains for `small-energy` is geometric: the embedding ι, `J₀` tames σ, the Lagrangian
  embeddings of both branes.
- **L6.** At the disc vertex the map clauses along the rescaling gauge (`Boundary.lean:338-359`) and the
  node-collapse clauses (:360-366) are likewise owned only by the bundled compactification action.
- **L7.** `RepresentsStationaryBubble` forces arity 1 but does not pin the labels `![a,b]` of the stationary main
  vertex; a carrier detail for whoever writes the minimal-disc producer.

### Answers

1. **Statement.** `EquationConverges` (`Boundary.lean:128-150`) tests `v ∈ {1, i}` (complete, one-forms are
   ℝ-linear); `UnaryStrip.polygonData A d` (`Floer/UnaryStripPerturbations.lean:355`) has one-form
   `d(unaryTime)·H(unaryTime,·)` (:390) and structure `J(unaryTime,·)` (:382); `levelGauge d d′ c`
   (`Extraction/StripGauge.lean:190-196`) is the strip translation by `c` in the two strip charts; `affineRead` (:381)
   is definitionally the `φ` of `EquationConverges`. No vacuity: quantified types inhabited, every punctured disc
   nonempty (compiled); the convergence holds because the pulled-back data equal the target data pointwise on
   `d′.surface` for every `m` (`levelGaugeInvariant`, from `StripGauge.lean:429,438`). No hidden hypotheses: 9
   enforced three-axiom guards, 4 hypothesis-free examples; the referee's own guards agree.
2. **Coverage.** "Principal" in the blueprint means the main strip component as opposed to a bubble, i.e. the
   `.main 1 ![a,b]` vertices. Broken index-two strips (both levels) and index-one limits: covered (compiled
   `stripChain_level_clause`). The stationary strip carrying a minimal disc: covered provided its producer uses a
   level gauge (always possible). Disc vertices: not principal, not covered.
3. **Disc-vertex clause: a real gap.** Missing action `equation-convergence--disc-window-data`, group "Stable
   extraction", title "Converge stage data on minimal-disc windows". Statement: for every member P, every stage s
   and every side t₀ ∈ {0,1}, along every sequence of boundary rescaling gauges of unary domains the pulled-back
   unary one-forms of P(s) converge to 0 and the pulled-back almost complex structures converge to the round
   structure J₀, with all chart derivatives, uniformly on compact subsets of the closed disc minus the node point.
   Needs: `ordinary-stage-data`, `ordinary-stage-data--round-boundary-data`. Consumer:
   `ordinary-low-dimensional-compactification` (direct input; keep `equation-convergence` principal-only). The
   statement is true and the proof is short (gauge = level translation ∘ boundary rescaling; source-direction
   derivatives are O(ε_m); `J(t(φ_m z), x) → J(t_side, x) = J₀` by `roundBoundaryData`). Use the locus
   `closedDisc \ {1}` or loci with unique derivatives: the sequence is not constant.
4. **Arrows.** The proof uses only `ordinary-stage-data` (of the class only the field `data`). Arrow to
   `equation-convergence`: justified. Arrow to `small-energy`: not justified, remove; `small-energy` should list
   `ordinary-stage-data--round-boundary-data`.
5. **Record text.**
   - Title: "Converge stage data along principal level gauges".
   - Statement: For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data, every stage s, all unary
     domains d_m and d′, and all translations c_m: pull back the unary one-forms and almost complex structures of
     the same datum P(s) on d_m by the level gauges from d′ (the strip translations by c_m from d′ to d_m). These
     pulled-back data converge to the unary datum of P(s) on d′, with all chart derivatives, uniformly on compact
     subsets of every locus in the punctured disc of d′. On that punctured disc they equal it for every m. The
     disc-vertex clause along disc-bubble rescaling windows is not covered.
   - Assumptions: only the strip datum P(s) of a member is used (the statement holds for every strip datum); the
     gauges are `StripGauge.levelGauge`, and producers of the required limits must use them at their principal
     (unary main) vertices, as `parametrizedConverges_stripChain` does; turning the statement into the native
     clause needs a geometry whose unary data on the pair are those of P(s) (not part of this action); no
     regularity, energy, map convergence or selection.
   - Source checks: `Interfaces.lean` `PrincipalWindowDataConverges` (locus ⊆ d′.surface); `Main.lean`
     `principalWindowDataConverges` (none); `Translation.lean` `levelGaugeInvariant` (z ∈ d′.surface),
     `levelGaugeDataConverges` (locus ⊆ d′.surface); `ConsumerFit.lean` `principalVertex_equationConverges`
     (`UnaryStripData D l₀ l₁`, `D.pairData l₀ l₁ = P.data s`, vertex `.main 1 ![l₀,l₁]`),
     `memberChartStructureConverges` (K compact in d′.surface × chart target); base definitions
     `Boundary.lean` `EquationConverges`, `Extraction/StripGauge.lean` `levelGauge`,
     `Extraction/StripChainConvergence.lean` `equationConverges_levelGauge`.

### What the referee compiled

`RefereeCheck.lean`: `polygonDomain_one_nonempty`, `surface_nonempty` (non-vacuity); `pulledBack_eq_literal`;
`producerClause_of_levelGaugeDataConverges` (re-derives `equationConverges_levelGauge`); `stripChain_level_clause`
(the member theorem gives the clause at every level of `stripChainBuilding`); `disc_vertex_target`, `disc_ne_main`;
enforced axiom guards.
