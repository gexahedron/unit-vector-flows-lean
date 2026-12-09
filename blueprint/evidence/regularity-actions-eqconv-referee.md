# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: equation-convergence

Source: `research/agents/weight_actions/eqconv/referee/REPORT.md`

## Referee report: action `equation-convergence` (agent `eqref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `eqref_RefereeCheck.lean`
(sha256 `c584509da8c37f55…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T19:27:05+0100; two earlier receipts
of the referee's own drafts failed and were fixed) with 19 enforced three-axiom checks and the theorems named below.

### Verdict

**Accurate with wording.** No high-severity finding. `principalEquationPassage` (`Main.lean:29`) proves
`PrincipalEquationPassage` (`Interfaces.lean:116`) with no hypothesis, for every member of `OrdinaryStageFamily` and
every stage, the base stage included. The statement is non-vacuous; its equation is literally the equation of a
strip of `P.data s`; its energy is the original strip energy; the window reparametrization is a translation of the
same strip; no clause depends on a junk value. The route is the standard compactness route and no hypothesis on the
member is hidden. Recording the action as proved is honest and the record need not be split first, provided the
statement is worded as below, the stale assumptions, evidence and files are replaced, and the three consumer
records get the notes below.

Integrity: the strict build receipts of all 11 modules (agent `eq`, 18:32–19:12, exit 0) match the sources and the
dependency artifacts, checked hash by hash; no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`unsafe`, `opaque`; `Audit.lean` has 37 enforced three-axiom guards (one per public theorem) and 2 hypothesis-free
examples.

### Findings

- **M1. Nobody owns the punctured map and smooth clauses for a level with Z ≠ ∅.** The consumer fit covers only
  Z = ∅ (`principalLevel_clauses`, `ConsumerFit.lean:158`, hypothesis :174–175; `stripJetConverges_of_principalLimit`
  :78). At a principal vertex with node flags (bubble points, e.g. a minimal-disc limit) the map clause
  `AllChartMapConverges … (buildingLocus D J b v)` (`NativeInterface/V2/Boundary.lean:338–340`) and the smooth clause
  within `smoothBuildingLocus` (:344–359) need punctured versions of `allChartMapConverges_of_stripJet`
  (`Extraction/LevelChartConvergence.lean:250`) and `affine_of_allChartMapConverges`
  (`Extraction/StripChainConvergence.lean:68`): from strip-coordinate jets on compact subsets of complexStrip \ Z to
  the clauses on the building loci. `PrincipalLimit` supplies exactly their input. This is native-side glue outside
  this action's statement; it must be named in `ordinary-low-dimensional-compactification` and in
  `strip-compactness--index-one-sequential-compactness` (if bubbles at a principal level are not excluded before the
  limit building is formed). A separate child node is optional.
- **M2. The `ordered-levels` record must say it owns the hypothesis:** proving `WindowEnergySmall δ … Z_i` (finitely
  many concentration points from the energy bound of `degree-energy-bound`, after a subsequence), the centres
  c_{i,m}, the sets Z_i, the common subsequence and the order of the levels. The split is sound: any δ > 0 works for
  the concentration analysis; the hypothesis survives subsequences (`windowEnergySmall_comp`, `ConsumerFit.lean:64`)
  and is monotone in δ (referee's `windowEnergySmall_mono`).
- **M3. The committed fields do not describe the new statement.** Assumptions say "only the required
  index-one/index-two sequences", but the Lean holds for every sequence of strips with fixed end chords; evidence
  still calls the derivative estimate "the separate Open small-energy application" (it is proved; the window bound is
  `Gradient.lean:188`); files list only `Boundary.lean`.
- **L1. Wording.** Z is any finite subset of ℂ (`Interfaces.lean:119`); "disc" means the disc intersected with the
  closed strip (:59); the sequence has one fixed pair of end chords (:118–119); the boundary clauses hold at boundary
  points outside Z (:81–82); the jet clause concerns chart derivatives taken within the closed strip on the part of
  the window that v maps into the chart source (:83–86), and every window point lies in that part for the chart at
  its own value (`jetLocus_covers`); in (b) the subsequence is of the same translated strips with the same centres
  along σ (:126–128); nothing is claimed about the ends, the energy or the points of Z of the limit.
- **L2.** `principalLevel_clauses` obtains its own δ (`ConsumerFit.lean:202–203`) separately from
  `principalEquationPassage` (`Main.lean:31`); both are half of an existential small-energy threshold and are not
  provably equal. Harmless: a consumer proves the hypothesis at the smaller one and uses monotonicity.
- **L3.** `principalLevel_clauses` states the map clause on `(↑) '' v₀.surface` (:182–185) and the smooth clause
  within `v₀.surface` (:186–194); these equal `buildingLocus` and `smoothBuildingLocus` at a vertex with no node flag
  (compiled: `buildingLocus_eq_source_of_noFlags`, `smoothBuildingLocus_eq_of_noFlags`). The consumer must check that
  the vertex has no node flag. The equation clause is literal for any building (:195–201).
- **L4. Node policy.** (a) and (b) share one hypothesis and one threshold, and (b) is the Arzelà–Ascoli extraction
  followed by (a) (`Upgrade.lean:260–262`); one node is honest. A strict split would make (b) a child "extract a
  window limit" needed by `ordered-levels`; not considered necessary.
- **L5. Arrows.** Direct uses outside the current arrows: `graphBranes_valid`
  (`Floer/V4/PairExistence/GraphLagrangians.lean:189`, node `vertex-brane`, already a transitive ancestor;
  `Members.lean:62`) and two generic jet-composition lemmas of `DiscWindowData/Jets.lean:93,181` (not that node's
  conclusion; `TimeMap.lean:163,170`). Arrows optional; mention them in the evidence.
  `ordinary-stage-data--round-boundary-data` enters only through `small-energy`. No new arrow is required.
- **L6.** The equation is asserted on the open strip only (`Interfaces.lean:79–80`), exactly like `Strip.equation`
  (`Floer/StripCore.lean:79–83`); the equation within the closed strip at the boundary lines is not stated, is not
  needed by the consumers and follows from `homogeneousStrip_equationWithin_of_interior`.

### Answers

1. **What the Lean says; non-vacuous.** `FloerEquationAt` (`Interfaces.lean:66–70`) is `Strip.equation` with
   `stripMap map` replaced by `realRead v` and `stripTimeDerivative` unfolded; same Hamiltonian, same structure
   family, same time coordinate. Compiled: every strip satisfies it for its own complex map on the open strip
   (`floerEquationAt_of_strip`); a constant map satisfies it exactly where X_H vanishes
   (`floerEquationAt_const_iff`). `complexDensity` (`StripBubbleAccounting.lean:38–40`) is the indicator of the open
   strip times `stripDensity` = ω(∂ₛu, ∂ₜu − X_H) (`StripCore.lean:58–60`), the integrand of `Strip.energy` and of the
   small-energy mass (`OrdinaryStageSmallEnergy.lean:103`); compiled: its integral is `Strip.energy`.
   `longitudinalShift` (`Floer/StripLongitudinalShift.lean:59`) is a strip of the same datum with the same chords and
   `(u.longitudinalShift c).complexMap z = u.complexMap (z + c)` (compiled). Non-vacuity: a constant sequence
   satisfies the hypothesis for every δ > 0 and every Z (`windowEnergySmall_const`); for every member, stage (base
   stage as an explicit example), strip and centre, (a) returns the translated strip
   (`principalLimit_constant_member`); the hypothesis fails at level 0 (`not_windowEnergySmall_zero`). Junk values
   excluded: `realRead v` is differentiable at interior points outside Z (`principalLimit_mdifferentiableAt`); the
   closed strip has unique derivatives; the jet locus covers the window (`jetLocus_covers`); `PrincipalLimit`
   depends only on v on the window (`principalLimit_congr`) and the limit is determined there
   (`principalLimit_unique`); Z may contain boundary points (boundary bubble) or points outside the strip.
2. **Standard route, nothing hidden.** δ = δ₀/2 (`Members.lean:82–88`) with δ₀ from `member_smallEnergyGradient`
   (:69–78), the first conjunct of `ordinaryStageFamily_exists_smallEnergy_strip G φ P` for the same P; chosen before
   the stage, chords, sequence, centres and Z. Gradient bound (`Gradient.lean:141–217`): a real disc of radius
   ρ ≤ min(r/4, 1/4, δ₀/4), ρ² + E < δ₀, small-energy applies, finite subcover. Straightening:
   `chordFlowStraightenedData` (`ChordFlowUntwisting.lean:35`) has Hamiltonian literally 0 and the pulled-back
   structure; lower brane kept, upper brane `chordFlow A 0 1 ⁻¹' L₁`, a compact Lagrangian embedding
   (`ChordFlowBoundary.lean:52,68`); C⁰ convergence passes by uniform continuity of the flow
   (`Upgrade.lean:192–203`); gradient bounds pass by a chart and immersion argument (`Transfer.lean:59–289`).
   Bootstrap: `homogeneousStrip_limit_closed_smooth`, `higher_convergence_homogeneous_closed_edge`,
   `higher_convergence_native_interior_timeDependent` are stated for an arbitrary strip datum with zero Hamiltonian,
   an arbitrary jointly smooth time-dependent structure and compact Lagrangian embedding branes, with no hypothesis
   on J near the boundary; roundness enters only inside `small-energy`. New lemmas, all proved: gradient bounds of
   translated strips; transfer to straightened strips; jets with nonempty Z and a merely continuous limit
   (`Straightened.lean:66–263`); jets through the time map (`TimeMap.lean:36–187`); the Floer equation of the limit
   (`floerEquationAt_of_straightened`, `Upgrade.lean:79–151`); Arzelà–Ascoli outside Z (`Extraction.lean:44–80`);
   boundary conditions by closedness of the branes (`Extraction.lean:84–107`). This is the compactness route of the
   references the manuscript cites; no new mathematical route.
3. **Scoping.** Honest with the notes. The Lean contains the window derivative estimate, regularity up to the
   boundary, the actual equation, the boundary conditions, all jets and the extraction, on the same translated
   sequence. (i) `WindowEnergySmall` is the job of `ordered-levels` (note M2); `degree-energy-bound` needs none.
   (ii) "Every locally uniform limit of the same sequence" is honest: (b) produces such limits and (a) is the
   regularity upgrade a consumer applies once it has identified a limit. (iii) The Z ≠ ∅ glue belongs to
   `ordinary-low-dimensional-compactification` (and index-one compactness if needed) (M1). (iv) "For all sequences"
   is stronger, proved and harmless. Everything else (ends, finite energy and accounting, removable singularities
   and bubbles at Z, nonstationarity, identifying each level as an actual unary configuration with C⁰ convergence
   of the level maps, the native bridge, node, neck, domain, end, side, energy and class clauses) belongs to the
   compactification actions.
4. **Consumer fit.** `principalLevel_clauses` (`ConsumerFit.lean:158–237`) delivers for the level gauges
   `StripJetConverges`, the map and smooth clauses (literal at a vertex without node flags, L3) and the literal
   equation clause on `smoothBuildingLocus`. Its hypotheses are genuine consumer obligations: the native bridge
   (actual unary marked data, `pairData = P(s)`, the two stage branes), a `.main` vertex carrying an actual unary
   configuration, `WindowEnergySmall` with Z = ∅, C⁰ convergence of the level maps on the closed strip.
5. **Inputs.** Proved nodes: `small-energy` (`Members.lean:76`), `ordinary-stage-data` (only `P.data s`),
   `equation-convergence--physical-data` (consumer fit only). Files of other proved nodes: `vertex-brane`,
   `StageBraneGeometry.lean:72,294`, `DiscWindowData/Jets.lean:93,181`. Base lemmas with no blueprint node, none the
   conclusion of an open node, all under the three axioms: `HomogeneousStripClosedLimit`, `HomogeneousStripEdgeJets`,
   `HomogeneousStripInteriorJets`, `HigherConvergenceBasic`, `HigherConvergenceLocal`, `HigherJetFixedTransport`,
   `StripBubbleChartJetBounds`, `Pairwise/TrineHeightProfileSmoothConvergenceHomogeneous`,
   `CompactnessG3dSubsequence`, `ChordFlowUntwisting`, `ChordFlowConcentrationDensity`, `ChordFlowRawEnd`,
   `ChordFlowBoundary`, `Cards/GeneratorsFlow`, `GraphNativeStripConcentration`, `Extraction/LevelChartConvergence`,
   `Extraction/StripChainConvergence`, `NativeInterface/V2/UnaryConfigurationStripTopology`. All 31 ancestors of the
   node are proved. No arrow change required.
6. **Record text.**
   - Title: keep "Pass the equation to required principal limits".
   - Statement: For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data there is one threshold δ > 0, the
     same for all stages (the base stage included), such that the following holds for every stage s, every pair of
     chords x, y of P(s) from the vertex brane to the stage brane, every sequence u_m of original native strips of
     P(s) from x to y, every sequence of real centres c_m and every finite set Z ⊂ ℂ. Suppose every point of the
     closed strip outside Z has a disc on whose intersection with the closed strip the original energy of the
     translated strips u_m(· + c_m) is eventually below δ. Then: (a) every map v to which the translated strips
     converge locally uniformly on the closed strip minus Z is smooth there, up to both boundary lines; satisfies
     the actual Floer equation of P(s) at every interior point outside Z (same Hamiltonian, same time-dependent
     structure, exactly the equation of a strip); maps the points of the lower boundary line outside Z to the vertex
     brane and those of the upper line outside Z to the stage brane; and in every chart of the target the
     derivatives of every order of the translated strips, taken within the closed strip, converge locally uniformly
     to those of v on the part of the closed strip minus Z that v maps into the chart. (b) For some strictly
     increasing σ the translated strips u_{σ(m)}(· + c_{σ(m)}) converge locally uniformly on the closed strip minus
     Z to a map with all the properties in (a). Nothing is claimed about the ends, the energy or the points of Z of
     the limit.
   - Assumptions: P is any member of the class, including its protected base stage. Only P(s) and the small-energy
     estimate of P are used; no regularity, selection, index or energy-bound hypothesis, and no hypothesis on the
     structure near the boundary. δ is chosen after P and before the stage, chords, sequence, centres and Z (half
     the small-energy threshold of P). The statement holds for every sequence of strips with fixed end chords, in
     particular for the required index-one and index-two sequences. The window reparametrizations are the
     translations by c_m; (a) concerns the same translated sequence, (b) the same centres along σ. ordered-levels
     supplies the absence of concentration, the centres, the sets Z and the common subsequence; the compactification
     actions own the identification of the limits as unary configurations, their ends and energy, and the points of
     Z.
   - Needs: unchanged (`small-energy`, `ordinary-stage-data`, `equation-convergence--physical-data`).
   - Consumer notes: `ordered-levels` owns, for each required principal level i of the same P and stage s, the
     centres c_{i,m}, a finite set Z_i, the proof of `WindowEnergySmall` at the δ of `principalEquationPassage`
     (concentration analysis from the energy bound of `degree-energy-bound`; every δ > 0 suffices; stable under
     subsequences), one common subsequence (iterate (b) with `principalLimit_comp`) and the order of the levels.
     `ordinary-low-dimensional-compactification` owns finite energy and energy accounting of the levels, removal of
     singularities and the bubbles at Z_i, the chord ends, nonstationarity, making each level an actual unary
     configuration of a native geometry with C⁰ convergence of the level maps to it, and the domain, node, neck,
     end, side, energy and class clauses; at a principal vertex without node flags `principalLevel_clauses` gives
     the map, smooth and equation clauses; at a principal vertex with node flags it must also prove punctured
     versions of `allChartMapConverges_of_stripJet` and `affine_of_allChartMapConverges` (not compiled yet); the
     equation clause there is `principalVertex_equationConverges`.
     `strip-compactness--index-one-sequential-compactness`: the same note; the punctured clauses are needed only if
     bubbles at a principal level are not excluded before the limit building is formed.
   - Source checks: `PrincipalEquationPassage`, `WindowEnergySmall`, `FloerEquationAt`, `PrincipalLimit`
     (definitions); `principalEquationPassage` (no hypothesis); `member_equationPassageAt` (δ = δ₀/2);
     `member_smallEnergyGradient`; `equationPassageAt_of_smallEnergy` (symplectic compact target, isometric
     immersion, compact Lagrangian embedding branes, the small-energy gradient estimate);
     `principalLimit_of_tendsto` (compact gradient bounds, C⁰ convergence); `floerEquationAt_of_straightened`;
     `compact_gradient_bound`; `compact_gradient_bound_transfer`; `homogeneous_jets_off`; `jets_comp_timeMap`;
     `exists_subseq_tendstoLocallyUniformlyOn`; the three base bootstrap lemmas (any strip datum with zero
     Hamiltonian; no hypothesis on the structure); `chordFlowStraightenedData`; `chordFlowRawEnd_derivatives`;
     `principalLevel_clauses` (bridge facts, a `.main` vertex, `WindowEnergySmall` with Z = ∅, C⁰ convergence of the
     level maps); `stripJetConverges_of_principalLimit` (Z = ∅); `windowEnergySmall_comp`, `principalLimit_comp`.
