# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--selected-physical-section and mixed-regularity--selected-fredholm

Source: `research/agents/weight_actions/section/referee/REPORT.md`

## Referee report: actions `mixed-regularity--selected-physical-section` and `mixed-regularity--selected-fredholm` (agent `psref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdicts and record text. Compiled evidence in this folder: `psref_Check.lean`
(sha256 `e3a18ad5a042…`, strict `leanq.py check`, exit 0, receipt 19:01:47) with `psref_centre_fderiv_fredholm`,
`psref_centre_residual_zero`, `psref_domain_is_weight_delta`, `psref_translation_kernel`,
`psref_fredholm_is_fderiv_index` and enforced three-axiom checks of the reviewed declarations;
`psref_OffRegion.lean` (sha256 `775922761011…`, exit 0, receipt 19:02:40) with `psref_map_off_region`.

### Verdicts

- **Action 1** `mixed-regularity--selected-physical-section`: **accurate with wording** (wording below).
- **Action 2** `mixed-regularity--selected-fredholm`: **accurate**, with the selection note.

No high-severity finding. Reviewed: the five files of `JainFirst/Unconditional/SelectedSection/` (sha256 prefixes
`0662053b9b60` Interfaces, `50584f0fbb3d` Planes, `60a4f53f784d` Main, `2debf81d74c9` ConsumerFit, `5f5a77afaadf`
Audit; they match the author's receipts). No `sorry`, `axiom`, `native_decide`, `admit`, `implemented_by`; only
committed modules are imported. Blueprint read at `origin/main` = `c65a514`.

### Findings

- **M1. "Section on the full weighted domain" must be worded locally.** The chart's coordinate space and the domain
  of the linearization are all of `StripW1p δ C.planes 4` (Interfaces.lean:153, :162; StripSpaces.lean:33–36). The
  realization is local: `SectionRealized` (NativeInterface/V2/Strips.lean:77–115) says the section equals the
  weighted residual only on the smooth core, almost everywhere (:92–95), is C^∞ on the open region (:80–81), and
  says nothing outside the region. The region is `{b | ‖value b‖ < radius}` (StationaryStripTube.lean:74;
  SpatialStripTube.lean:83), an open neighbourhood of 0 (radius > 0, SpatialStripTube.lean:50); the core is
  `region ∩ range representedInclusion` (StationaryStripTube.lean:86). Outside the region `tube.map b` is the centre
  by convention (`psref_map_off_region`). This matches the manuscript's "shrinking the W^{1,4}_δ chart"
  (tex 2724–2727).
- **M2. Retention is lost silently through existential Props.** `MixedStageCompatibleCoreFredholmAt`
  (MixedStageCompatibleCoreFredholm.lean:77–97), `…SpatialSectionOn` (MixedStageCompatibleCoreSpatialSection.lean:62–80)
  and `…TranslationSliceAt` (MixedStageCompatibleCoreTranslationSlice.lean:59–88) are ∃-Props: nothing obtained from
  them can be identified with Cᵤ. The bridges `CompletedPhysicalSection.fredholmAt` (ConsumerFit.lean:81) and
  `selectedSection_spatialSectionOn` (:136) are correct but forget the identity once used. Concrete case:
  `stageWeight_translationSliceAt` (SelectedEndJets/ConsumerFit.lean:82–90) is built from a fresh
  `stageWeight_fredholmAt` witness, not from Cᵤ. Consumers must cite the retained fields: `selectedSection_*`,
  `CompletedPhysicalSection.translationOrbit`, `chart_centre`, `selectedSection_translationOrbit`.
- **M3. Two facts of the construction are not retained.** `selectedSection := Classical.choose (∃ C, C.FredholmRound)`
  (Main.lean:95–100) picks some witness: the retained frame is not asserted to carry the tail certificate
  `SphereStripCertifiedTails` (produced at Fredholm.lean:120), and the compactness of the background range
  (`hCompact`, Fredholm.lean:154–157) is not kept. No currently cited consumer Lean needs either. Record the
  limitation.
- **L1. "In the frame."** The residual is read in the tube frame `C.tube.frame b w`
  (SpatialStripSectionChart.lean:50; SpatialStripTube.lean:166–169), not literally in Fᵤ; Fᵤ determines that frame
  through the canonical compact tube (Interfaces.lean:114; MixedStageCompatibleCoreSpatialTube.lean:137–139). The
  same holds for the translation vector of represented-translation-jet.
- **L2. The centre zero is structural.** `sectionMap 0 = 0` in `chart_centre` is `spatialSection_zero`
  (SpatialStripNonlinearSection.lean:77) and holds for any background; that u solves the equation enters only through
  the core residual clause at b = 0 (`psref_centre_residual_zero`).
- **L3.** `ends_fixed` (Interfaces.lean:119–122) follows structurally from any tube with `map_zero`
  (Main.lean:70–73); trivial off the region, with content on it.
- **L4.** The plane identification (Planes.lean:65–131) holds on the tube region, not on the whole completion;
  `SectionRealized` asserts it only on the core (Strips.lean:96–101).
- **L5. Arrows.** Action 1 reaches `mixed-index--physical-section` only inside `mixed-index--fredholm-derivative`
  (Fredholm.lean:156–157), which it reaches through selected-weight (`StageWeight`,
  SelectedWeight/Interfaces.lean:153–155; Main.lean:90). Keeping the arrow from physical-section is honest (the
  retained data satisfy that node's predicate, `selectedSection_spatialSectionOn`); the evidence must say that Cᵤ is
  chosen among the fredholm-derivative witnesses that selected-weight supplies. An explicit fredholm-derivative arrow
  is optional (already transitive).
- **L6. Record files.** `StripSectionChart.SectionRealized` is in `NativeInterface/V2/Strips.lean:77`, not
  `Analysis.lean`.
- **L7.** The Lean is stated for every δ with `StageWeight`, not only the retained one (stronger, harmless).
- **L8. Audit coverage.** `Audit.lean` does not guard the structure or the claim predicates; the referee's check
  does. The author's note that section variables "became sorry" is how the module system treats private instances in
  public statements (reproduced: a private `local instance` gave `sorryAx`); the reviewed files avoid it and all
  guards pass.

### Answers

1. **What the Lean says; non-vacuous.** `CompletedPhysicalSection` (Interfaces.lean:88–137): `frame` (:91) is a
   `StripProductTransport` of `(core u).straightened`, with `core u = MixedStageCompatibleCoreMap.ofStrip G u`
   (no choice, MixedStageCompatibleCoreMap.lean:45–47); `background` equals the true jet on the closed strip
   (:93–96); `tube` is on `mixedStageCompatibleCoreSpatialPlanes` of that frame (:98–99), the vertex-brane and
   stage-brane tangent planes in the frame (MixedStageCompatibleCoreSpatialPlanes.lean:56–60, :90–92); the
   coefficient maps of the original `A.complexStructure` are smooth on `domain × ball 0 radius` (:101–112);
   `compactTube_eq` pins the tube (only the radius > 0 is free); `map_zero`, `ends_fixed`, `realized`, `hasFDerivAt`
   (the derivative is computed by `spatialSection_hasFDerivAt_zero`, SpatialStripNonlinearSection.lean:98, not
   supplied). `c.SectionRealized A i o lower upper` (Strips.lean:77–115) asserts: the brane supports are the chord
   Lagrangians (`G.vertexConstraint`, `edgeStage stage`); p = 4 admissible; 0 < δ; the region is open, contains the
   core and lies in its closure; the section is C^∞ on the region; a complexified jet reader gives a
   `TubularChartRealization`; on the core the map is smooth on the closed strip and almost everywhere on the open
   strip `sectionMap b = e^{δ|s|}·frame b (stripResidual A (map b))` with
   `stripResidual = ∂ₛ + J_A(t,·)(∂ₜ − X_H)` (Strips.lean:38–42); on the core the frame takes the lower/upper planes
   to the tangent spaces of the branes at t = 0, 1; bounded weighted traces on both sides; on the core the first
   variation of the maps is the frame inverse of the jet; the frame is uniformly equivalent to the ambient norm on
   the region. `StripW1p δ C.planes 4` is the closure of the e^{δ|s|}-weighted compactly supported jets with boundary
   values in the moving planes (StripSpaces.lean:21–36), the record's "full original moving-trace domain".
   Inhabited for the right reasons: height stages by the proved `stageWeight_fredholmAt` (Main.lean:84); the full
   stage by empty chords (`hw.2.2`, :89); radius > 0; the residual clause is non-vacuous
   (`psref_centre_residual_zero`). `selectedSection_proof_irrel` holds by `rfl`; the value depends only on
   (G, φ, a, F, aL, P, δ, s, i, o, u). The choice among Fredholm sections narrows the selection and does not change
   action 1; it places Cᵤ downstream of fredholm-derivative through selected-weight, which is not circular.
2. **Manuscript and `mixed-index--physical-section`.** Yes. One weight below the gaps and the decay bounds, and for
   each strip a Fredholm D_u : W^{1,4}_δ → L^4_δ on a shrunk weighted chart (tex 2713–2718, 2724–2727, 2794–2796).
   The section is that of `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground`, called inside the
   uniform Fredholm theorem (Fredholm.lean:156–157). Hypotheses discharged for a member and an arbitrary strip:
   height Hamiltonian `P.height s hs`; round ends `P.ends_round s hs` (used at Fredholm.lean:185); reference
   nondegeneracy and finiteness from the generic axes; 0 < δ < ε from the cap; certified transport
   (Fredholm.lean:120); jet background with compact range (Fredholm.lean:146–155); the strip universally quantified
   with no hypothesis (Fredholm.lean:108).
3. **Action 2.** `selectedSection_fredholm` (ConsumerFit.lean:128–133) proves `FredholmRound`
   (Interfaces.lean:180–184): the linearization is `IsFredholm`, its index equals the round-model index, and the
   round model is `IsFredholm`. The linearization acts on `StripW1p δ C.planes 4` (:160–166), the chart's own
   unchanged weight-δ domain. "Fredholm" is Mathlib's `ContinuousLinearMap.IsFredholm` (closed range of finite
   codimension, complemented finite-dimensional kernel); the index is dim ker − dim coker. The round model is
   `stripConstantPrincipal Jr δ C.planes 4` on the same planes and weight. The "unrelated chart" warning is
   respected: the Fredholm operator is the derivative of Cᵤ's own section (`psref_centre_fderiv_fredholm`). Cᵤ is
   defined once, as a witness of a proved theorem, before every consumer: an honest retention, the record's own
   "identify" route. Record as proved with inputs `selected-physical-section` and
   `mixed-index--fredholm-derivative`.
4. **Consumers.** represented-translation-jet: fits —
   `exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets` (TranslationOrbit.lean:56–77) takes exactly
   the retained data (ConsumerFit.lean:104–121); remaining premises `hH` (class field), `u.Nonstationary`, `hEnd`
   (now supplied by `pairEndJets_of_heightStage`, SelectedEndJets/Main.lean:157–177; `psref_translation_kernel`);
   the record says "every strip" but the cited theorem needs nonstationarity (for stationary strips the longitudinal
   vector is 0); do not use `…TranslationSliceAt` or `stageWeight_translationSliceAt` (M2). arbitrary-zero-recovery:
   fits — `chart_centre` (ConsumerFit.lean:91–97) gives the shape of `PairIndexParityAcceptance` /
   `PairRegularityAcceptance` (Strips.lean:192–198, :182–188); L2 applies. selected-actual-weighted-inverse: does
   not fit the cited Lean, which needs a `CobordismFixedBoundarySpatialSectionData` (another object); its zeros must
   be zeros of `Cᵤ.chart.sectionMap` on `Cᵤ.tube.region`, its Fredholm input is `selectedSection_fredholm`.
   collar-coverage--sobolev-frame-realizations: polygon-based (`SobolevRealization`,
   NativeInterface/V2/Sobolev.lean:79–92); "the same F and trace planes" means Cᵤ's tube frame and `Cᵤ.planes`,
   transported explicitly. No cited consumer needs the certificate or the compactness. Records needing the note "use
   exactly `selectedSection` and its fields; never a witness of `…FredholmAt`, `…SpatialSectionOn` or
   `…TranslationSliceAt`": represented-translation-jet, translation-jet-nonzero, selected-actual-weighted-inverse,
   arbitrary-zero-recovery, collar-coverage--sobolev-frame-realizations, mixed-regularity.
5. **Inputs.** Proved nodes: ordinary-stage-data (`OrdinaryStageFamily`, `HeightStage`, `FinalDisjoint`, `height`);
   selected-weight (`StageWeight`, `stageWeight_fredholmAt`); fredholm-derivative (the definition
   `MixedStageCompatibleCoreFredholmAt`). Unowned base lemmas (part C): `value_mem_movingPlane_of_region`,
   `spatialFiberBoundary_tangentAt`, `mixedStageCompatibleCoreSpatialCompactTube_boundary`, `…Planes_mem`,
   `…Planes_finrank`, `mixedStageBoundaryBrane_valid`, `_boundaryless`, the tube API (all in the proof chain of the
   proved physical-section node). No open node's conclusion is used.
6. **Record text.**
   - Action 1, title "Realize each selected-stage physical section". Statement: For every member P of the class
     𝒫(a, F, aL) of ordinary-stage-data, every weight δ with StageWeight(P, δ) (in particular the retained weight of
     mixed-regularity--selected-weight), every stage s ≠ ∅, every chord pair and every actual native strip u of
     P(s), the retained completed physical section Cᵤ is constructed. It consists of: a rotation transport Fᵤ of the
     straightened compatible core of u; a tube Tᵤ at weight δ on the moving trace planes of Fᵤ (the tangent planes
     of the original vertex and stage branes at the boundary points of u, read in Fᵤ), with the canonical compact
     tube of the core and Fᵤ; the true first-jet background on the closed strip; the section chart of Tᵤ on the full
     weighted completion W^{1,4}_δ of those planes. Its centre is u, and every state has the two original end
     chords. Along both boundary lines of every state of the tube's coordinate region, the tube frame takes the
     planes exactly to the tangent spaces of the original vertex and stage branes. On that region (an open
     neighbourhood of 0) the section is smooth, and on its dense smooth core it equals, almost everywhere, e^{δ|s|}
     times the original nonlinear residual of P(s) read in the tube frame. The section has the stated linearization
     as its derivative at 0. Cᵤ depends only on (P, δ, s, u). The full stage with disjoint final supports has no
     chords. Nothing is claimed for P(∅).
   - Action 1, assumptions: Any member P, so the statement holds for the member selected later, with its full
     original chord paths and branes. δ with StageWeight(P, δ), fixed before the strip. No hypothesis on the strip.
     Cᵤ is defined once, by choice among the realized sections with Fredholm derivative of the round index that
     selected-weight supplies for every strip. Every consumer uses exactly Cᵤ and its frame Fᵤ, tube Tᵤ, planes and
     linearization (the fields of `selectedSection`); no consumer re-extracts a witness from
     MixedStageCompatibleCoreFredholmAt, …SpatialSectionOn or …TranslationSliceAt. Fᵤ is not asserted to carry the
     tail certificate, and the compactness of the background range is not retained.
   - Action 1, needs: ordinary-stage-data, mixed-regularity--selected-weight, mixed-index--physical-section.
   - Action 2, title "Prove the selected section Fredholm". Statement: For every member P, every δ with
     StageWeight(P, δ), every stage s ≠ ∅ and every actual strip u of P(s), the linearization of the retained section
     Cᵤ (the derivative at 0 of its chart's section) is Fredholm on its unchanged weight-δ domain W^{1,4}_δ of the
     retained moving planes. Its index is that of the constant round model on the same planes and weight, and that
     model is Fredholm. Assumptions: as for action 1; "Fredholm" is Mathlib's `IsFredholm`; the index is
     dim ker − dim coker. Needs: mixed-regularity--selected-physical-section, mixed-index--fredholm-derivative.
   - Source checks: `CompletedPhysicalSection` (structure), `FredholmRound`, `BoundaryPlanes`;
     `exists_selectedSection` (P, StageWeight, s ≠ ∅, u; nothing on u); `selectedSection` (the only
     `Classical.choose`); the field theorems; `spatialStripTube_boundaryPlanes` (0 ≤ δ, canonical compact tube);
     `selectedSection_fredholm`; `selectedSection_spatialSectionOn`; `selectedSection_translationOrbit`
     (HeightStage, u.Nonstationary, δ < rate, hEnd); `stageWeight_fredholmAt` (StageWeight, HeightStage);
     `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts` (reference nondegeneracy and finiteness,
     height Hamiltonian, round ends; every strip; 0 < δ < ε);
     `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground` (height Hamiltonian, 0 < δ, jet
     background, compactness; constructed at Fredholm.lean:120, :154–157); `StripSectionChart.SectionRealized`
     (definition).
