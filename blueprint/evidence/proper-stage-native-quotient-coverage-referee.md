# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--native-quotient-coverage

Source: `research/agents/weight_actions/nativecoverage/referee/REPORT.md`

## Referee report: `mixed-regularity--native-quotient-coverage` (agent `nqref`, 6 Dec 2026)

Transcription note: the referee could not write report files itself; this is its report as handed back, saved unchanged by the coordinating session. The record was then edited as the findings require (all eight M findings and the wording notes 10, 11, 12 and 14 are applied in `research/agents/weight_actions/edits_nativecoverage.py`).

Independent statement referee of the resumed lane `research/agents/selected_stage_native_quotient_coverage/` and of the record proposal `research/agents/weight_actions/edits_nativecoverage.py`. I read the eight Lean modules, the interface they target, the records of every action the proof uses or touches, and the record proposal (texts printed from the module after import, so the `file:line` anchors are the computed ones). I compiled a check module of my own. I edited nothing outside `research/agents/selected_stage_native_quotient_coverage/resume/referee/` and ran no git command that changes state.

### Verdict

**Status change justified as proposed.** The Lean proves, without any chart, embedding, orbit, index or coordinate hypothesis, exactly the nonstationary clause of `PairRegularityAcceptance` for every stage s ≠ ∅ of every member with a `StageWeight` δ and `AllStripsRegular`. It also proves the clauses (1)–(6) of the restated statement at every nonstationary centre. The restriction to s ≠ ∅, with the base stage split off into a new Open action that every consumer takes as an input, is the honest structure; no consumer relies on a compatibility between charts of different centres. There is no H finding. Eight M findings correct record texts (attributions, one sentence about hypotheses, a stale file list, the wording and witnesses of the new base action, one stale cross-reference in a consumer). They do not affect the status and should be applied in the same edit.

### Findings

Line numbers in `edits_nativecoverage.py` are those of the module source at the time of the review.

1. **M — attribution of the native recovery lemma** (`edits_nativecoverage.py:198`, evidence of the restated action). The fragment "applied to the native strip recovered from b by exists_nativeStrip_of_selectedZero (mixed-regularity--arbitrary-zero-recovery, mixed-regularity--recovered-zero-energy)" names the wrong owner. `exists_nativeStrip_of_selectedZero` is in `JainFirst/Pairwise/NativeSelectedStageSmoothNativeZero.lean`, a file of `mixed-regularity--smooth-completed-translation`; it assembles the theorems of the two named actions. Replace by: "applied to the native strip recovered from b by exists_nativeStrip_of_selectedZero (JainFirst/Pairwise/NativeSelectedStageSmoothNativeZero.lean, a file of mixed-regularity--smooth-completed-translation, which assembles selectedSection_zero_recovery of mixed-regularity--arbitrary-zero-recovery and selectedSection_zero_finiteEnergy of mixed-regularity--recovered-zero-energy)".

2. **M — the shift-derivative lemma is not the statement of its action** (`edits_nativecoverage.py:197`). The fragment "by exists_mixedStagePhysicalShiftDerivative (mixed-regularity--selected-shift-derivative)" reads as if the content of that action were applied. The action states the derivative at 0 of the lift `selectedShiftLift` of the centre u. The lemma used here is the general lemma of that action's file `JainFirst/Pairwise/NativeSelectedStageRawShiftDerivative.lean` (any strip v near u, any family of states representing the shifts of v), applied at the strip recovered from a nearby zero b. The arrow is right, because the lemma is proved and audited with that action; the wording should say what is used. Replace by: "by the general lemma exists_mixedStagePhysicalShiftDerivative (JainFirst/Pairwise/NativeSelectedStageRawShiftDerivative.lean, a file of mixed-regularity--selected-shift-derivative, whose statement is the case of the centre u and its lift selectedShiftLift; here it is applied at the strip recovered from b and the curve of T through b)".

3. **M — one sentence about the hypotheses is wrong for one theorem** (`edits_nativecoverage.py:219–220`). "No chart, embedding, translation vector, index or coordinate system is a hypothesis of the closing theorems: their only hypotheses are the member, its weight and AllStripsRegular." `selectedSection_nativeQuotientChart` does not assume `AllStripsRegular`; it assumes a stage s ≠ ∅, a nonstationary strip u and the onto-ness of the linearization of the retained section of u. Replace by: "No chart, embedding, translation vector, index or coordinate system is a hypothesis of the closing theorems: the hypotheses of selectedMember_nativeQuotientCoverage and selectedMember_nativeQuotientCharts are the member, its weight and AllStripsRegular; those of selectedSection_nativeQuotientChart are the member, its weight, a stage s ≠ ∅, a nonstationary strip u of it and the onto-ness of the linearization of the retained section of u."

4. **M — the restated action keeps two files of the superseded evidence** (`edits_nativecoverage.py:311`, `files_add`). Because `files_add` only appends, the record keeps `JainFirst/Pairwise/NativeSelectedStageNativeRecovery.lean` and `JainFirst/Pairwise/NativeSelectedStageNativeSlice.lean`. Both belonged to the old evidence, which this edit replaces and the history file keeps. Neither is imported, even transitively, by the eight modules. Use the replacing field `files` (supported by `blueprint_apply_lane.py`) instead of `files_add`, with the list `["JainFirst/NativeInterface/V2/Strips.lean"] + LANE_FILES + [the six files now in files_add]`. Adding `JainFirst/NativeInterface/V2/StripSectionChartRestriction.lean` (`SectionRealized.restrict`, used directly) is optional. `JainFirst/Pairwise/GraphEndpoint.lean` is imported only transitively and is not used directly; drop it too unless there is a reason to keep it.

5. **M — the statement of the new base action prescribes an undefined construction** (`edits_nativecoverage.py:233`, `BASE_STATEMENT`). The clause "built on a completed physical section of a representative of q," is not a defined condition: the restated action makes the analogous condition precise as clause (1), but here nothing says what "built on" requires. It also restricts the route: the consumers need only the coverage clause, which could also come from the realized product chart of `mixed-regularity--base-stage`. Also write the chord convention as in Lean. Replace "…every point q of the native translation quotient of the nonstationary strips of P(∅) from i to o, there is a slice chart at the exponent 4 and the weight δ, built on a completed physical section of a representative of q, that is realized for P(∅) with the vertex brane and the empty-stage brane and whose quotient chart has q in its target: the zeros on the slice are represented by nonstationary native strips of P(∅) from i to o, …" by "…every point q of the native translation quotient of the nonstationary strips of P(∅) between i and o, there is a slice chart at the exponent 4 and the weight δ that is realized for P(∅) with the vertex brane and the empty-stage brane and whose quotient chart has q in its target: the zeros on the slice are represented by nonstationary native strips of P(∅) between i and o whose maps are the chart maps, …" and keep the rest. If the owner wants the completed-physical-section route fixed in the statement, state it as a clause: "the full-state part of the chart is the restriction, to an open neighbourhood of 0, of the section chart of a completed physical section with certified tails of a representative of q at δ (in the sense of mixed-regularity--base-completed-sections)".

6. **M — the base assumptions name a retained base section that does not exist** (`edits_nativecoverage.py:244`, `BASE_ASSUMPTIONS`). "its retained sections are the completed physical sections of mixed-regularity--base-completed-sections, not selectedSection, which exists at the stages s ≠ ∅ only." No section is selected at the base stage; `mixed-regularity--base-completed-sections` is about every completed physical section with certified tails. Replace by: "no section is retained at the base stage (selectedSection exists at the stages s ≠ ∅ only); mixed-regularity--base-completed-sections gives the onto-ness of the linearization of every completed physical section with certified tails of every base strip."

7. **M — the new base action should keep the selected witnesses of the action it is split from** (`edits_nativecoverage.py:266`, `NODE_BASE["record"]`). AGENTS.md says: "When splitting properties of selected data, keep the same selected witnesses throughout the proof." The restated action carries `witnesses = {family: ordinary-stage-data, weight: mixed-regularity--selected-weight, section: …}`, and `BASE_ASSUMPTIONS` says "Same member P and same weight δ". Add `"witnesses": {"family": "ordinary-stage-data", "weight": "mixed-regularity--selected-weight"}` to the record, with no `section` because there is none at the base. This passes the witness checks of `blueprint/build.py`: both are prerequisites of the new action, and its only input with witnesses, `mixed-regularity--selected-weight`, has the same two.

8. **M — a consumer keeps a reference to evidence that this edit removes** (`gluing-uniqueness--local-fullness`). Its evidence says: "For one selected strip the small phase-zero zeros map continuously and injectively into the translation quotient (mixed-regularity--native-quotient-coverage, evidence; exists_selectedStage_nativeForwardSlice at NativeSelectedStageNativeSlice.lean:57)." After the edit that sentence is no longer in the evidence of the restated action. Give this consumer, besides `CONSUMER_NOTE`, the appended sentence: "The forward slice cited above (exists_selectedStage_nativeForwardSlice) belonged to the earlier evidence of mixed-regularity--native-quotient-coverage and is not part of its restated proof. The restated action gives, at every nonstationary strip u of a stage s ≠ ∅, a realized chart whose quotient chart is a homeomorphism from the zeros on the slice onto an open neighbourhood of the class of u, and regular-zero coordinates of those zeros at u in the kernel of the sliced derivative, which is onto, so that its dimension is its index, the index of the full derivative minus one."

9. **N — the two options added by the repair change no statement.** The diff of the five repaired files against `resume/orig/` touches only proof bodies, one file option per file and one `set_option … in` line; every statement line is identical. The hashes of `resume/orig/` are the paused hashes pinned in `implementation-source-map.json`.
   - `set_option maxSynthPendingDepth 2` only allows instance search to solve two nested pending problems. With the default, the clause `FiniteDimensional ℝ Ds.ker` did not elaborate at all. It cannot select a different meaning: `FiniteDimensional` is a proposition about the `Module` structure of a submodule (a kernel of a map out of a kernel), whose instances are the canonical submodule instances. My check restates the clause independently and closes it with the lane's term by definitional equality.
   - `set_option linter.unusedVariables false in` before `selectedMember_nativeQuotientCoverage` silences the lint on the name `hs` of a binder whose type the conclusion does not mention. It disables no check.

10. **N — clause (6) of the statement.** The record says "(6) there is a smooth local translation action T on the zeros of C_u (mixed-regularity--smooth-completed-translation)". In `SelectedNativeQuotientChartAt`, T is any `SmoothRegionalZeroAction` for the section, linearization, region and maps of C_u with the compact strip shifts; the proof uses the action of `selectedSection_smoothLocalTranslation`. Read as "an action of the kind constructed there", the sentence is accurate. T is not tied to the chart c, and no consumer uses (6); it is a proved extra conjunct, so keeping it is not dishonest. Wording that avoids the ambiguity: "(6) there is a smooth local translation action T on the zeros of C_u (of the kind constructed by mixed-regularity--smooth-completed-translation: a chart of the zeros of C_u near 0 onto an open subset of the kernel of its linearization with a jointly C∞ partial action of ℝ that reproduces the shifts of the maps) with a smooth phase-fixing time for the slice of Q: …".

11. **N — chord direction** (lines 136 and 144). The statement writes "strips of P(s) from i to o". Lean's `Strip (P.data s) i o` has input i and output o, and the record of `mixed-regularity--selected-end-jets` notes that the manuscript writes it o → i. "between the chords i and o (Lean's Strip (P.data s) i o)" avoids the ambiguity.

12. **N — compatibility between centres.** The assumptions sentence "No compatibility between the charts of two different centres is asserted: …" is accurate, and nothing is hidden by it (see C). A sentence saying why none is needed would help later readers: "None is needed by the consumer interfaces: every quotient chart is a homeomorphism onto an open subset of the same native quotient, so the charts of two centres are topologically compatible, and the boundary interface (ChartedSpace (EuclideanHalfSpace 1) in JainFirst/NativeInterface/V2/Boundary.lean) and the collar interface (NativeEndGluingAcceptance in JainFirst/NativeInterface/V2/Gluing.lean) ask for no smooth compatibility."

13. **N — inputs used only through another input, and inputs used without an arrow.**
    - `mixed-regularity--arbitrary-zero-recovery` and `mixed-regularity--recovered-zero-energy` enter only through `exists_nativeStrip_of_selectedZero` of `mixed-regularity--smooth-completed-translation` (finding 1). They are its real content, and keeping the existing arrows is reasonable.
    - The proof also uses directly the fields of `selectedSection` (`mixed-regularity--selected-physical-section`), `selectedOrbit` (`mixed-regularity--represented-translation-jet`) and `continuous_nativeShiftMaps` (`mixed-regularity--actual-shift-lift`). All three are prerequisites through the listed inputs, and the first two are selected witnesses. This is the same convention as the proved sibling actions `--selected-represented-quotient` and `--smooth-completed-translation`.
    - No change required.

14. **N — smaller wording points in the evidence.**
    - "isOpenEmbedding_representedZeroQuotient (with isOpenEmbedding_representedSlicedZeroLift) composed with H": the first theorem already contains the composition with H and the inclusion of O, so "applied to H" is exact.
    - "exists_realized_stripChart_retaining_slice — the assembly of JainFirst/Native/StripQuotientChartAssembly.lean with the supplied slice kept in the conclusion": it is a copy of the proof of `exists_realized_stripChart_of_open_embedding` whose conclusion also records the slice (`HEq C.slice slice`); it does not call that theorem.

15. **N — inputs of the new base action.** `--base-completed-sections`, `--base-stage` and `--selected-weight` are a fair lower bound for a route that is not chosen yet. The base route on `main` (`NativeBaseStageQuotientFredholm.lean`, another lane) also needs end jets of the base chords at a rate above δ (`AmbientEndJets` for P(∅)), and `mixed-regularity--selected-end-jets` claims nothing at the base. The action stays Open, so this hides nothing; when a route is chosen, its inputs must be completed.

16. **N — lane metadata.** `implementation-source-map.json`, `referee-verdict.json` and `PAUSED_CHECKPOINT.json` still pin the paused hashes of files 4–7, as the repair report says, so `audit/run_audit.py` would fail. They are not part of the record; re-pin them or mark them superseded before publishing the lane folder.

17. **N — what the record says about the other lane's Lean is accurate.** I did not referee these files.
    - The evidence of the restated action describes `NativeSelectedStageQuotientCoverage.lean` and `NativeSelectedStageObservedOverlap.lean` correctly and does not count them: an observed chart with finite-dimensional model at every proper-stage quotient point, under `RetainedRegular`, and smooth transitions between any two observed charts.
    - The base evidence describes `NativeBaseStageQuotientFredholm.lean` correctly: a Fredholm completed physical section with certified tails for every base strip below the base model cap, and an observed chart around every base quotient point from the onto-ness of every certified section and the end jets of the base chords. Its chart is the observed chart of `NativeSelectedStageTransitionData.lean`.
    - `NativeBaseStageQuotientFredholm.lean` is now also in the history of the local `main` (commit 4f4c1dc), not only on `origin/main`.

### Answers to the questions

#### A. Lean statements

All eight modules set `autoImplicit false`. Each of the twelve public heads says what its docstring and the record say.

- `exists_regionalShiftCurves`: one ambient open neighbourhood of 0 inside the region. At every zero b in it there is a curve with g 0 = b, C∞ at 0, eventually in the region, zero, and with `physical (g a) = shift a (physical b)`.
- `isOpenEmbedding_representedSlicedZeroLift`: the identity lift of the zeros in N on the slice into the carrier B is an open embedding with image exactly the part of B over N. The `let` only names that lift.
- `isOpenEmbedding_representedZeroQuotient`: the same, followed by H and the inclusion of the open set O.
- `SmoothRegionalPhaseFixing` / `exists_smoothRegionalPhaseFixing`: an open neighbourhood of 0 in the kernel of the linearization and a time function, C∞ on it and zero at 0, with valid action pairs and phase zero. It is constructed from a derivative of the action curve on which the slice is 1.
- `exists_sliced_regularZeroCoordinates`: from a realized chart with 0 in the region and a zero at 0, the kernel of the sliced derivative is finite dimensional and the sliced zeros have `RegularZeroCoordinates`. These are an open partial homeomorphism onto an open subset of that kernel, with source over an open neighbourhood of 0 in the region and a smooth inverse whose derivative at 0 is the inclusion.
- `exists_realized_stripChart_retaining_slice`: the inputs are a realized section chart, a slice, representatives with the chart maps, an open embedding into the quotient, an orbit vector at every zero (jet, slice nonzero, kernel) and Fredholm onto derivatives at every zero. The output is a realized chart with the same section chart, the same slice (`HEq`) and the class of the centre in its target. The hypotheses are inputs of an assembly lemma, and the closing theorem discharges all of them.
- `exists_selectedStage_nearbyShiftOrbits`: for the retained section, any `ActualPhase` Q and onto-ness at the centre, an action T with phase fixing for Q's slice and one open N ⊆ Q.window of 0 on which every zero has the orbit vector of `StripChart.Realized`.
- `SelectedNativeQuotientChartAt`, `selectedSection_nativeQuotientChart`, `selectedMember_nativeQuotientCharts`, `selectedMember_nativeQuotientCoverage`: as in the restated statement (1)–(6) and the coverage sentence.

The usual ways a statement is weaker than it reads are absent:
- **No hypothesis contains a conclusion.** The hypotheses of the closing theorems are the member P, a `StageWeight` δ, and either `AllStripsRegular` or, for the one-centre theorem, s ≠ ∅, a nonstationary strip u and onto-ness at u (finding 3). Under `AllStripsRegular`, every stage s ≠ ∅, chord pair and quotient point or nonstationary strip is bound in the conclusion.
- **No hidden choice of data.** The implicit arguments (axes, εL, F, aL, δ, stage, chords) are determined by P, hw and u. The section variables are the graph data. The two local instances (`Fact (1 ≤ 4)`, `IsManifold … ∞`) are propositions.
- **The `let`s say what they seem to.** In `SelectedNativeQuotientChartAt` they only name `selectedSection`, the sliced section and the sliced derivative. Lean shows the last one as a non-dependent `have`, which is still that value. My check inlines all three and matches by definitional equality.
- **The `HEq` is an equality.** `HEq c.slice Q.slice` compares two functionals whose types are equal by the clause `c.toStripSectionChart = C.chart.restrict N` (same planes).
- **The existential witnesses are constrained.** The section chart of c is literally the restriction of the retained chart. Q is an `ActualPhase` normalized on `selectedOrbit`. N is open, contains 0 and lies in the region.
- **The quotient chart cannot be trivial.** `StripChart.Realized` fixes its source to all zeros in N on the slice and makes it a homeomorphism onto an open subset of the native quotient. My check proves that it sends the zero 0 to the class of u.

Nothing the record calls constructed is assumed. The two added options are discussed in finding 9.

#### B. Record text against Lean

The restated statement agrees clause by clause with the Lean:
- The coverage sentence is `selectedMember_nativeQuotientCoverage`.
- (1) is `c.toStripSectionChart = C.chart.restrict N`; `restrict` changes region and core only (`StripSectionChartRestriction.lean`).
- (2) is the `HEq`.
- (3) is `StripChart.Realized`, including `StripIndexRealization`: slice 1 and kernel on the normalized orbit, full and sliced Fredholm, sliced index = full index − 1.
- (4) is the target clause.
- (5) is `FiniteDimensional` plus `RegularZeroCoordinates`.
- (6) is `SmoothRegionalPhaseFixing`.

Nothing in the statement or the assumptions says more than the Lean; findings 10–12 are wording notes. In the evidence, the sentences of findings 1, 2 and 3 say something different from the Lean or from the records; the rest is accurate.

The theorems the evidence attributes to other actions:
- `exists_selectedStage_representedQuotient` is the content of `--selected-represented-quotient`.
- `selectedSection_smoothLocalTranslation` is the content of `--smooth-completed-translation`.
- `selectedSection_fredholm` is the content of `--selected-fredholm`.
- `memberEndJets_of_stageWeight` is the content of `--selected-end-jets`.
- `exists_mixedStagePhysicalShiftDerivative` is a supporting lemma in a file of `--selected-shift-derivative`, not its statement (finding 2).
- `exists_nativeStrip_of_selectedZero` is in a file of `--smooth-completed-translation` (finding 1).
- `exists_open_regular_neighborhood_of_center`, `SectionRealized.restrict`, `stripIndexRealization_of_normalized_kernel` and `exists_mixedStageCompatibleCoreSpatialRecovery` are library lemmas of tracked, built files not owned by a blueprint action.

#### C. Scope and structure

Restricting to s ≠ ∅ and nonstationary strips is honest. `StripModuli` is the quotient of nonstationary strips, and stationary strips have the separate unsliced clause of `PairRegularityAcceptance`. The phrase of the old statement, "smooth native sliced quotient charts", is used in this blueprint for exactly the `StripChart.Realized` coverage. The proved sibling `varying-vertex-data--native-quotient-coverage` is the theorem `exists_prescribedHeight_family_uniform_realizedStripChart_of_regular` of that form. So the restated action gives what the old one promised at s ≠ ∅, and more. The base stage was part of the old obligation: the old evidence names "the unresolved base-stage consumers", and `gluing-uniqueness--local-fullness` covers "every stage, the base stage ∅ included". Splitting it into a new Open action that all six consumers take is the right way to carry it.

No consumer relies on compatibility between charts of different centres:
- Topological compatibility is automatic, since each quotient chart is a homeomorphism onto an open subset of the same quotient.
- The consumer interfaces are topological. The compactification interface asks for a `ChartedSpace (EuclideanHalfSpace 1)` with no smooth structure, and the collar interface asks for a homeomorphism from an interval onto an open subset of the one-dimensional moduli.
- The one-dimensional charts that `gluing-uniqueness--local-fullness` and the compactification need at a point q come from the chart centred at a representative of q. That is the quotient chart of (3) composed with the regular-zero coordinates of (5), whose model is the kernel of the onto sliced derivative, of dimension full index − 1.
- That consumer keeps a stale cross-reference (finding 8).
- The `collar-coverage--collar-coherence` obligation ("compatible with the original native quotient atlas") stays with that Open action; the restated action supplies the charts.

The new base action is a fair statement of the remaining obligation once finding 5 removes the undefined "built on" clause. It asks for the same coverage clause at P(∅), at a weight δ that includes the consumers' retained weight, with the vertex brane and the empty-stage brane. Finding 6 corrects one assumption sentence and finding 7 adds its witnesses. Its three inputs are a fair lower bound (finding 15), and its evidence is accurate (finding 17).

#### D. Arrows and status

After the edit, the restated action needs `mixed-regularity`, `--arbitrary-zero-recovery`, `--recovered-zero-energy`, `--selected-represented-quotient`, `--smooth-completed-translation`, `--selected-fredholm`, `--selected-end-jets` and `--selected-shift-derivative`. All eight are Formalized.

Every direct use of the proof is covered:
- the hypothesis `AllStripsRegular` (mixed-regularity);
- `ActualPhase` and the represented quotient (selected-represented-quotient);
- the smooth action and the recovered native strips (smooth-completed-translation, built from recovery and energy);
- `selectedSection_fredholm`, `memberEndJets_of_stageWeight` and the shift-derivative lemma (the three added inputs, each used directly).

The three other objects used directly are prerequisites through these inputs (finding 13).

The invariants hold for every action the edit touches. The six consumers are Open and stay Open with one more Open input. The new action is Open with Formalized inputs. The rules of `build.py` hold: a Formalized action has only Formalized inputs, and the witnesses of the restated action agree with those of its new inputs for every role those inputs carry.

#### E. Compiled check

`research/agents/selected_stage_native_quotient_coverage/resume/referee/Check.lean` is a scratch module outside `JainFirst/`. The module system allows it with `leanq.py check`; it is not built or published. It publicly imports the closing module and `StageRegularity.Main.AllStrips`, and imports all seven owners with `import all`. It contains:

1. Enforced `#guard_msgs` / `#print axioms` for the twelve public heads and for the six theorems of the file, each `[propext, Classical.choice, Quot.sound]`. The guards are enforced: in my first draft an elaboration error made one theorem depend on `sorryAx`, and its guard failed the run.
2. `nqref_coverage_explicit`: the coverage with every binder explicit and every name fully qualified, `∃ c : StripChart (P.data stage) i o 4 δ, c.Realized (P.data stage) i o (graphBranes G φ .vertex) (nativeStageBrane stage) ∧ q ∈ c.quotientChart.target`, proved by the lane's theorem.
3. `nqref_pairRegularity_clause`: the same with the chords typed `NativeInterface.Chord (P.data s) G.vertexConstraint (edgeStage s)` and the quotient typed `NativeInterface.StripModuli`, i.e. literally the nonstationary clause of `PairRegularityAcceptance` at P(s).
4. `nqref_chart_explicit`: `SelectedNativeQuotientChartAt` unfolded by hand, with `StripChart.Realized`, `StripIndexRealization` and `SmoothRegionalPhaseFixing` written out as explicit conjunctions and the `let`s inlined, proved from `selectedMember_nativeQuotientCharts`.
5. `nqref_centre`: the realized chart contains the zero 0 in the source of its quotient chart and sends it to the class of u, so the chart is centred at u.
6. `nqref_selected_member` and `nqref_selected_member_order`: the member selected by the closing theorems of `mixed-regularity` (`mixedRegularityAll`, and `mixedRegularityAllOrder` with its weight below the cap) has the coverage at every stage s ≠ ∅. The types compose without adaptation.

Receipt in `research/agents/coordinator/checks/leanq-receipts.jsonl`:
- time `2026-12-06T10:10:56+0100`, mode `check`, agent `nqref`, exit `0`;
- command `lean -j 1 -M8192 -DwarningAsError=true`;
- source sha256 `99b8cfd3fa138e5e53ac75d4fe92c61033faaec13100861ae014d064cdaba5c7`;
- elapsed 43.7 s;
- dependencies: the current artifacts of the seven owners and `AllStrips`, with no missing artifact.

Logs: `Check-r3.log` is the passing run and is empty. `Check-r1.log` and `Check-r2.log` are my two failed drafts (a missing `Fintype` in a local instance, a coercion, two parenthesizations).

#### F. Receipts

For each of the eight modules, the last `build` receipt has:
- exit 0 and `-DwarningAsError=true`;
- the sha256 of the current source;
- published artifact hashes equal to the current `.olean`, `.olean.private` and `.olean.server`;
- direct local dependency artifacts equal to the current ones.

| module | last build | agent | source sha256 (prefix) |
|---|---|---|---|
| `Analysis/RegionalZeroActionCurve` | 2026-12-05T14:58:15+0100 | selected-native-quotient-implementation | `a14f47966494` |
| `Analysis/RepresentedZeroQuotientRestriction` | 2026-12-05T14:53:17+0100 | selected-native-quotient-implementation | `9dc7b800b1af` |
| `Analysis/SmoothRegionalPhaseFixing` | 2026-12-06T09:02:51+0100 | nqc | `d148fdb84797` |
| `Native/StripSlicedZeroCoordinates` | 2026-12-06T09:12:55+0100 | nqc | `6061d3e10b79` |
| `Native/StripQuotientChartRetainedSlice` | 2026-12-05T15:01:24+0100 | selected-native-quotient-implementation | `230f5fd17474` |
| `Pairwise/NativeSelectedStageNearbyShiftOrbit` | 2026-12-06T09:33:49+0100 | nqc | `4fc786ed95a3` |
| `Pairwise/NativeSelectedStageNativeQuotientCoverage` | 2026-12-06T09:48:41+0100 | nqc | `830fcc8d22f5` |
| `Pairwise/NativeSelectedStageNativeQuotientCoverageAudit` | 2026-12-06T09:49:32+0100 | nqc | `b2ca8a91d7e3` |

The six supporting files that the record adds to the action's files are tracked, unchanged against `HEAD`, and have a successful build receipt for their current content. Deeper in the import closure, many modules were built outside the queue and have no current receipt; one example is the interface `NativeInterface/V2/Strips.lean`, whose artifact is newer than its source. This is the general state of the tree, not specific to this lane, and the receipts above bind the direct dependency artifacts that the eight modules were compiled against.
