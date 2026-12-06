# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cross-block-bubbles--relative-chain-energy-index

Source: `research/agents/weight_actions/cylenergyindex/referee/REPORT.md`

## Referee report: the cylindrical chain energy–index identity and rigid finiteness at the selected members

**Actions:** `cross-block-bubbles--relative-chain-energy-index` (Part 1) and
`cross-block-equation--rigid-finiteness` (Part 2).
**Date:** 6 December 2026. **Referee:** `cbeiref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. The referee cannot write report files; this is the coordinator's transcription of the two
> reports it handed back, in its wording. Its own notes, logs and compiled check are in the lane folder
> `research/agents/cyl_energy_index/referee/` (not tracked). The corrections it required are applied in the
> published records; see the list at the end of each part.

### Part 1 — `cross-block-bubbles--relative-chain-energy-index`

**Verdict: justified after the M changes.** There is no H finding. The Lean says what the record says, has no
hidden hypothesis and fits its consumers; the referee's own strict check compiles. Three record texts needed
changes before publication (M1–M3 below).

#### 1. Statement

- The final theorems are `retainedData_outgoing_relativeChainEnergyIndex`
  (`RetainedMemberEnergyIndex.lean:88-110`, every stage) and `retainedData_incoming_relativeChainEnergyIndex`
  (`:116-138`, hypothesis `he : edge ∉ s`).
- Both conclude `RelativeChainEnergyIndex` (`Interface.lean:119-123`) for an arbitrary selection on
  `retainedData hQ W p s b`, with lower embedding
  `lowerEmbedding G φ edge (P (∅,false)) (contDiff_cylindricalTestProfile WB.H (WB.C+1))` (or `-WB.C-2` for
  incoming), upper embedding `upperEmbedding edge hR s`, and range proofs `lowerEmbedding_range` /
  `upperEmbedding_range`.
- `RelativeChainEnergyIndex` quantifies over every pair of chords of the full type `HamiltonianChord A L₀ L₁`,
  with no finiteness; every `Strip` (stationary strips included; `Nonstationary` is a separate predicate,
  `Floer/StripCore.lean:64-93`); and every `MatchedChain` (`MatchedChain.lean:39-53`: `length+1` levels, stationary
  levels allowed, `matched` gives equal intermediate chords, `output_eq` / `input_eq` give the two exterior
  chords).
- `levelIndex` = `(selection u).reference.linearization.index` (`Interface.lean:97-98`). This is the zero-weight
  reference, which is Fredholm (`UniformSections.lean:91,95`). It is the index the consumers use:
  `indexOneQuotient` (`NativeCylindricalRigidFiniteness.lean:66-73`), `chainIndex_nonpos_of_budget`
  (`TotalIndex.lean:157`), `ProfileBubbleMass` (`Interface.lean:137-140`).
- The weighted form is a correct reading at the retained weight: `levelIndex_eq_weightedIndex` (`Core:92-102`) is
  exactly the certificate field `index_eq_reference` (`UniformSections.lean:79`), for any δ and any certified C in
  the selection's own frame and tube with the same symbol. `AllStripsRegular δ` (`Interface.lean:106-114, 144-146`)
  supplies exactly such a certified, onto C at the retained δ < η. So there the full index is the index of the
  onto weighted derivative.

#### 2. No hidden hypothesis

Complete binder list, compiled as `cbeiref_outgoing_explicit` / `cbeiref_incoming_explicit`:

- V, E with `[Fintype V] [Fintype E] [DecidableEq E]`; G, φ, edge (the graph setup).
- Jref, hRef, upper, hUpper: arbitrary here. Files 3/4 specialize them to `productStructure_compatible` /
  `manuscriptUpper` (`cylindrical-test-curves--fixed-boundary-structures`).
- R, `hR : 0 < R`, `[Fact (R < 1/8)]` (trace).
- a, U, Q, `hQ : EndMembers` (`cylindrical-test-curves--end-perturbations`, `EndPerturbations` at
  `CylindricalEndData/Interfaces.lean:226-231`; retained through aligned-reference-cylinder).
- `W : NativeCylindricalTestWindow hR` (`cylindrical-test-curves`).
- s, p, b, r, η and the selection, all universally quantified; plus `he : edge ∉ s` for incoming.

Nothing restates the conclusion. There is no assumption of class conservation, index budget, grading, regularity
or finiteness. `EndMembers` includes end-chord finiteness (`Interfaces.lean:214`), but only its nondegeneracy
clause is read (`FredholmStatements.lean:66-74`). T1's hypotheses hFactorP, hFactorQ and hTrans (`Core:227-237`)
are all discharged in File 2. File 3's T6 has exactly the hypotheses of the all-strip-regularity closing theorem
(`Selected:117-124` vs `NativeCylindricalSelectedAllStripRegularity.lean:209-218`).

#### 3. Same witnesses

- The same `retainedData` (`Construction.lean:156-158`) is used throughout.
- The factor calibrations apply to `movedLowerEmbedding G φ edge (P (∅,false))` and `remainingEmbedding edge s`
  (`Main:106-107`). These are the factors from which `lowerEmbedding` / `upperEmbedding` are built
  (`BraneAttachmentLower.lean:102-105`, `Upper.lean:52-56`).
- T1's Lagrangian-map proofs differ syntactically from the Contracts terms (`Contracts.lean:46-59`), but they are
  Prop proofs, so the propositions are the same.
- The labels are moved only by `relativeChainEnergyIndex_of_range_eq` (`Core:74-83`), which substitutes four
  proved equalities: hj₀/hj₁ (`Core:248-253`, `CobordismFixedBoundaryCarriers.lean:114, :158`) and
  `lowerEmbedding_range` / `upperEmbedding_range`. The given selection and its operators are unchanged.
- `exists_nativeSections` (`BraneAttachment.lean:143-160`) is eliminated inside the proof and does not occur in the
  statement.
- The general theorem `relativeChainEnergyIndex_of_factors'` (`FactorReductionFinal.lean:99-126`) is used with its
  exact hypotheses: hZero ← `retainedData_hamiltonian_zero` (`Readback.lean:46`); hL₀/hL₁ ←
  `lower/upperEmbedding_isLagrangian`; closedness, nonemptiness and Lagrangian maps from brane attachment; its
  hTrans (chord start points only) is implied by the all-intersection-point transversality (`Core:270`).
- File 3 uses the same S and bStar (`Selected:138-144`).

#### 4. Consumer fit (compiled)

All of the following compile with exit 0:

- `hEI` of `retainedData_outgoing_indexOneQuotient_finite` and `retainedData_incoming_indexOneQuotient_finite`
  (`RigidAligned:169/177, 215/223`) discharged by T2/T3, with hReg, hηr and hEnds left as hypotheses.
- The identity at `S.outSelect s b` and `S.inSelect s hs b`, taken directly from T2/T3.
- Per-stage rigid finiteness from `SelectedStageParameterRegular` plus the identity on the same selection objects,
  with `S.outLimit_le` / `S.inLimit_le` as the margin.
- An end-to-end theorem from T6: one δ, p*, S and b* with regularity, the identity and finite index-one quotients
  at every stage (both profiles).
- `chainIndex_nonpos_of_budget` and `exists_chain_index_nonpos_of_concentration` at a retained member, with hMass
  left as a hypothesis.
- `#print axioms`: `[propext, Classical.choice, Quot.sound]` for T1–T6, the two range/weighted lemmas and all 11
  of the referee's theorems (19 enforced guards).

No artifact was missing.

#### 5. Manuscript

- `eq:fixed-index-energy` (`s2_flows_bridgeless_graphs.tex:816-820`) is the one-level case: `MatchedChain.single`,
  with `single_energy` and `chainIndex_single` (used in `TotalIndex.lean:142`).
- In the cross-block paragraph (`:1238-1248`), "fixed index ⇒ fixed energy" is that one-level case.
- "A Maslov-two bubble would leave an index-zero strip" is the residual chain after a bubble. With budget
  E(c)+2π ≤ E(u), the chain form gives ind(c) ≤ 0 (`chainIndex_nonpos_of_budget`). The chain form is the right
  generalization: the residual may be broken, and stationary levels are allowed.
- The rigid-count use (`:2852`) matches the hEI input of rigid finiteness.

#### 6. Inputs and arrows — direct uses of the four files

- Own files of this action: `relativeChainEnergyIndex_of_factors'`; `movedLower/remaining_existingFactorMaslovArea`;
  the `Lower/RestFactorMaslovArea` definitions.
- actual-brane-attachment: `exists_nativeSections`; `lower/upperEmbedding` with their ranges and Lagrangian
  lemmas; `movedLowerEmbedding` / `remainingEmbedding` with `*_range_isClosed`,
  `remainingEmbedding_range_nonempty` and `*Param_isLagrangian`.
- cylindrical-window--hamiltonian: `retainedData_hamiltonian_zero`.
- aligned-reference-cylinder: `retainedData`.
- label-transversality: `retained_outgoing/incoming_tangent_isCompl` (`Transversality.lean:243, :264`).
- all-strip-fredholm: `retained_seed_endpoints` (`FredholmStatements.lean`, owned only by this action); the
  selection, strip-family and certificate structures and the field `index_eq_reference`
  (`UniformSignedIndex.lean:64`, `UniformSections.lean:68-99`).
- File 3 only, all-strip-regularity: `RetainedSelectionWindows`, `SelectedStageParameterRegular` and the closing
  theorem.
- `cobordismFixedBoundary*Embedding_range` (`CobordismFixedBoundaryCarriers.lean`) is not listed by any action.

Assessment: the four proposed additions are justified as direct uses. There is no cycle: none of them reaches this
action. They were already reachable through all-strip-fredholm, so reachability does not change. Keep
native-labelled-square, trace-maslov and the vertex, stage and compact-stage Maslov actions: they are inputs of
the action's own earlier files, not of the attachment. Drop member-chords-finite (see M3). No missing arrow is
needed for the identity.

#### 7. Record texts

Every sentence was checked against the Lean. Apart from M1–M3 and the L items below, the statement, assumptions
and evidence are accurate.

#### 8. Hygiene

- No sorry, axiom, native_decide, unsafe or implemented_by in the four files.
- `git diff --stat -- JainFirst` is empty, and HEAD..origin/main changes no JainFirst file.
- The audit enforces its checks: ten `#guard_msgs` plus examples, inside a strict build.
- Strict build receipts whose `source_sha256` equals the current file hash, all exit 0, `-DwarningAsError=true`,
  artifacts and direct dependency artifacts current: Core 13:24:10; RetainedMemberEnergyIndex 13:24:37; Selected
  13:19:41 and 13:25:05; Audit 13:22:22 and 13:25:28.

#### Findings

H: none.

**M1** (the statement bundled a second conclusion, against the one-statement node rule). Replace the last sentence
("The full index of a strip is … at every weight for which the selection supplies one.") with: "Here the full
index of a strip is the Fredholm index of the zero-weight reference derivative of that strip in the selection."
Then put in the evidence, after the `levelIndex_eq_weightedIndex` sentence: "By the certificate field
index_eq_reference this is also the index of every certified weighted derivative of the same strip in the same
selection (same frame, tube and symbol) at any weight δ, in particular of the onto derivative at the retained
weight."

**M2** (the assumptions overstated where regularity holds). Replace "(the two selections of each stage carried by
its RetainedSelectionWindows, the ones at which all strips are regular)" with: "(the selections S.outSelect s b
and, when edge ∉ s, S.inSelect s hs b of its RetainedSelectionWindows S, for every b; at b = b*_s they are the
selections at which all strips are regular at the retained weight δ)".

**M3** (arrows inconsistent with the record's own text). Remove `cylindrical-test-curves--member-chords-finite`
from the inputs. Nothing in the four files, nor in `relativeChainEnergyIndex_of_factors'`, uses chord finiteness;
the record itself says so. Rigid-finiteness already has this arrow. In the evidence, replace "at the nondegenerate
endpoints retained_seed_endpoints" with: "at the nondegenerate endpoints retained_seed_endpoints
(JainFirst/Unconditional/CylindricalAlignedMembers/FredholmStatements.lean,
cylindrical-test-curves--all-strip-fredholm; read from hQ : EndMembers)". Do not carry over the old "Update, 5 Dec
(consult 023)" member-chords-finite sentence.

**L1.** The hypothesis list in the evidence is incomplete. Suggested text: "the data of the member (G, φ, edge,
the reference structures, R with 0 < R < 1/8, a, U, Q with hQ : EndMembers, the test window W, s, p, b) and the
selection".

**L2.** Say that File 3 (T5/T6) is a corollary for consumers, specialized to the manuscript structures, and not
used by the proof. If the tooling requires arrows to match imports, add all-strip-regularity (no cycle);
otherwise do not add it.

**L3.** The evidence could also name `movedLowerEmbedding_isLagrangianMap` /
`remainingEmbedding_isLagrangianMap` and the unowned range lemmas.

**L4.** Earlier files of this action import modules that are co-listed under actions not in `needs`, some of them
Open. This predates this lane. It does not affect soundness (the axiom guards show only the three standard
axioms).

#### Arrows question

Keep all-strip-fredholm: it is used directly (`retained_seed_endpoints`, and the selection and certificate
structures in the statement come from its files). Drop member-chords-finite: it is not an input of the proved
statement or its proof; it only matters where a selection is produced, and rigid-finiteness carries it.

#### Receipt of the referee's own check (Part 1)

`research/agents/cyl_energy_index/referee/Check.lean` — `leanq.py check`, agent `cbeiref`, strict,
2026-12-06T13:40:57+0100, exit 0, 33.1 s, source_sha256 `b74fa1ff0773c3b9…`, no missing dependency artifacts. An
earlier attempt at 13:39:52 exited 1 because of a namespace and pattern error in one of the referee's own
theorems; it was fixed. Contents: 11 theorems (the two explicit-binder restatements, the two rigid-finiteness
consumers, the two window theorems, the two per-stage theorems, the end-to-end theorem, budget and concentration)
and 19 enforced axiom guards.

#### Applied by the coordinator (Part 1)

M1, M2, M3 and L1, L2, L3 are applied in the published record. L2: no arrow from all-strip-regularity is added.
L4 is noted and left as it is.

### Part 2 — `cross-block-equation--rigid-finiteness`

**Verdict: justified after the M changes.** Conditional → Formalized is justified, provided
`cross-block-bubbles--relative-chain-energy-index` is recorded Formalized in the same publication. There is no H
finding.

#### 1. Statement

- `indexOneQuotient` (`NativeCylindricalRigidFiniteness.lean:70-73`) = {q ∈ `Floer.StripModuli input output` |
  ∃ u nonstationary, `levelIndex u = 1` ∧ `stripPoint u = q`}. `StripModuli` is the translation quotient of
  nonstationary strips (`StripCore.lean:110`; `StripTopologyCore.lean:31`). There is no energy cutoff and no class
  restriction, and the whole carrier is covered. Between distinct chords every strip is nonstationary, so
  "nonstationary" removes nothing.
- `SelectedStageRigidFinite` (`RetainedMemberSelectedRigidFiniteness.lean:99-118`): for every pair of distinct
  chords of the complete carrier of `retainedData hQ T p s b`: outgoing finiteness with `S.outSelect s b`, at every
  stage; incoming finiteness with `S.inSelect s hs b` when `edge ∉ s` (`s = ∅` included).
- The closing theorem (`:144-173`) adds this at `pStar` / `bStar s` for every s.
- Cross-block pairs are distinct chords, so they are covered.
- The outgoing/incoming split is the project-wide one: all-strip-fredholm, all-strip-regularity,
  member-chords-finite and the earlier Conditional record all use it.
- It is what the manuscript's rigid count needs (`eq:finite-strip-count`,
  `s2_flows_bridgeless_graphs.tex:822-828`, and `:2852-2861`): the whole fixed-end index-one quotient is finite.

#### 2. No hypothesis left; same witnesses

- `selectedStageRigidFinite`: only the data `hQ T S s b` and `hReg : SelectedStageParameterRegular hQ T S s b`
  (`:124-127`).
- The closing theorem has exactly the hypotheses of the all-strip-regularity closing theorem: hU, hEsc, axes/ha,
  ε/hε/hπ, endAllowed, allowed, with openness and nonemptiness (`:145-152`). `hEI` is not a hypothesis.
- The same selection object is used in `hReg.1` (`AllStripsRegular … (S.outSelect s b) δ`,
  `AllStripRegularity.lean:135-141`), in the identity (`:132`) and in the conclusion (`:109`). The incoming side
  uses `S.inSelect s hs b` in the same three places.
- Same member `retainedData hQ T p s b` (`Aligned/Interfaces.lean:111-122`) and the same δ of S.
- `hηr` is `S.outLimit_le s` / `S.inLimit_le s hs` (`AllStripRegularity.lean:87, 95`): the margins of the windows
  that type these very selections.
- Nothing is re-selected: one `obtain` from `select_originalPacket_regularCylindricalMembers_energyIndex`, itself
  one call of the all-strip-regularity closing theorem; S and bStar are passed through (`:167-173`).

#### 3. The index

- `levelIndex` is the index of the zero-weight reference (`Interface.lean:97-98`).
- At the retained δ, `AllStripsRegular` (`Interface.lean:144-146`) supplies a certified onto weighted derivative
  with the same index (`index_eq_reference`, `UniformSections.lean:79`).
- So it is the full Fredholm index one of the record and of the manuscript; the earlier referee accepted the same
  reading (`cylindrical-rigid-referee.md`, item 5 and the manuscript section).

#### 4. Earlier review and machine evidence

- The earlier Conditional verdict (`cylindrical-rigid-referee.md:16`) withheld credit only because it "does not
  instantiate the … simultaneous regular/EI member selection". The new files instantiate it.
- The converse "isolated ⇒ index one" (`:57-77`) is explicitly not status credit and not part of this action.
- The hηr concern (`:40-47`) is answered by `S.out/inLimit_le`.
- The lost manifest (`recovery.md:48-54`) is superseded, for the proof path, by today's strict leanq builds, agent
  `cbei-deps`: Necks 13:18:21, Convergence 13:18:38, Isolation 13:24:08, Concentration 13:24:40, Profiles 13:25:23,
  Finiteness 13:25:51, Aligned 13:26:18. For all seven: exit 0, `-DwarningAsError=true`, source hash equal to the
  current file and to the earlier referee's snapshot table (`:139-149`), own and direct-dependency artifacts
  current.
- ProfilesLiteral, FinitenessLiteral, IsolationAudit and NativeCylindricalRigidAudit have no artifact and no
  receipt today. They are not imported on the proof path (Aligned imports Finiteness only), so their acceptance
  remains historical.
- The new files have builds at 13:34:47 and 13:35:23: strict, source and artifacts current, no
  sorry/axiom/unsafe.
- The dependency scripts built only modules without an artifact (47 in total, `deps.log` and `deps2.log`).
- Of the 3018 JainFirst modules in the closure, 1271 have a strict leanq build receipt binding both the current
  source and the current artifact. All CrossBlock, CylindricalAlignedMembers, NativeCylindricalRigid* and
  NativeCylindricalSelected* modules are among them. The other 1747 are foundational modules built outside leanq
  or rebuilt since their receipt.
- origin/main moved to 3764227 during the review. It only adds five NativeTrinePhysicalPhaseSlices* files from
  another lane. `git diff --stat origin/main -- JainFirst/Pairwise/` shows only those five, absent locally; none
  of the 11 NativeCylindricalRigid* files or AllStripRegularity differs. The three records involved are unchanged.
- Conclusion: the evidence is adequate for the proof as on origin/main, but not for the claim that "the complete
  closure was compiled again" (M2).

#### 5. Compiled check

`CheckRigid.lean` contains: `cbeirig_out_of_def` / `cbeirig_in_of_def` (each half of the definition is literally
the consumer's conclusion type for `S.outSelect s b` / `S.inSelect s hs b`); `cbeirig_closing_out_in` (from the
closing theorem alone, one δ>0, p*, S, b* with regularity and finiteness at every stage, outgoing and incoming);
two examples (a given stage with two given distinct outgoing chords; a given proper stage with two given distinct
incoming chords); enforced axiom guards for the closing theorem, `selectedStageRigidFinite`, both
`retainedData_*_indexOneQuotient_finite` theorems and the referee's three theorems: propext, Classical.choice,
Quot.sound only.

#### 6. Record texts

The statement is unchanged and correct. The appended assumptions sentence is accurate. The appended evidence is
accurate except for M2 and L2; the old evidence sentences in M3 and M4 also need fixing.

#### Findings

H: none.

**M1.** The proposal keeps `conditionalOn`; `blueprint/build.py:488-500` rejects a non-conditional node that
carries it. Delete the `"conditionalOn"` field.

**M2.** Replace "The complete closure of NativeCylindricalRigidAligned was compiled again on 6 Dec by strict local
builds (leanq receipts)" with: "On 6 Dec every module of the closure of NativeCylindricalRigidAligned that had no
local artifact was compiled by strict leanq builds (agent cbei-deps, 13:02–13:26), among them the seven
NativeCylindricalRigid modules on the proof path (Necks, Convergence, Isolation, Concentration, Profiles,
Finiteness, Aligned), with source hashes equal to the reviewed snapshot; the rest of the closure used existing
local artifacts. ProfilesLiteral, FinitenessLiteral, IsolationAudit and NativeCylindricalRigidAudit are not on this
path and were not rebuilt."

**M3.** Existing evidence, inaccurate: Aligned applies `indexOneQuotient_finite_of_window` directly
(`NativeCylindricalRigidAligned.lean:156`, with `frozenBubbleCost_literal` at `:143`). Replace
"indexOneQuotient_finite_of_window and indexOneQuotient_finite_literal_of_window are applied by
retainedData_outgoing_indexOneQuotient_finite" with: "indexOneQuotient_finite_of_window, with the literal
first-bubble cost frozenBubbleCost_literal, is applied by retainedData_outgoing_indexOneQuotient_finite (the
packaged variant indexOneQuotient_finite_literal_of_window is not on this path)".

**M4.** Existing evidence, stale once proved. Replace "The only unfinished incoming analytic actions are the
same-selection relative energy-index identity and all-strip regularity." with: "Until 6 Dec the only unfinished
incoming analytic actions were the same-selection relative energy-index identity and all-strip regularity (see the
update below)."

**L1.** FILES: only the two new modules belong to this action. Adding `RetainedMemberEnergyIndex.lean`,
`RetainedMemberEnergyIndexSelected.lean` and `NativeCylindricalSelectedAllStripRegularity.lean` duplicates input
ownership; optional.

**L2.** "by one call of that theorem" is precisely one call of
`select_originalPacket_regularCylindricalMembers_energyIndex`, itself one call of the all-strip-regularity closing
theorem.

**L3.** Consider fresh strict checks of `NativeCylindricalRigidAudit` (the 28-head audit) and of the two Literal
modules, which now rest on historical receipts only.

**L4.** `blueprint/evidence/cylindrical-chain-energy-index-referee.md` should include this addendum.

Arrows: none to add or remove; all seven inputs will be Formalized. member-chords-finite is used:
`retainedData_*_chords_finite`, `Aligned:205` and `:251`, owned via `CylindricalAlignedMembers/Chords.lean`.

#### Receipt of the referee's own check (Part 2)

`research/agents/cyl_energy_index/referee/CheckRigid.lean` — `leanq check`, agent `cbeiref`, strict,
2026-12-06T13:49:11+0100, exit 0, 36.6 s, source_sha256
`04d60e7f8d3584bd3875f1a4ed42a2948998445581cd3f20a7f2e8ccbda59872`, no missing dependency artifacts. Contents: 3
theorems, 2 examples, 7 enforced axiom guards.

#### Applied by the coordinator (Part 2)

M1: the record tool removes `conditionalOn` when the status leaves Conditional, and the blueprint build accepts
the record. M2, M3, M4, L1, L2 and L4 are applied in the published record. L3: after the review the coordinator
ran strict leanq builds of the four modules off the proof path; the result is stated in the record's evidence
(the referee did not see these builds).
