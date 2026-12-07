# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: collar-coverage--stage-value-uniqueness and collar-coverage--trine-value-uniqueness

Source: `research/agents/weight_actions/collarvalue/referee/REPORT.md`

## Referee report: uniqueness of small-valued sliced zeros for the coherent correction families

**Actions:** `collar-coverage--stage-value-uniqueness` and `collar-coverage--trine-value-uniqueness`
(new, Formalized, inputs of `collar-coverage`, which stays Open), and the three new Open actions for the remaining
obligations of `collar-coverage`.
**Date:** 7 December 2026. **Referee:** `cvuref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it (first report, then its second look at the final
> record texts), with the section rules turned into headings by the coordinator and nothing else changed. Its
> notes and its compiled check are in the lane folder `research/agents/collar_value_uniqueness/referee/` (not
> tracked); the check file is copied next to this report in the lane's working folder. The corrections it
> required are applied in the published records; see the list at the end.

REFEREE REPORT (cvuref), 7 Dec 2026: two proposed actions split from collar-coverage
Sources reviewed: the six untracked modules of JainFirst/Unconditional/CollarValueUniqueness/ (sha256 prefixes:
StageSupport 11495ecc, Stage a5e669cb, StageAudit 4653260e, TrineSupport 61500777, Trine 895a1735, TrineAudit bdda523d),
the published inputs they use, origin/main:blueprint/milestones.json (85a4cf83), the coverage handoff, BRIEF.txt and
PROPOSED_RECORD.txt. HEAD..origin/main only adds unrelated new files (no upstream source of these modules changed).

VERDICTS
- A collar-coverage--stage-value-uniqueness: recording as Formalized is JUSTIFIED (no H finding). Text fixes are L only.
- B collar-coverage--trine-value-uniqueness: recording as Formalized is JUSTIFIED (no H finding), after the M1 text change
  in ASSUMPTIONS B.
- Parent collar-coverage: staying Open is honest; the appended "Still required here" list should become separate Open
  input actions (M2). This does not block A or B.

======================================================================================================================
A. Prerequisite and shape
- Genuine prerequisite. Gluing.stripCover_of_sliceCloseness (JainFirst/Unconditional/Gluing/SliceCoverage.lean:139-157)
  uses huniq at :155 to identify the state delivered by SliceCloseness with the glued zero. That is the handoff's
  "same-inverse absorption into the original ball" step, and the handoff names no other way to reach that
  identification. It is a self-contained statement about the family's own equation, not bookkeeping. Its constants are
  derived (sub-ball fibre Lipschitz bound, value form of the remainder, preglue error decay), not supplied.
- The split into two actions is right. The two families have different records: the ordinary StageCorrectionFamily
  carries rate_pos (StageGluing/Recovery/General.lean:190), while TrineCoherentCorrectionFamily has no sign of the rate
  (TrineCoherentCorrections/Interfaces.lean:271-314). Their carriers, equations, inverses and published inputs also
  differ.
- Same objects as the consumer. The tube, equation, inverse, value reader and slice are the family's own (see B and D,
  pinned by rfl in the check). Nothing here fixes a form the consumer cannot use:
  * the chart form (T-O1/T-O2) and the tube form (Stage.lean:181) are both available;
  * the tube form is stated on the coefficient tube's source, which is the source SliceCloseness needs: a
    SpatialStripTube, whereas the native chart is not one.
- Dependence on the proof `threshold <= R`. The family's objects exist only for R >= threshold, and the reduction needs
  families indexed by every R : ℝ. This is NOT an obstacle: evaluating the retained objects at max R N gives total
  families, and for them the tube form is huniq verbatim, with R0 = N or with any R0. The referee checked this:
  * ordinary: stage_huniq and stage_stripCover (Check.lean:301-357), fed to stripCover_of_sliceCloseness;
  * local S: trine_stripCover_selected (Check.lean:570-627).
- What the consumer still has to do:
  (i) prove the dictionary native FullConverges -> StripBrokenConverges;
  (ii) prove SliceCloseness for exactly these total families: the tube of the retained restored preglue / original
       packet at neck max R N, its restored / offset section, and as slice functionals the retained phase functionals.
       For the ordinary family these must be transported to the tube's source by chartState = literalCoefficientState,
       which is the identity on states;
  (iii) derive hslice from inverse_range (stage Interfaces.lean:150; trine Interfaces.lean:289) after that transport;
  (iv) read the glued map (C R).map (sol R) as the collar's map. For the ordinary family the check proves
       tube.map (chartState B y) = nativeChart.map y (Check.lean:105-108), and nativeStrip_map (General.lean) is rfl;
  (v) assemble with collar-coverage--broken-collar, using the common constants on the finite carrier (T-O3/T-T3).

B. Ordinary family: the objects
- The equation is literally (K.family.preglue b R hR).nativeChart.sectionMap (Stage.lean:97). preglue is the abbrev
  (retainedFrames G φ hw b.left.val b.right.val).restored R _ (General.lean:245-248), so this is the same family's
  retained preglue and nothing is reselected (check rfl pin, Check.lean:119-123).
- Inverse K.family.inverse (:96); correction K.family.correction (:102); slice C.slice b ⟨R,_⟩ (:160). These are the
  family's own fields and its indexing slices.
- Value reader: the native chart has no reader of its own. Its definitions unfold as follows:
  * nativeChart := coefficientSection.chart input output offset (Pairwise/OrdinaryStagePreglueEquation.lean:109-111);
  * chart := (Planes, tube.region, tube.core, tube.map, tube.frame, equation e) (OrdinaryStagePreglueSection.lean:273-281);
  * equation e := tube.spatialOffsetSection … e (:240-242).
  So the reader (K.family.preglue …).coefficientSection.tube.fullBoundedValue (Stage.lean:98-100) is the reader of
  exactly the tube whose spatial offset section the restored equation is.
- Referee pins (Check.lean:79-130), each rfl or a one-line proof:
  * sectionMap = tube.spatialOffsetSection background domain … principal_smooth residual_smooth offset;
  * region = tube.region; map = tube.map; sectionMap 0 = offset;
  * chartState B y = y (proved generically);
  * chartState (W.restored R hR) = literalCoefficientState W ⟨R,hR⟩.
  So "‖value‖ <= ν0" is a statement about y itself.
- StageSupport bridges, all definitional unfoldings: sectionMap_eq_equation :203-206, equation_eq_spatialOffsetSection
  :209-214, mem_region_chartState :197-200, sectionMap_zero :217-218, chartState_retained :300-302.
- import all of OrdinaryStagePreglueEquation/Section (StageSupport.lean:7-8) is needed: nativeChart, chart and
  mixedStageCompatibleCoreSpatialPlanes are not exposed. The referee's first run reproduced this; a public-signature
  defeq fails without it. This is sound (see L8).

C. Ordinary family: the constants
- L and r come from Nonlinear.framedFibreLipschitz at ((W b).axes, (W b).frames.bound, (W b).radius) (Stage.lean:103-107),
  applied through (W b).restored_framed (:140-141). They are uniform in R, and r <= r0 = (W b).radius
  (Nonlinear/Interfaces.lean:194).
- From the family: inverse bound, right-inverse identity and uniqueness (Interfaces.lean:167, 172, 197).
- Error: exists_member_error (StageCoherentCorrections/PairNewton.lean:77-89) bounds every restored preglue of
  b.left.val, b.right.val, at s ≠ ∅ (inl) and at ∅ (inr). Nothing is supplied.
- ν0 = min(r/2, 1/(4AL+1)) (Stage.lean:132) depends only on the member's frame bounds and the family's bound. It is
  fixed before N and before the state.
- N = max(max T1 T2, threshold) (:132) is only a later neck of the same K.
- Every stage, ∅ included: b ranges over AllStageBrokenConfigurations, the sum of proper and base members.
- Common constants need only [Finite B] (Stage.lean:201), or hPacket and hreg via finite_allStageBrokenConfigurations
  (Stage.lean:270; StageGluing/BaseCorrection/Assembly.lean:166). hPacket and hreg are a subset of the hypotheses of
  nonempty_stageCoherentCorrectionFamily (StageCoherentCorrections/Main.lean:116-119).

D. Local-S family: the objects
- The equation is offsetSection (A.branches b).inverse (originalPacket A b ℓ _) (originalOffset A b ℓ _)
  (Trine.lean:187-188), where:
  * offsetSection := Z.tube.spatialOffsetSection (whole background, whole_data.domain, principal, residual)
    (TrineCoherentCorrections/Interfaces.lean:80-89);
  * originalPacket := (A.corrections b ℓ h).tube_data and originalOffset := (A.corrections b ℓ h).offset (:130-138).
  The check pins these by rfl, with the section written out (Check.lean:378-391).
- Inverse: C.right_inverse, whose inverse_eq inverts the centre derivative of the same originalPacket (Interfaces.lean:
  284-287; check pin Check.lean:393-404).
- Correction C.correction; slice twoPhaseSlice (A.branches b).inverse (Csl b) ℓ (:113-116) with inverse_range (:289-290).
  The value reader (originalPacket …).tube.fullBoundedValue belongs to the same tube.
- Lipschitz constant (A.branches b).inverse.whole_data.bound on ball 0 tube.radius at every point: fibreLipschitz_packet
  (TrineSupport.lean:149-175), from exists_trineGluing_uniform_newtonBounds
  (Pairwise/TrineHeightGluingNonlinearNewton.lean:67-102).
- ν0 = 1/(4·C.bound·(K+1)) (Trine.lean:87-88). N makes 2·C.bound·‖offset‖ <= C.radius. Nothing is supplied and nothing
  is reselected.

E. Local-S family: the hypothesis 0 < rate
- It is not derivable from C and A. No field of TrineCoherentCorrectionFamily, nor of the chain
  TrineHeightSourceGluingFiniteFamilyData ⊇ … ⊇ TrineHeightGluingFiniteFamilyData, constrains the sign of rate. The rate
  appears only in upper bounds K·e^{-rate·ℓ} at ℓ >= neck > 0:
  TrineHeightGluingCorrection.lean:80 and :89; Interfaces.lean:301-302; neck_pos at TrineHeightGluingFiniteFamily.lean:125.
  Those bounds only weaken as rate decreases. OriginalLocalPacket (NativeBaseStageOriginalPacket.lean:26-61) does not
  record the sign either; the selector supplies rate > 0 separately (:66-70). This is argued from the field types and
  was not compiled.
- Every published existence theorem of the family has hrate, and also hH and hRound
  (TrineCoherentCorrections/Main.lean:78-87, 98-110, 114-126, 130-144, 166-176, 179-189). So every family produced by
  those theorems satisfies both alternatives.
- The _of_height route is sound. exists_originalOffset_decay (TrineSupport.lean:194-224) applies the published uniform
  decay exists_trineHeight_family_uniform_nonlinearTube_offsets (TrineHeightGluingOffsetUniform.lean:43) to the
  member's own data. It identifies the decaying offset with originalOffset through isOriginalOffset_unique
  (Interfaces.lean:119-121): both are the L⁴ class of the same weighted residual. No extra hypothesis enters.
- The selected-datum corollaries (Trine.lean:348-387, 456-478) take only ε, hε, hπ, F, a, hPacket and the family:
  * hH = F.height a and hRound = F.roundEnds a;
  * finiteness comes from finite_brokenConfigurations_of_originalLocalPacket (TrineCoherentCorrections/Main.lean:153-163);
  * the check's restatements compile (Check.lean:480-518).
- STATEMENT B is precise. ASSUMPTIONS B is not: see M1.

F. The conclusion
- It is exactly the handoff's absorption.
  * Ordinary: ‖y‖ <= 2A‖F(0)‖ (StageSupport norm_le_of_zero_of_value :225-266, with
    Polygon.Close.norm_le_of_zero_mem_range), then <= 2A·K_e·e^{-κR} <= K.family.radius, then correction_unique
    (Stage.lean:138-150).
  * Local S: ‖y‖ <= 2A‖e‖ <= C.radius, then unique_in_range (TrineSupport.lean:101-131, 236-258).
- Non-vacuity is PROVED by the referee: for every tolerance ν > 0, at every large neck the family's own correction
  satisfies all four clauses (region, range, equation, values <= ν). The values are controlled by the uniform
  value-reader bound and the family's correction decay.
  * stage_nonvacuous (Check.lean:257-299) uses exists_uniform_spatialStripTube_value_norm and norm_correction_le.
  * trine_nonvacuous (Check.lean:525-568) assumes 0 < rate and uses exists_trineGluing_uniform_newtonBounds and
    correction_norm.
  So for every ν0 the theorems give, the hypothesis set is nonempty at large necks. At the selected datum without a
  rate hypothesis this was not compiled; it is not needed, since the selector provides rate > 0.
- Also proved: for A the region clause is implied by values below the retained tube radius (stage_region_of_small,
  Check.lean:242-255). The theorem's own ν0 <= r/2 < r <= (W b).radius, so the remark "small values imply it" in
  ASSUMPTIONS A is true.

G. Consumer fit
- For both families the referee fed the per-neck theorems, evaluated at max R N, to stripCover_of_sliceCloseness, with
  hslice and SliceCloseness as hypotheses: Check.lean:343-357 and 599-627.
- The ordinary lane has no "any total families that agree past N" analogue. This is NOT a gap; stage_huniq supplies
  it (L7).
- The local-S "agree" form (Trine.lean:399-478) requires total tubes over memberPlanes A b R for every real R,
  including R < A.neck where no original packet exists. Such tubes are not constructed anywhere, so the max form is
  the usable one (L6).

H. Hypotheses of every closing theorem (all allowed)
- Ordinary. Implicit throughout: G, φ, axes₀, ε, F, aL, P, δ, hw, S, C.
  * exists_valueUniqueness, _slice, _tube: (K) (b).
  * exists_common_valueUniqueness, _slice, _tube: (K) [Finite carrier].
  * the three _of_packet forms: {rate} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K).
- Local S. Implicit throughout: D, δ, rate, A, hδ, Csl.
  * exists_valueUniqueness, exists_sliceValueUniqueness, exists_stripCover_uniqueness: (C) (hrate : 0 < rate) (b).
  * the two _of_height forms: (C) ε hε hπ hH hRound (b).
  * the two _uniform forms: [Finite carrier] (C) (hrate).
  * the two _uniform_of_height forms: [Finite] (C) ε hε hπ hH hRound.
  * the three _of_originalLocalPacket forms: ε hε hπ {rate δ} F a hPacket {A hδ Csl} (C).
- No supplied bound, Lipschitz constant, remainder estimate or uniqueness clause appears in any closing theorem. The
  check's explicit-binder restatements confirm the lists (Check.lean:134-240, 408-518).

I. The proposed records, sentence by sentence
- Titles: both accurate, one statement each. OK.
- STATEMENT A matches T-O1/T-O2/tube and T-O3/_of_packet. OK; naming: L4.
- ASSUMPTIONS A:
  * "Finite graph … only the neck threshold increases": OK.
  * "value reader … identity on jets": OK, pinned.
  * "The tolerance and the neck depend on the member through its retained frame bounds and its preglue error": they
    also depend on the family's inverse bound and radius (L10).
  * "common constants need the carrier to be finite …": OK.
  * "The region clause is kept as a hypothesis although small values imply it": true, proved by the referee.
  * "Nothing is claimed …": OK and honest.
- EVIDENCE A: every named declaration exists with the stated role. The constants are as stated. The abstract step is
  as stated. The consumer sentence is true but can be sharpened (L11).
- needs A: all five are Formalized and used.
  * strip-gluing--stage-coherent-corrections: K and exists_member_error.
  * nonlinear-estimates--proper-stage: framedFibreLipschitz, plus SubBall's fderiv_spatialOffsetSection_zero and
    remainder_spatialOffsetSection.
  * strip-gluing--stage-uniform-frames: RetainedFrames.restored_framed and UniformlyFramed.
  * gluing-uniqueness--stage-phase-slices: C.slice.
  * gluing-smoothness--stage-twisted-equation-continuity: literalCoefficientState and stripPlanesCongr.
  Directly used but not listed: finite_allStageBrokenConfigurations, exists_pos_le_of_finite and exists_ge_of_finite
  (owners: strip-gluing--stage-completed-correction and others). These are ancestors; see L2.
- STATEMENT B: OK (L5 wording).
- ASSUMPTIONS B: see M1. The rest is OK.
- EVIDENCE B: every named declaration exists with the stated role.
- needs B: all three are Formalized and used.
  * strip-gluing--trine-coherent-corrections: C, originalPacket, originalOffset, offsetSection, twoPhaseSlice, and the
    finiteness at the selected datum.
  * gluing-uniqueness--trine-phase-slices: Csl.
  * strip-pregluing--fixed-nonlinear-family: the packet type TrineGluingNonlinearTubeData.
  Directly used but not listed: exists_trineHeight_family_uniform_nonlinearTube_offsets, owned by preglue-error. This
  is the load-bearing decay of the no-rate selected-datum corollary. It is an ancestor; see L2, where adding it is
  recommended.
- Ancestor closures of both needs lists are entirely 'proved' (computed from origin/main).
- Parent sentence: see M2 and L11.

J. Compiled check
- File: research/agents/collar_value_uniqueness/referee/Check.lean (no sorry; strict; warnings are errors).
- Pins: Check.lean:79-130 and 378-404.
- Explicit-binder restatements: :134-240 and :408-518.
- Region redundancy for A: :242-255.
- Non-vacuity: :257-299 and :525-568.
- Total families and huniq verbatim, fed to stripCover_of_sliceCloseness: :301-357 and :570-627.
- #guard_msgs/#print axioms for the 21 closing theorems and stripCover_of_sliceCloseness: :631-721. All report
  [propext, Classical.choice, Quot.sound].
- Exhaustive run_cmd scan (:727-) output:
    CVUREF_SCAN StageSupport+Stage: constants=42 private=12 publicNonInternal=26 guarded=26
    CVUREF_SCAN TrineSupport+Trine: constants=63 private=20 publicNonInternal=34 guarded=43
    CVUREF_OWN 61 referee constants, axioms within [propext, Classical.choice, Quot.sound]
  Every constant of the four modules, private and generated ones included, has only the three axioms. Every public
  non-internal constant is guarded by the authors' audit, and every guarded name exists.
- Receipt: 2026-12-07T17:38:38+0100, mode check, exit 0, 100.6 s, toolchain v4.36.0,
  source_sha256 03b122d1a067fb821128780a64dd45f22de19b102521a4c8c414eae72fb4316e.
- Three earlier failing drafts of the check are kept in referee/run1-3.txt. The causes were a public-signature defeq
  that needed non-exposed bodies, an ambiguous name, and an obtain-timeout in the trine context.

K. Hygiene
- No sorry, axiom, native_decide or unsafe in the six modules (grep).
- git status shows no tracked file modified; the lane is untracked additions only.
- StageAudit guards 26 = all 26 public non-internal declarations, and its run_cmd inventory enforces exhaustiveness.
- TrineAudit has 43 guards: the 34 public non-internal declarations and 9 generated _proof_ constants. It has no
  inventory enforcement (L1). Completeness is confirmed by the referee scan.
- check_receipts.py: "6 modules, all match", exit 0. Strict build receipts, all exit 0, with source hash equal to the
  current file:
  * StageSupport 16:58:52 (47.1 s)
  * Stage 17:00:14 (82.5 s)
  * StageAudit 17:01:51 (33.9 s)
  * TrineSupport 16:47:59 (36.5 s)
  * Trine 16:58:39 (39.3 s)
  * TrineAudit 17:05:05 (25.5 s)

L. Verdict and shape
- Recording A as Formalized: justified.
- Recording B as Formalized: justified once M1 is applied.
- Leaving collar-coverage Open is honest. However, its four current inputs are already all 'proved', so its border is
  already bold, and adding A and B keeps it bold. Meanwhile its real remaining obligations sit only in prose. The rule
  against Remaining lists (AGENTS.md) points to M2.

======================================================================================================================
FINDINGS
H: none.

M1 (ASSUMPTIONS B, rate sentence). "at the original local packet both are derived" is ambiguous, and false if read as
"0 < rate is derived". OriginalLocalPacket does not contain 0 < rate (NativeBaseStageOriginalPacket.lean:26-61). The
corollary uses only the height route (Trine.lean:365-366). Replace the sentence "The record of a coherent family does
not contain … at the original local packet both are derived." with:
  "The record of a coherent family does not contain the positivity of its original rate (the rate of its original finite
  family), without which the offsets need not tend to zero: the general theorems assume either 0 < rate (a hypothesis of
  every existence theorem of the family) or, alternatively, the height-Hamiltonian and round-ends clauses of the datum
  (then the published uniform decay of the original offsets is used and the rate plays no role). At the original local
  packet the latter two clauses are fields of the selected height family and the carrier is finite, so the corollary
  there needs neither the rate condition nor a finiteness hypothesis; the packet itself does not record 0 < rate."

M2 (parent collar-coverage, appended sentence). "Still required here: …" bundles two independent open obligations in a
Remaining list. jain1/AGENTS.md: "Split independent conclusions and obligations into separate nodes; do not bundle
them in Formalized/Remaining lists". The bold-border rule then shows collar-coverage as ready although these
obligations are unmet. Recommended shape: add Open input actions of collar-coverage, for example:
  collar-coverage--native-strip-convergence (Open): "For each required pair Q and each contributing broken pair of its
    complete carrier, every sequence of native strips that converges in the native sense (FullConverges) to the
    broken-strip face has strip representatives converging at strip level (StripBrokenConverges) to the designated pair."
  collar-coverage--stage-slice-closeness (Open): "For every member b of the complete carrier of P (every stage, ∅
    included) and the retained coherent ordinary family, SliceCloseness holds for the coefficient tubes and restored
    equations of its retained restored preglues (evaluated at max(R, N)) with the retained physical phase functionals."
  collar-coverage--trine-slice-closeness (Open): the same for the local trine datum S, the original packets, offset
    sections and the retained local-S phase functionals.
and replace the tail of the appended sentence ("Still required here: … collar-coverage--broken-collar.") with:
  "The remaining inputs are the Open actions collar-coverage--native-strip-convergence,
  collar-coverage--stage-slice-closeness and collar-coverage--trine-slice-closeness; with them and
  collar-coverage--broken-collar this action is the assembly through Gluing.stripCover_of_sliceCloseness."
If the coordinator decides not to split now, this must be a recorded decision, because the bold border will
misrepresent the state.

L1 Guard counts in PROPOSED_RECORD's "Sources" line:
  - StageAudit has 26 guards plus an exhaustive inventory run_cmd, not "27 guards".
  - TrineAudit has 43 guards (34 public + 9 generated _proof_ constants) plus 2 consumer examples, not "44 guards".
  - TrineAudit has no inventory run_cmd, so a future public addition would escape its guards. Optional: add one.
L2 Precision of needs:
  - A uses finite_allStageBrokenConfigurations, exists_pos_le_of_finite and exists_ge_of_finite directly
    (StageGluing/BaseCorrection/Assembly.lean; strip-gluing--stage-completed-correction et al.).
  - B uses exists_trineHeight_family_uniform_nonlinearTube_offsets directly (owner preglue-error).
  - Both are ancestors of the listed needs, and the precedent (strip-gluing--stage-coherent-corrections) does not list
    such ancestors. Recommend adding preglue-error to B's needs, since it carries the no-rate corollary.
L3 Unowned files: SliceValueClose.lean (norm_le_of_zero_mem_range, norm_spatialRemainder_le_value) and
  TrineHeightGluingNonlinearNewton.lean (exists_trineGluing_uniform_newtonBounds) are in no action's files list.
  Suggest listing:
  - SliceValueClose.lean in A and B;
  - TrineHeightGluingNonlinearNewton.lean and TrineHeightGluingOffsetUniform.lean in B.
L4 Naming in A: STATEMENT A calls the family "C"; ASSUMPTIONS A calls it "K" and the slices "C_sl". Use one convention,
  e.g. "the coherent family C (K in the Lean), indexed by S and the slices C_sl".
L5 STATEMENT B: "whose decay rate is positive" -> "with positive original rate (the rate of its original finite family)".
L6 EVIDENCE B: exists_stripCover_uniqueness(_of_originalLocalPacket) presupposes total tubes over memberPlanes A b R for
  every real R, and none are constructed below A.neck. Add: "the per-neck forms evaluated at max(R, N) give huniq
  verbatim without that presupposition."
L7 No ordinary "agree past N" theorem: not a gap; max(R, N) evaluation suffices (referee stage_huniq). No action.
L8 StageSupport's identifications are definitional unfoldings of non-exposed bodies, through import all. This is sound,
  and the published literalCoefficientState_mem_region uses the same method, but it is brittle under refactoring of
  nativeChart/chart. Informational.
L9 B's non-vacuity was checked under 0 < rate only. Informational.
L10 ASSUMPTIONS A: "depend on the member through its retained frame bounds and its preglue error" -> "... and on the
  family's inverse bound and radius".
L11 EVIDENCE A (consumer) and the parent sentence: sharpen "(hypothesis huniq of Gluing.stripCover_of_sliceCloseness
  for the retained families)" / "a consumer extends them to all R or restates the reduction dependently" to:
  "evaluated at max(R, N), the retained tube, restored/offset section, inverse and correction form total families for
  which the tube form is hypothesis huniq of Gluing.stripCover_of_sliceCloseness verbatim (local S: at the selected
  datum, or under a positive original rate)".
L12 Layout: the two new nodes need positions in the compactness-nonlinear panel above collar-coverage (prerequisites
  above results), placed without regenerating the frozen layout.

Receipt line of the referee's own check (research/agents/coordinator/checks/leanq-receipts.jsonl):
  agent cvuref, mode check, source research/agents/collar_value_uniqueness/referee/Check.lean,
  time 2026-12-07T17:38:38+0100, exit_code 0, elapsed 100.6 s,
  source_sha256 03b122d1a067fb821128780a64dd45f22de19b102521a4c8c414eae72fb4316e

### Second look at the final texts
(cvuref, 7 Dec 2026; read research/agents/collar_value_uniqueness/FINAL_RECORDS.txt; no new compiled check)

Port to Consumer.lean
- Consumer.lean is a verbatim port of sections 1c, 1d, 2c and 2d of the referee check: a diff shows whitespace and
  section headings only.
- Receipts: Consumer.lean build 2026-12-07T17:45:07+0100, exit 0, sha aa63f858…; ConsumerAudit.lean build 17:46:21,
  exit 0, sha 50b5193a…. check_receipts.py: 8 modules, all match.
- ConsumerAudit has 20 guards: the 19 declarations plus the local instance, all three-axiom.
- Every Consumer.lean anchor cited in the records is correct: stage_region_of_small :76, stage_nonvacuous :91,
  stageTube :143, stageSec :148, stageQ :154, stageSol :161, stage_huniq :168, stage_stripCover :177,
  trine_nonvacuous :234, trineTube :271, trineSec :275, trineQ :281, trineSol :285, trine_stripCover_selected :292.
  The other anchors I spot-checked also match.
- Note: the whole CollarValueUniqueness/ folder, Consumer.lean and ConsumerAudit.lean included, is still untracked in
  this checkout. They become tracked only when the publication commits them.

1. collar-coverage--stage-value-uniqueness (Formalized): OK. Every sentence is true of the Lean. Optional precision:
  L-a ASSUMPTIONS, last sentence. "... and the dictionary from native full convergence to strip-level broken
      convergence, remain with collar-coverage." ->
      "... are the Open actions collar-coverage--stage-slice-closeness and collar-coverage--native-strip-convergence."
  L-b EVIDENCE, first sentence. "with nativeChart.sectionMap y = 0 and ‖fullBoundedValue y‖ ≤ ν₀" ->
      "with nativeChart.sectionMap y = 0 and ‖tube.fullBoundedValue (literalCoefficientState y)‖ ≤ ν₀". The next
      sentences explain the reader, but y lives in the chart's source.
  L-c "20 (ConsumerAudit.lean) covering every public declaration". This is true by count, but ConsumerAudit has no
      inventory run_cmd: either add one or write "20 (ConsumerAudit.lean, one per public declaration)". The same
      applies to the TrineAudit figure in record B.
  L-d evidence/collar-value-uniqueness-referee.md is cited but does not exist yet. Create it at publication, for
      example from this report.

2. collar-coverage--trine-value-uniqueness (Formalized): OK after M6 and M7.
  M6 EVIDENCE, "the decay of the original offset (the family's norm bound for 0 < rate,
     eventually_defect_le_of_rate …)". This is wrong: eventually_defect_le_of_rate (TrineSupport.lean:261-274) uses
     norm_originalOffset_le, the offset bound of the original finite family A (Interfaces.lean:146-149), not a bound
     of the coherent family C. Replace with:
     "the decay of the original offset (for 0 < rate the original finite family's offset bound
     ‖originalOffset‖ ≤ K e^{−rate·ℓ}, norm_originalOffset_le (JainFirst/Unconditional/TrineCoherentCorrections/Interfaces.lean:146),
     eventually_defect_le_of_rate (…TrineSupport.lean:261); …"
  M7 EVIDENCE, "Such total families exist: the per-neck forms evaluated at max(R, N) (trineTube …) give huniq verbatim
     without that presupposition, and at the selected datum …". This is wrong. The max families live over the shifted
     planes memberPlanes A b (max R N); they are not total families over the member's planes that agree past N, and
     no such families are constructed below A.neck. Also, Consumer.lean proves the max-form huniq only at the selected
     datum. Replace the sentence with:
     "Total tubes over the unshifted planes below A.neck are not constructed; instead, at the selected datum the
     per-neck forms evaluated at max(R, N) give total families over the shifted planes (trineTube …, trineSec …,
     trineQ …, trineSol …) for which huniq holds verbatim, and the reduction accepts them with its two other
     hypotheses left as hypotheses (trine_stripCover_selected (…Consumer.lean:292))."
  L-e ASSUMPTIONS, last sentence. "... the sliced physical closeness and the dictionary from native full convergence
      remain with collar-coverage." -> "... are the Open actions collar-coverage--trine-slice-closeness and
      collar-coverage--native-strip-convergence."

3. collar-coverage--native-strip-convergence (Open): an honest obligation with no hidden conclusion. It is the content
   of hypothesis hdictRead of gluingAtFace_of_stripGluing (M1Reduction.lean:112-151): native convergence (nativeConv,
   CollarAcceptance.lean:61, through FullConverges, Boundary.lean:406) implies ModuliBrokenConverges
   (M1Reduction.lean:52-56).
  L-f STATEMENT precision. ModuliBrokenConverges asks for nonstationary strips w_m whose translation-quotient classes
      ARE the given points, which "is represented by strips" leaves implicit. Replace "is represented by strips that
      converge to the pair at strip level —" with:
      "has, for every m, a nonstationary strip w_m whose class in the native translation quotient is the m-th
      configuration (under the identification of native unary configurations with strips), such that (w_m)
      converges to the pair at strip level —"
  L-g Inputs. Having no inputs is formally acceptable, since the statement uses only published definitions, but it
      would be the first Open root on origin/main, and the statement and its assumptions refer to the designated pair
      fixed by the collars. Recommended input: collar-coverage--broken-collar (Formalized). It fixes the designated
      pairs and keeps the same selected witnesses.
  L-h EVIDENCE. Cite the available identification unaryConfigurationModuliHomeomorph /
      unaryStripRealization_of_actualMarkedData (JainFirst/NativeInterface/V2/UnaryStripRealizationGeometry.lean:75, :89;
      no owning action). Keep "its application to Q is part of this action".

4. collar-coverage--stage-slice-closeness (Open): the shape matches the published SliceCloseness
   (StripBrokenConvergence.lean:75-84) clause by clause, with no hidden conclusion.
  M3 Which slices are meant is ambiguous. For hslice the phase functionals must be those of the slices C, over S,
     that index the coherent family; gluing-uniqueness--stage-phase-slices only gives some choice. Replace "with the
     retained framed restored preglues of b, their literal restored completed equations and the two physical phase
     functionals of the slices:" with:
     "with its weight δ (StageWeight), the retained framed restored preglues of b, their literal restored completed
     equations, and the two physical phase functionals at b of the two-phase slices C of
     gluing-uniqueness--stage-phase-slices over the source identifications S (for every such choice of S and C; the
     consumer uses the one by which the retained coherent family is indexed):"
  Inputs (strip-gluing--stage-uniform-frames, gluing-uniqueness--stage-phase-slices): right. The neck-continuous
  selection of retainedFrames and S are ancestors through the phase-slices action.

5. collar-coverage--trine-slice-closeness (Open): the shape matches SliceCloseness, with no hidden conclusion.
  M4 Same ambiguity. Replace "with the original spliced tubes of b, their original completed offset sections and the
     two physical phase functionals of the slices:" with:
     "with the original packets of b of the original finite family A (their spliced tubes and original completed
     offset sections) and the two physical phase functionals at b of the two-phase slices Csl of
     gluing-uniqueness--trine-phase-slices (for every such choice Csl; the consumer uses the one by which the retained
     coherent family is indexed):"
  M5 EVIDENCE cites the wrong consumer form. "whose uniqueness hypothesis is collar-coverage--trine-value-uniqueness
     (exists_stripCover_uniqueness_of_originalLocalPacket, …Trine.lean)" names the agree-past-N form, which does not
     apply to the max(R, N) families the ASSUMPTIONS name. Replace the parenthesis with
     "(trine_stripCover_selected, JainFirst/Unconditional/CollarValueUniqueness/Consumer.lean:292)".
  Inputs (strip-pregluing--fixed-nonlinear-family, gluing-uniqueness--trine-phase-slices): right. The original finite
  family A with its packets, offsets and source data (TrineHeightGluingSplicedFinite.lean, owned by
  gluing-smoothness--trine-spliced-source-identifications) is an ancestor through the phase-slices action.

6. Sentence appended to collar-coverage: OK, except
  L-i "(local S: at the selected datum, or under a positive original rate)" -> "(local S: at the selected datum,
      trine_stripCover_selected)". The max-form huniq under a positive rate alone is the same one-line argument, but it
      is not compiled. This corrects my own L11 wording.

Summary: no H. Before publication, M3-M7 must be applied. The L items are optional. Records 1 and 6 are OK as they
stand, apart from the L items.

### Corrections applied by the coordinator

- **M1** applied: the assumptions of the local-S action carry the referee's text on the rate (the family's record
  does not contain 0 < rate; the general theorems assume it or the datum clauses; the corollary at the original
  local packet needs neither).
- **M2** applied as recommended: the remaining obligations of `collar-coverage` are three new Open actions,
  `collar-coverage--native-strip-convergence`, `collar-coverage--stage-slice-closeness` and
  `collar-coverage--trine-slice-closeness`, inputs of `collar-coverage`; the sentence appended to `collar-coverage`
  ends with the referee's text. Their records were reviewed in the referee's second look.
- **M3**, **M4**, **M5** applied (second look): the two slice-closeness statements name the phase functionals of
  the two-phase slices by which the coherent family is indexed, for every such choice; the local-S record cites
  `trine_stripCover_selected` as the uniqueness hypothesis on the max(R, N) families.
- **M6**, **M7** applied (second look) in the evidence of the local-S action: the decay for 0 < rate is the
  original finite family's offset bound `norm_originalOffset_le`; total tubes over the unshifted planes are not
  constructed, the max(R, N) families over the shifted planes are, at the selected datum.
- **After the first report, a change of fact.** The referee's non-vacuity and total-family theorems (sections 1c,
  1d, 2c, 2d of its check) were ported verbatim by the coordinator into two new tracked modules, built strictly
  with receipts: `Consumer.lean` (`stage_region_of_small`, `stage_nonvacuous`, the total families `stageTube`,
  `stageSec`, `stageQ`, `stageSol` and `trineTube`, `trineSec`, `trineQ`, `trineSol`, `stage_huniq`,
  `stage_stripCover`, `trine_nonvacuous`, `trine_stripCover_selected`) and `ConsumerAudit.lean` (20 enforced axiom
  guards). The records cite these tracked theorems. In its second look the referee compared the port with its
  check (identical apart from whitespace and headings) and confirmed the receipts and the cited anchors. The lane
  therefore has eight new modules, where the first report counts six.
- **L1**, **L2**, **L3**, **L5**, **L6**, **L10**, **L11** of the first report and the L items of the second look
  are applied (guard counts and their wording; `preglue-error` is an input of the local-S action; the files lists;
  "positive original rate"; the dependence of the constants on the family's inverse bound and radius; the max(R, N)
  wording; the records name the Open actions instead of "remain with collar-coverage"; the value reader is written
  with its transport; the statement of `collar-coverage--native-strip-convergence` says that each strip represents
  the given configuration, its input is `collar-coverage--broken-collar`, and its evidence cites the published
  identification of unary configurations with strips). **L4** was already met by the published wording.
  **L7**–**L9** need no action. **L12**: the five new nodes join the panel of `collar-coverage`; the layout tool
  re-places the existing nodes of that one panel. The panel and the canvas grow, so the panels to its right are
  translated to the right and the three panels below it down, each as a rigid block; no node outside that panel
  moves relative to the other nodes of its own panel.
