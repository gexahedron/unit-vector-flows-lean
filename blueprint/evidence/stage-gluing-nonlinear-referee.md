# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: nonlinear-estimates--proper-stage

Source: `research/agents/weight_actions/nonlinear/referee/REPORT.md`

## Statement referee report: `nonlinear-estimates--proper-stage`

Referee agent `sgref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

### Verdict: ACCURATE WITH WORDING

It is honest under the node policy to record `nonlinear-estimates--proper-stage` as Formalized with the frame-class
statement and to split off `strip-gluing--stage-uniform-frames` as a new open action. Four changes are required
before publishing (H1–H4). None of them changes a status or the split.

### The referee's compiled check

- **File:** `research/agents/stage_gluing/referee/sgref_Check.lean` (327 lines).
- **Command:** `leanq check --agent sgref --memory-mb 8192`, strict (`-DwarningAsError=true`).
- **Result:** exit 0. Log `research/agents/stage_gluing/referee/sgref_check.log` contains only `exit 0`. Receipt
  2026-12-05T04:07:10, sha256 `9a0cf5a2e474…cdcd15`. Two earlier attempts failed and were fixed: non-exposed
  `nativeChart` in a public signature, then a private-name guard.

What it proves:

1. **Literal equation and actual derivative.**
   - `sgref_sectionMap_eq`: `B.nativeChart.sectionMap = B.coefficientSection.equation B.offset`, by `rfl`.
   - `sgref_fderiv_eq_spliceDerivative`: `HasFDerivAt B.nativeChart.sectionMap (RightInverse.spliceDerivative B) 0`,
     and `fderiv … 0 = spliceDerivative B`.
   - So the derivative in the estimate is the genuine derivative and the same operator the right inverse inverts.
2. **Newton hypothesis.** `sgref_estimate_is_hquadratic`: `RemainderEstimateAt` gives exactly `hquadratic` of
   `exists_unique_zero_in_slice` (`StripGluingNewton.lean:114-115`), by `h.2`.
3. **Frame class bounds retained data only.** `sgref_uniformlyFramed_iff`: `UniformlyFramed a Λ r₀ B` ↔ axes `= a` ∧
   `r₀ ≤ tube.radius` ∧ `‖mixedStageCompatibleCoreSpatialJetAt G B.auxiliaryAxes core B.transport z‖ ≤ Λ` on the
   closed strip. It is a bound on the true first jet of core and transport only.
4. **Non-vacuity with the error theorem.** `sgref_error_and_estimate`: for every stage (∅ included) and every pair,
   `∃κ>0, ∀u v, ∃K>0, ∀ᶠR, ∃B` with `‖F_B(0)‖ ≤ K e^{-κR}` and `∃ρ>0, ∃Kq≥0, RemainderEstimateAt B ρ Kq`. Here ρ and
   Kq are chosen after R; uniformity in R is exactly what the frame bounds add.
5. **Only the sign of δ is used.** `sgref_framedRemainderEstimate_of_nonneg`: the conclusion of
   `FramedRemainderEstimate` holds for every δ ≥ 0 without `StageWeight`.
6. **Consumer assembly.** `sgref_consumer_assembly`: from `framedRemainderEstimate`, framed restored preglues for all
   large R with a right inverse ‖Q‖ ≤ M of the actual derivative, and an error bound for every B, the literal
   restored equation has a zero in its region for all large R.
7. **Axiom guards** (enforced, `[propext, Classical.choice, Quot.sound]`): `framedRemainderEstimate`,
   `framedFibreLipschitz`, `framedRemainderEstimate_of_fibreLipschitz`, `exists_remainderEstimateAt`,
   `uniformlyFramed_self`, `nonlinearEstimatesProperStage_of_framedExists`, `exists_zero_of_remainderEstimateAt`, and
   the referee's own theorems.

### Q1. Does the Lean match the record, and is it non-vacuous?

**Yes.**

- **Definitions.**
  - `QuadraticRemainderOn` (`Nonlinear/Interfaces.lean:94-98`) is verbatim `hquadratic`.
  - `RemainderEstimateAt` (`Interfaces.lean:109-116`) has two parts: the ball lies in `B.nativeChart.region`, and the
    quadratic estimate holds for `fderiv ℝ B.nativeChart.sectionMap 0`.
  - The equation is `CoefficientSection.equation B.offset` (`OrdinaryStagePreglueEquation.lean:109-111`,
    `OrdinaryStagePreglueSection.lean:240-242`). The offset is the weighted physical residual
    (`OrdinaryStagePreglueEquation.lean:95-99`).
  - The derivative is a genuine `HasFDerivAt` (`OrdinaryStagePreglueSection.lean:249-254`).
- **`UniformlyFramed`** (`Interfaces.lean:122-129`) constrains only retained data. The background equals the true jet
  by `background_eq` (`OrdinaryStagePreglueSection.lean:170-171`). It does not mention the remainder or the
  equation's values, so it does not smuggle in the conclusion.
- **Quantifier order** in `FramedRemainderEstimate` (`Interfaces.lean:163-172`): ∀P δ, StageWeight → ∀ s a Λ r₀ > 0,
  ∃ρ>0 ∃K≥0, ∀ chords u v R B, framed → estimate.
  - ρ = min(r*, r₀)/(2C) and K = 2K₀C (`Estimate/Main.lean:99`, `Lipschitz/Main.lean:72`).
  - r* and K₀ depend on (a, (P.data s).complexStructure, Λ) (`Lipschitz/CompactClass.lean:86-111`).
  - C depends on δ only (`SpatialStripUniformValue.lean:31-33`).
  - Neither depends on the chords, the pair, R or B.
- **`StageWeight` is satisfiable:** `referee_nonvacuous`
  (`research/agents/weight_actions/selected/referee/RefereeCheck.lean:43-52`;
  `blueprint/evidence/weight-actions-selected-referee.md:93-94`).
- **`StageWeight` is used only for 0 ≤ δ:** the argument is unused at `Lipschitz/Main.lean:69` (`_hw`) and only
  `hw.1.le` is used at `Estimate/Main.lean:95`. Check 5 confirms it.
- **Non-vacuity:** `uniformlyFramed_self` (`Main.lean:58-67`), `exists_remainderEstimateAt` (`Main.lean:73-85`), and
  check 4. What is not available today is a class fixed before R that contains restored preglues for all large R;
  that is exactly the new open action.

### Q2. Is the proof structurally sound?

**Yes.**

- **Receipts.** All 17 modules under `StageGluing/{Nonlinear,RightInverse}` have their last build receipt at exit 0,
  strict, with `source_sha256` equal to the current files (checked against `checks/leanq-receipts.jsonl`). A grep
  finds no `sorry`, `axiom` or `native_decide`.
- **The compact class is compact.**
  - `frameClass Λ` (`Lipschitz/Center.lean:52-56`) is closed (`CompactClass.lean:39-65`).
  - It lies in `closedBall Λ × closedBall 1` of finite-dimensional spaces (`:67-78`), hence compact (`:80-82`).
- **Every framed B lands in it** (`Lipschitz/Main.lean:47-63`).
  - The background is the true jet: unit positions and SO(3) matrices.
  - The direction is `coreDirection = fixedRawDirection` at the straightened midpoint (`ParamCoefficients.lean:222`).
  - It is per-dart isometric (`:321-324`) and tangent after transport (`:328-335`, using the transport's base-point
    property).
- **Λ bounds everything the coefficients read.**
  - The principal coefficient reads the value features and the direction L.
  - The zeroth residual reads the value and both derivative slots (`ParamCoefficients.lean:136-151`).
  - ‖L‖ ≤ 1.
  - The core enters only through L (the base point) and the transport only through the background.
  - The identities `principal_eq_param` and `fiberHadamardFactor_zerothResidual_eq_param` (`:279-317`) hold for every
    jet and displacement.
- **The uniform domain is used correctly.**
  - The centres lie in the open domain (`Center.lean:140-184`).
  - The generalized tube lemma gives a neighbourhood of the class (`CompactClass.lean:103-106`).
  - `exists_spatialSplice_fibre_lipschitz_of_compact` then gives one constant on the class times `ball(r/2)`.
- **The actual coefficient maps are bounded,** not parametric copies: they are rewritten to the parametric ones
  (`Lipschitz/Main.lean:83-92`).
- **The sub-ball lemma is a faithful weakening.**
  - `SubBall.lean:98-200` weakens the hypotheses of `norm_spatialRemainder_sub_le`
    (`SpatialStripQuadratic.lean:65-73`).
  - It needs Lipschitz bounds only for z in the open strip, on `ball r` with Cρ < r. The conclusion 2KC is the same.
  - The open-strip restriction is harmless: all identities are a.e. for `volume.restrict openStrip`, via
    `ae_restrict_mem` (`:142-151`).
  - The ball radius r ≤ r₀ ≤ tube radius (`Estimate/Main.lean:101`).

### Q3. Is recording the action as proved honest? (main question)

**Yes.**

1. **The two obligations are independent.**
   - (i) The quadratic estimate, with constants controlled by the C¹ size of centre and frame and by the tube radius.
   - (ii) The existence of restored preglues whose frame bounds are fixed before R.
   - The standard route separates them the same way: the quadratic-estimate constant depends only on a `‖du‖∞` bound,
     and the uniform C¹ bound belongs to the pregluing. The policy requires splitting them.
2. **"A narrower proved implication does not close an unmet geometric construction" is respected.**
   - (ii) is not closed. It becomes an explicit Open node on the path of both the right inverse and the correction.
   - No consumer can close without it.
3. **The statement is unconditional and non-vacuous.** The frame bounds restrict a universally quantified B; they are
   not hypotheses on given data.
4. **The order of choices is kept.** (a, Λ, r₀) come from the frame action, then (ρ, K), then the threshold. This is
   compiled as `nonlinearEstimatesProperStage_of_framedExists` (`Main.lean:89-92`).
5. **The consumer gets what it needs.** The estimate is universal over framed B, so it applies to whichever retained
   family carries the inverse (check 6). The error bound still has to be transferred to that family
   (`RestoredErrorForEvery`), which the consumer owns.
6. **The new node's statement is exactly the missing construction:** `FramedRestoredPreglueExists`
   (`Interfaces.lean:212-219`). Its inputs and consumers are correct.

Remaining gaps:

- **One obligation has no owner:** the base-stage right inverse (H4).
- **"This family is retained" is an acceptable binding,** but the right-inverse route needs the spliced form
  (`SplicedFrameData`, `RightInverse/Frames.lean:55-111`), which the frame statement does not require. This must be
  said (M4).
- **The published `Interfaces.lean` still names the wrong Prop as "the action"** (H1).

### Q4. The other proposed record edits

**(a) Right inverse.**

- The restatement for s ≠ ∅ on the retained framed family is fair.
- Spot-check of the survey's two reasons:
  - The base-stage reason is correct: `AllStripsRegular` covers only s ≠ ∅
    (`StageRegularity/Main/AllStrips.lean:38-43`).
  - The transport mechanism is correct: transports are chosen per R by bare existence
    (`OrdinaryStagePreglueBackground.lean:108-117`, `SphereStripCertifiedTransport.lean:185-194`), and a frame change
    g costs `1 + sup|∂g|`.
  - "No bound holds for every restored preglue" is plausible but not proved.
- Overstated:
  - "the statement that its survey found provable" (CHANGE, REPORT) and "The statement above is the provable form".
    The survey found no obstruction to the ∃B form only.
  - The published Lean shape `UniformRightInverseProperStage` (`RightInverse/Interfaces.lean:162-182`) is the ∃B form,
    not the record statement.
  - The reductions `_of_packages` and `_of_frames` reach the record statement only if the retained family is
    `SplicedFrameData.family`.

**(b) Consumer.**

- The new input arrow to the frame action is correct.
- Problems:
  - The last sentence leaves the base-stage inverse unowned (H4).
  - `RestoredErrorForEvery` is stated only for s ≠ ∅ (`RightInverse/Interfaces.lean:198-208`).
  - That transfer is placed in an evidence note as "a small step of this action" (M5).

**(c) Note on `preglue-error--proper-stage`.** Acceptable in substance; two phrasings need correcting (L3).

**(d) Added input `preglue-error--proper-stage`.** Correct: the `RestoredPreglue` and `CoefficientSection` types live
in its files (`OrdinaryStagePreglueEquation.lean:84-99`, `OrdinaryStagePreglueSection.lean:157-191`).

**(e) Titles, files and checks.**

- All check names and paths resolve.
- Dropping `GraphEndpoint.lean` and `NativeInterface/V2/Gluing.lean` (an unrelated collar interface) is right.
- The action's files list misses the Lipschitz internals (L1).
- The panel `compactness-stage-gluing` exists.

### Required changes

#### H (must)

**H1. Lean docstrings in `Nonlinear/Interfaces.lean`.** It still calls `NonlinearEstimatesProperStage` "the action"
(`:9-16`, `:48-63`, `:55`, `:133`), calls `FramedRemainderEstimate` "N1 (proposed as the provable core…)" (`:159`),
and labels the frame statement "N0" (`:208`). Replace:

- `:133` → "**Composite of `nonlinear-estimates--proper-stage` with `strip-gluing--stage-uniform-frames`**, in the
  consumer's order of choices; it follows from `FramedRestoredPreglueExists` (the open action
  `strip-gluing--stage-uniform-frames`) by `nonlinearEstimatesProperStage_of_framedExists`."
- `:55` → "* `NonlinearEstimatesProperStage`: the composite with the frame action, in the consumer's order of
  choices."
- `:159` → "**Action `nonlinear-estimates--proper-stage`.**"
- `:208` → "**Action `strip-gluing--stage-uniform-frames` (open; not proved here).**"
- Adjust the header paragraph "Hence the action is stated…" to match.

Then rebuild `Interfaces.lean` and its dependants so the receipts match.

**H2. Action assumptions.** Replace "The restored equation, its source and its derivative are those of the retained
RestoredPreglue of preglue-error--proper-stage: … they are bounds on its retained data and assume nothing about the
equation." with:

"The restored equation, its source and its derivative are those of an arbitrary restored preglue (the structure
RestoredPreglue of preglue-error--proper-stage, not only the one that action retains): the source depends on the neck
length and on the transport, the target L⁴ is fixed. The frame bounds restrict this universally quantified restored
preglue; they bound its retained construction data (axes, tube radius, first jet of the straightened preglue core in
its transport) and assume no estimate of the equation."

**H3. Provability claims.**

- CHANGE: replace "corrected to the statement that its survey found provable; it stays Open." with "restated for the
  retained family of strip-gluing--stage-uniform-frames and stages s ≠ ∅; its survey found no obstruction to the form
  with some restored preglue; it stays Open."
- REPORT: replace "now carries the statement found provable by its survey" with "is restated for the retained framed
  family".
- Right-inverse `append_evidence`: replace from "so no bound holds for every restored preglue" through "must be read
  for the retained framed family)." with:

  "so no bound for every restored preglue follows from the inputs (it is expected to fail for transports oscillating
  on the neck; not formalized); and the base stage would need mixed-regularity--base-stage. The survey found no
  obstruction to the form with some restored preglue (Lean shape UniformRightInverseProperStage and companions,
  StageGluing/RightInverse/Interfaces.lean, not proved). That shape is weaker than the statement above, which binds
  the inverse to the retained family of strip-gluing--stage-uniform-frames."
- Then continue: "Proved reductions of that shape: …" (list unchanged), and add "They give the statement above when
  the retained family is the family of SplicedFrameData (Frames.lean)."

**H4. Base stage in the consumer.** Replace "The base stage is closed here only after mixed-regularity--base-stage."
with:

"At the base stage ∅ the Newton step also needs a uniform right inverse, which no node owns:
uniform-right-inverse--proper-stage covers only s ≠ ∅, and an inverse at ∅ would need mixed-regularity--base-stage.
Until it is decided whether this action is required at ∅, it is closable only for stages s ≠ ∅."

Report this to the user as an open decision: restrict the consumer to s ≠ ∅, or add an open base-stage inverse node as
its input.

#### M (should)

**M1. Action evidence.** Replace "which the restored preglues of preglue-error--proper-stage are not: … is false (the
tube radius is arbitrary)" with:

"which the restored preglues of preglue-error--proper-stage are not shown to be: their transport and tube are chosen
separately for each neck length with no bound uniform in it, and a uniform statement over all restored preglues is not
true (the structure admits tubes of arbitrarily small radius; survey argument, not formalized)"

**M2. Lane row.** Replace "so no statement uniform in the neck length holds for them" with "so no bound uniform in
the neck length is retained or derivable for them".

**M3. Frame-action assumptions.**

- Replace "The error bound of preglue-error--proper-stage does not depend on the frame." with "The norm of the centre
  value does not depend on the frame (centreResidual_norm), so the error bound of preglue-error--proper-stage
  transfers to this family; that transfer (Lean shape RestoredErrorForEvery) is not yet formalized and is a step of
  strip-gluing--stage-completed-correction."
- Replace "auxiliary frame (transport, tube, background)" with "auxiliary data (axes, transport, tube, background)".

**M4. Right-inverse assumptions.** After "…the correction are used." add: "If the retained family is not built as the
family of SplicedFrameData (StageGluing/RightInverse/Frames.lean), the comparison of its frames with a spliced frame
(a frame change whose first derivative is bounded by the frame bounds) is part of this action."

Alternative: state the inverse for every restored preglue framed by the frame action's bounds (a, Λ, r₀).

**M5. Consumer.** Replace "(Lean shape RestoredErrorForEvery, StageGluing/RightInverse/Interfaces.lean, not proved; a
small step of this action)" with "(Lean shape RestoredErrorForEvery, StageGluing/RightInverse/Interfaces.lean, stated
for s ≠ ∅, not proved; this transfer is owned by this action)".

Better still, put it in the consumer's assumptions, or make it its own small open node.

**M6. `RightInverse/Interfaces.lean:42-53`.** Add one sentence: "The blueprint record binds the inverse to the
retained family of `strip-gluing--stage-uniform-frames`; the ∃-form here is the survey's shape." Optional if H3 is
applied.

#### L (minor)

- **L1.** Add to the action's files: `Nonlinear/Lipschitz/{ParamCoefficients,Center,CompactClass,Audit}.lean`,
  `Nonlinear/Estimate/Audit.lean`, `Nonlinear/Audit.lean`,
  `Floer/V4/PairExistence/SpatialSpliceCompactQuadratic.lean`.
- **L2.** In the action statement, replace "jet background bounded by Λ on the closed strip" with "jet background
  (the true first jet of the straightened preglue core in the retained transport: time, position, frame matrices and
  their first strip derivatives) bounded by Λ on the closed strip".
- **L3.** In the note on `preglue-error--proper-stage`, replace "the error bound is uniform because the centre frame
  is an isometry, and nothing else about it is uniform in the neck length" with "its error bound does not depend on
  these choices, because the centre frame is an isometry (centreResidual_norm); no other bound uniform in the neck
  length is retained".
- **L4.** Replace "only the sign of δ is used" with "only 0 ≤ δ is used".

### Files written by the referee

`research/agents/stage_gluing/referee/sgref_Check.lean`, `research/agents/stage_gluing/referee/sgref_check.log`.
No git commands that change anything, no `lake build`, and only one Lean process at a time.

---

### Applied by the coordinator (not part of the referee's report)

- H1 and M6: docstrings of `Nonlinear/Interfaces.lean`, `Nonlinear/Audit.lean` and `RightInverse/Interfaces.lean`
  corrected as required; every module of `JainFirst/Unconditional/StageGluing` rebuilt strictly afterwards.
- H2, H3, M1–M5, L1–L4: applied with the referee's wording in the record change.
- H4: the consumer note carries the referee's sentence. The decision it names (restrict the correction to the stages
  s ≠ ∅, or add an open base-stage inverse action as its input) is left to the user and reported to them; no record
  is changed for it.


---

## Survey: nonlinear-estimates--proper-stage

Source: `research/agents/weight_actions/nonlinear/survey_nl/PLAN.md`

## PLAN — `nonlinear-estimates--proper-stage` (survey agent `sgn`, 5 Dec 2026)

Statements (compiled, no proofs): `JainFirst/Unconditional/StageGluing/Nonlinear/Interfaces.lean`.
Records read from `origin/main` (e679e7a).

### 1. Records and scope

* Action (open): "The original selected-stage completed equation satisfies the uniform nonlinear
  remainder estimate on its chosen source ball." Assumptions: actual selected `P`, original positive
  weight, its broken-pair preglue; uniform bounds before the neck parameter. Needs:
  `strip-gluing--stage-preglue` only. Files: `StripGluingNewton.lean`, `Pairwise/GraphEndpoint.lean`.
* Consumer (open): `strip-gluing--stage-completed-correction` ("Construct a zero of the original
  restored-offset completed equation for each required selected-stage preglue"), needs preglue,
  `mixed-regularity`, `strip-compactness`, chord finiteness, `preglue-error--proper-stage`,
  `uniform-right-inverse--proper-stage`, this action. Its Newton step is
  `StripGluing.exists_unique_zero_in_slice` (`StripGluingNewton.lean:99`): hypotheses
  `hDQ : D.comp Q = id`, `‖Q‖ ≤ B`, the quadratic difference estimate
  `‖rem x − rem y‖ ≤ C (‖x‖+‖y‖)‖x−y‖` on `closedBall 0 r`, `4BCr ≤ 1`, `B‖f 0‖ ≤ r/2`, with the
  **same** `D` for `Q` and the remainder. The local-model consumer of the same shape is
  `SpatialStripTube.exists_spatialOffsetSection_zero_in_nativeSlice`
  (`Floer/V4/PairExistence/SpatialStripNewtonCorrection.lean`).
* Stages. `strip-gluing--stage-preglue` and `preglue-error--proper-stage` cover every stage, the base
  stage `∅` included (`exists_allStage_restoredPreglue_error`, `OrdinaryStagePreglueEquation.lean:167`).
  The estimate needs no regularity and no inverse, so it is stated for every stage `s`. The base case
  has the same architecture (`CoefficientSection` with `baseAxes`, transport re-chosen for each `R`
  in `exists_basePreglueCoefficientSection`) and the same difficulty; only package N0a differs
  (C¹ bounds of the vertex product of local preglues instead of the chart preglue). Whether the
  consumer needs `∅`: its `needs` list `mixed-regularity` (stages `s ≠ ∅` only) and not
  `mixed-regularity--base-stage`, so the consumer can in fact only close `s ≠ ∅` (the uniform inverse
  at `∅` needs base regularity). Stating the estimate for all `s` costs only the base part of N0a.

### 2. The exact statement

The equation of a restored preglue `B : RestoredPreglue G φ P u v R δ` is `B.nativeChart.sectionMap :
StripW1p δ B.nativeChart.planes 4 → StripLp 4` (= `CoefficientSection.equation B.offset`), its
derivative at the centre `fderiv ℝ B.nativeChart.sectionMap 0` (= `spatialLinearization` by
`CoefficientSection.equation_hasFDerivAt_zero`). **The source space depends on `R` and on the
retained transport** (moving trace planes of the straightened preglue in the frame `B.transport`);
`F_R` is smooth on the whole tube region (`spatialSection_smooth`), not only at the centre.

Uniformity must come from the retained frame data, because the constant of the generic estimate
`SpatialStripTube.norm_spatialRemainder_sub_le` (`SpatialStripQuadratic.lean:57`) is `2KC` with
(i) `closedBall 0 r ⊆ tube.region`, (ii) `‖tube.fullBoundedValue‖ ≤ C`, (iii) fibre Lipschitz
constants `K` of the principal coefficient and of the Hadamard factor of the zeroth coefficient
along the background. (ii) is uniform over all tubes (`exists_uniform_spatialStripTube_value_norm`,
`SpatialStripUniformValue.lean`). (i) needs a lower bound for the tube radius; (iii) depends on the
first derivatives of the frame matrices and of the straightened preglue, because the zeroth
coefficient `mixedStageCompatibleCoreSpatialZerothResidual` is affine in the jet slots `q.1.2.1,
q.1.2.2` (horizontal derivative of the ambient tube in the rotation direction is
`(∂_v ambient)(δRot · L w)`, linear in `w`). The only constructed restored preglues choose the
transport by `exists_stripProductTransport_certified` (compact subdivision, counts chosen per `R`) and
the radius by the generalized tube lemma, per `R`: no uniform control is retained.

Therefore (all names in `Interfaces.lean`):

* `UniformlyFramed a Λ r₀ B` := `B.auxiliaryAxes = a ∧ r₀ ≤ B.coefficientSection.tube.radius ∧
  ∀ z ∈ closedStrip, ‖B.coefficientSection.background z‖ ≤ Λ` (retained data only).
* `RemainderEstimateAt B ρ K` := `closedBall 0 ρ ⊆ B.nativeChart.region ∧
  QuadraticRemainderOn B.nativeChart.sectionMap (fderiv ℝ B.nativeChart.sectionMap 0) ρ K`.
* **Action** `NonlinearEstimatesProperStage`: `∀ P δ, StageWeight G φ P δ → ∀ s input middle output
  u v, ∃ a Λ r₀ ρ K, 0 < r₀ ∧ 0 < ρ ∧ 0 ≤ K ∧ (∀ᶠ R, ∃ B, UniformlyFramed a Λ r₀ B) ∧
  ∀ R B, UniformlyFramed a Λ r₀ B → RemainderEstimateAt B ρ K`.
  Order of choices: `a, Λ, r₀` (frame), then `ρ, K`, then the eventual threshold, then `R`. Per broken
  pair (the consumer handles the finite family by `eventually_all`); the estimate clause is uniform
  over all pairs (see N1).
* `NonlinearEstimateEveryRestored` (every `RestoredPreglue`) is recorded as **not** the action: the
  structure admits tubes of arbitrarily small radius, so it is not true as stated.

Hypotheses: only `StageWeight G φ P δ` (proved node `mixed-regularity--selected-weight`; only `0 ≤ δ`
is used). `UniformlyFramed` restricts a universally quantified variable; it is not an assumption on
given data. No hypothesis restates the conclusion.

Coordination with `uniform-right-inverse--proper-stage`: the consumer must apply the inverse and the
estimate to the same `B`. The uniform inverse should be stated as `∀ a Λ r₀, ∃ A, ∀ᶠ R, ∀ B,
UniformlyFramed a Λ r₀ B → ∃ Q, (fderiv ℝ B.nativeChart.sectionMap 0).comp Q = id ∧ ‖Q‖ ≤ A`, or
for a narrower class (e.g. left/right frames equal to translates of the `selectedSection` frames of
`u, v`); any narrower class implies `UniformlyFramed`, so N1 applies unchanged. The error bound of
`preglue-error--proper-stage` transfers to every `B` of the same pair and neck: `‖B.nativeChart.sectionMap 0‖`
is the `L⁴` norm of `e^{δ|s|}|∂̄ residual of B.map|` (`CoefficientSection.centreResidual_norm`, valid
for every coefficient section), and `B.map` is determined by `OriginalConstruction`
(`PhysicalPreglue`/`BasePregluePacket.map_formula` fix it on the closed strip). That transfer lemma
(~150 lines) belongs to the consumer.

### 3. Standard proof vs. code base

| Step | Status | Where |
|---|---|---|
| Newton/Picard with quadratic difference estimate | (a) general | `StripGluingNewton.lean:99` `exists_unique_zero_in_slice`; `SpatialStripNewtonCorrection.lean` |
| Quadratic estimate from fibre Lipschitz of coefficients, for any spatial tube | (a) general | `SpatialStripQuadratic.lean:57` `norm_spatialRemainder_sub_le` (needs Lipschitz on the whole tube ball; a sub-ball variant is a ~120-line copy) |
| Remainder of offset equation = remainder of section | (a) trivial | `spatialOffsetSection` def (`SpatialStripOffsetEquation.lean:42`); proof pattern in `SpatialStripNewtonCorrection.lean` |
| Derivative at centre | (a) | `CoefficientSection.equation_hasFDerivAt_zero` (`OrdinaryStagePreglueSection.lean:249`) |
| Uniform Sobolev value bound `W¹,⁴_δ → C⁰`, any planes | (a) general | `SpatialStripTube.exists_uniform_spatialStripTube_value_norm` |
| Lipschitz from compact feature range | (a) general | `exists_spatialSplice_fibre_lipschitz_of_compact` (`SpatialSpliceCompactQuadratic.lean`) |
| Uniform injectivity radius / frame norms over a compact feature set | (a) general | `exists_compact_fiberDerivative_radius` (`CompactFiberDerivative.lean:47`) |
| Coefficient maps as functions of a parameter (the direction `L = fixedRawDirection(base)` of the core) | (b) redo | `MixedStageCompatibleCoreSpatialTube.lean`, `…Coefficients.lean`, `…CoefficientDomain.lean` (private `fixedRawDirection` via `import all`) |
| Uniform coefficient domain and radius for all framed cores | (b) redo | template `exists_mixedStageCompatibleCoreSpatialCoefficientDomain`, `…CompactTube_radius`, `…FiberDerivative_center_injective` |
| Uniform C¹ bounds of the preglue family, neck close to the middle chord | (b) partly exists | height: `exists_weightedPhysicalPreglue` (`OrdinaryStagePreglueResidual.lean:62`: `‖η‖+‖Dη‖ ≤ Ce^{-κR}` on the window, `stripMap m = chordFlowChartTube(η)` on the buffer); base: `exists_trineHeight_family_uniform_fixedChart_weightedResidual`, `eventually_chordFlowPreglue_coordinate_buffer`; translated parts from fixed strips |
| Frame (transport) along the preglue with uniformly bounded derivatives | (c) **nothing** | existing `exists_stripProductTransport_certified` gives no uniform bound; the local model avoids the issue by a chart-spliced tube (`TrineGluingNonlinearTubeData`, `chordSplicedFibreJacobian`), a different architecture from `CoefficientSection` |
| Uniform tube + coefficient section + restored preglue with given frame | (b) redo | templates `exists_mixedStageCompatibleCore_spatialStripTube`, `exists_jetBackground_of_raw_tails`, `exists_coefficientSection_of_jetBackground`, `CoefficientSection.exists_offset_of_ae_norm_bound` |
| Local-model whole estimate | (b) template only | `TrineHeightGluingNonlinearNewton.lean` `exists_trineGluing_uniform_newtonBounds` (same 3-ingredient pattern, class `Packet ℓ`); not an instance: different tube, frames, coefficients |

The stage equation is not an instance or a product of local-model equations: the local models use
the chart-spliced tube with whole coefficients in `(left features, right features, cutoff)`; the stage
restored equation uses one global rotation transport of the straightened preglue.

### 4. Verdict

* **Not closable on the existing retained restored equation.** The restored preglues produced by
  `preglue-error--proper-stage` carry a transport and a tube chosen per `R` by non-quantitative
  compactness; the remainder constant depends on both; no uniform estimate about them is derivable,
  and a statement for every `RestoredPreglue` is not true.
* **Closable completely in the fixed form `NonlinearEstimatesProperStage`** (frame class), with a
  re-chosen transport and tube inside the same `RestoredPreglue` type (same `P`, weight, pair,
  preglue map, physical equation). Whether this re-choice is acceptable under "never a re-chosen
  chart or section" is a coordinator decision. Estimated 3,900–6,200 lines in six packages (four
  agents, two waves). Of these, N0 (existence of framed restored preglues, 2,400–3,900 lines) is
  needed equally by the uniform right inverse and is the risk; N1 (the estimate on the class,
  1,200–1,700 lines) is low risk.
* **Recommendation.** Make N0 its own blueprint node ("Construct uniformly framed restored
  preglues", inputs `strip-gluing--stage-preglue`, `preglue-error--proper-stage`), required by
  `uniform-right-inverse--proper-stage` and by the consumer; restate this action as N1
  (`FramedRemainderEstimate`), which is then closable completely in about two sessions. If the
  coordinator keeps the action as `NonlinearEstimatesProperStage`, it is closable only together
  with N0.
* **Hardest missing piece:** N0b, a rotation transport along the preglue family whose first
  derivatives are bounded uniformly in `R` (no template; the existing certified transport's
  derivative depends on subdivision counts chosen per `R`).

### 5. Packages

All new modules under `JainFirst/Unconditional/StageGluing/Nonlinear/` (N1) and a shared folder for
N0 (to be agreed with the right-inverse lane). Strict builds, audit module per package.

#### N1a — parametric coefficients (600 ± 100 lines), wave 1
Define on `Z* := RoundGraphSpatialJetFeatures E × (Fibre →L[ℝ] (Dart E → Fin 3 → ℝ))` the ambient
`T*((q, L), w) := mixedStageAmbientTube G φ a q.1.1 q.1.2.1 (fun d ↦ q.1.2.2 d *ᵥ L w d)`, its
Gram read, complex read, principal `G*` and zeroth residual `F*` (copies of
`MixedStageCompatibleCoreSpatialCoefficients.lean` with the horizontal derivative restricted to the
feature directions), the open domain `D*` and smoothness on `D*`. Prove: for every core `c` and
transport, `mixedStageCompatibleCoreSpatialPrincipal G φ a c J (q, w) = G* ((q, L_c), w)` and the same
for the residual and its `fiberHadamardFactor`, with `L_c := fixedRawDirection G a c`
(`import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube`); `L_c` is an isometric
embedding per dart with image `base_c^⊥` (`norm_mvfderiv_unitSphere_coe`, tangent orthogonality).
Risk: horizontal-derivative chain rule through the parameter; the private definition.

#### N1b — compact class, uniform domain, Lipschitz (500 ± 100), wave 2 (after N1a)
`K*(a, Λ)` := jets with `‖·‖ ≤ Λ`, time in `[0,1]`, positions unit, matrices in `SO(3)`, `L` per-dart
isometric with `M_d (L_d ℝ²) ⊥ x_d` — compact. Centre injectivity on `K*` (generalize
`mixedStageCompatibleCoreSpatialFiberDerivative_zero/center_injective`), generalized tube lemma →
`r* > 0`, open `U* ⊇ K*`, `U* × ball 0 (2r*) ⊆ D*`; `exists_spatialSplice_fibre_lipschitz_of_compact`
→ `K`. Show `(B.background z, L_B) ∈ K*` for framed `B`, `z ∈ closedStrip` (from `background_eq`,
`StripProductTransport.rotation_base_eq`, `orthogonal`). Output: `FramedFibreLipschitz`.

#### N1c — estimate and assembly (350 ± 50), wave 1 (variant lemma) + wave 2
Sub-ball variant of `norm_spatialRemainder_sub_le` (Lipschitz on `ball 0 r'` with `C ρ < r'`);
region inclusion from `exists_uniform_spatialStripTube_value_norm` and `region_eq_fullBoundedValue_preimage`;
`remainder (e + S) D = remainder S D`; `fderiv ℝ B.nativeChart.sectionMap 0 = spatialLinearization`
(`import all` of `OrdinaryStagePreglueSection`, `…Equation`). Output: `FramedRemainderEstimate`.
Audit with `#print axioms` and an `example` per interface statement.

#### N0a — uniform C¹ bounds of the straightened preglue family (800 ± 200), wave 1
For each stage, pair: `∃ Λ₁, ∀ᶠ R`, the straightened core of the original-construction preglue has
`‖∂(raw ∘ stripMap)‖ ≤ Λ₁` on the closed strip, and `∀ η > 0, ∀ᶠ R`, its values on `|s| ≤ 2` are
`η`-close to the straightened middle chord point. Height: `exists_weightedPhysicalPreglue` +
`chordFlowChartTube` derivative bounds on the fixed chart ball; translated parts from bounded
derivatives of the fixed strips (certified tails `exists_certified_end_C1`, `exists_closedStrip_tail_C1_pi`
+ compactness). Base: `BasePregluePacket.map_formula`, local trine coordinate bounds per vertex.
Risk: base-stage product bookkeeping (`blockMapC`, `vertexDartEquiv`).

#### N0b — uniform transport family (1,600 ± 400) — hardest, wave 1
Per dart: certified transports `T_u, T_v` of the fixed straightened strips (R-independent;
their end matrices are constant because the straightened chord is constant, so the tail formula of
`SphereStripCertifiedTails` collapses). Unit tangent field `g_R ⊥ U_R`: `T_u(s+R,t) A_R f` on
`s ≤ −1`, `T_v(s−R,t) B_R f` on `s ≥ 1` (constant `A_R, B_R` with matching end values), in the neck the
normalized tangent projections blended by a cutoff and normalized (denominators bounded below for
large `R` by N0a's neck closeness and end continuity of `T_u, T_v`). Matrix
`M_R(q) := [U | g | U × g][base | f | base × f]ᵀ` with `f := g_R(midpoint)`: in `SO(3)`, maps `base` to
`U(q)`, smooth on the closed strip, continuous on the compact square (compactified shift), tail
formula of `SphereStripTransport` inherited from `T_u, T_v` (with `A' = A A_R`), certified tails
inherited; first derivatives bounded uniformly in `R`. Output with N0a: `UniformPreglueJets`.
Risks: exact `SphereStripTransport` fields (tail formula on compactified coordinates), smoothness of
normalizations on the closed strip, compactified continuity at both ends; the URI may require the
left/right frames to be translates of the `selectedSection` frames (then use those instead of
certified transports; `selectedSection` exists only for `s ≠ ∅`).

#### N0c — uniform tube, coefficient section, restored preglue (700 ± 150), wave 2 (after N1a, N1b)
Uniform injectivity radius and frame norms on `K*` (`exists_compact_fiberDerivative_radius` for `T*`);
tube with radius `r₀` for every framed core (copy of `exists_mixedStageCompatibleCore_spatialStripTube`
with the uniform radius); bounded background from the jet bound (template
`exists_jetBackground_of_raw_tails`, bounds at both tails from `Λ`); coefficient section on `U*`
(template `exists_coefficientSection_of_jetBackground`); offset in `L⁴` (residual continuous and zero
off `|s| ≤ 1`); `RestoredPreglue` for both constructions. Output: `UniformFramedCoefficientSections`.
Assembly `framedRestoredPreglueExists_of_packages` is compiled.

#### Parallelism
Wave 1: N1a (agent 1), N0a (agent 2), N0b (agent 3), N1c variant lemma (agent 4).
Wave 2: N1b then N1c (agent 1), N0c (agent 4, after N1a/N1b). N0b may need a second session.

#### Compiled now (strict `leanq build`, 5 Dec)
`Interfaces.lean`: all statements above, `framedRestoredPreglueExists_of_packages`,
`nonlinearEstimatesProperStage_of_packages`, `nonlinearEstimatesProperStage_of_allPackages`.
`Audit.lean`: `#print axioms` guards (standard three axioms) for the three assemblies and an
`example` deriving the action from the four package statements with no further hypothesis.

#### Alternative route (not recommended)
Build the stage restored equation on a chart-spliced tube as in the local model
(`TrineGluingNonlinearTubeData`, `trineSpatialGluingWhole*`, `chordSpliced*`), with the component
sections `selectedSection` of `u, v` and `selectedChart` in the neck. Uniformity is then automatic, but
the equation is no longer a `RestoredPreglue` (`CoefficientSection` fixes the global-transport tube),
the error bound would have to be re-attached, and the port of the local splice machinery (dozens of
modules) to the product of spheres is larger than N0.

### 5b. Answers to the brief's specific questions

* Shape taken by the Newton step: the quadratic difference estimate (Lipschitz bound of the remainder
  `N(x) = F(x) − F(0) − DF(0)x` with constant `K(‖x‖+‖y‖)`), on `closedBall 0 r`, `D` = the derivative
  inverted by `Q`. The derivative-variation form `‖DF(x) − DF(0)‖ ≤ K‖x‖` implies it
  (`quadratic_estimate_of_derivative_bound`) but is not needed: the generic spatial estimate proves the
  difference form directly from fibre Lipschitz bounds.
* Differentiability: `F_R` is `C^∞` on the whole (open) tube region (`spatialSection_smooth`), not only
  at the centre; nothing has to be added. The derivative at `0` is `spatialLinearization`.
* Uniformity in `R`: the target `StripLp 4` is fixed; the source `StripW1p δ planes_R 4` is not
  (planes from the straightened preglue and the transport). The coefficient maps depend on the core
  only through `fixedRawDirection` (an isometric embedding onto the tangent plane at the base point)
  and on the jets of the background. The backgrounds of `OrdinaryStagePreglueBackground`,
  `…RawBackground`, `…BaseBackground` are bounded for each `R` but with no bound uniform in `R`
  (transport, tail constants and coefficient domain chosen per `R`); only the centre frame isometry
  (`frame_zero_norm`) is uniform, which is why the error bound is uniform and nothing else is.
  Sobolev multiplication is not needed beyond the uniform `W¹,⁴_δ → C⁰` value bound.
* Local-model whole estimates (`TrineHeightGluingNonlinearNewton.exists_trineGluing_uniform_newtonBounds`,
  `TrineSpatialGluingNonlinearWhole.exists_trineSpatialGluingWholeCoefficientBounds`,
  `TrineSpatialGluingNonlinearBackground`, `TrineGluingWholeCoefficientData`): they assume the
  chart-spliced tube of two fixed component tubes with fixed alignments; the stage equation is neither
  an instance nor a finite product of instances; the estimate must be redone (N1), the existence of a
  uniform frame built (N0).
* Base stage: covered by the statement; same difficulty except N0a (vertex product of local preglues,
  local bounds from `eventually_chordFlowPreglue_coordinate_neck_C1_le_exp` and
  `exists_trineHeight_uniform_gluingTailC1`). The consumer can only use `s ≠ ∅` until
  `mixed-regularity--base-stage` is proved (inverse side).
* Regularity or inverse input: none.

### 6. Records that look wrong or mis-scoped

1. The action needs only `strip-gluing--stage-preglue`, but the restored completed equation it is
   about (`CoefficientSection`, `RestoredPreglue`, `exists_preglueCoefficientSection`,
   `exists_basePreglueCoefficientSection`) lives in the files of `preglue-error--proper-stage`; any
   construction of the equation uses them. Either add that input or make the restored equation its
   own node.
2. The action's `files` (`StripGluingNewton.lean`, `Pairwise/GraphEndpoint.lean`) omit the engine
   that matters (`SpatialStripQuadratic`, `SpatialSpliceCompactQuadratic`, `SpatialStripUniformValue`,
   `SpatialStripNewtonCorrection`); `GraphEndpoint.lean` is unrelated.
3. "uniform … on its chosen source ball" presupposes a family of equations with controlled frames;
   no proved node supplies one. The existence of uniformly framed restored preglues (N0) is a hidden
   obligation shared by this action and the uniform right inverse; it should be explicit.
4. `RestoredPreglue.auxiliaryAxes` is unconstrained data (any axes); the base and height
   constructions use `baseAxes G φ ε` and the member's axes. Harmless for the error bound, but any
   uniform statement must pin it (done in `UniformlyFramed`).
5. The consumer's evidence speaks of the "full physical splice inverse", while the right-inverse
   brief and the error lane use the global-transport restored equation (`CoefficientSection`), not a
   chart-spliced tube as in the local model. The consumer must take inverse and estimate on one and
   the same restored equation; the terminology should be aligned.
6. `exists_allStage_restoredPreglue_error` is existential in `B`; the consumer cannot reuse that `B`
   for the inverse and the estimate. The error bound does transfer to any `B` with the same centre
   (norm independent of the frame); a small transfer lemma is needed by the consumer.


---

## Survey: uniform-right-inverse--proper-stage

Source: `research/agents/weight_actions/nonlinear/survey_uri/PLAN.md`

## Survey and plan: `uniform-right-inverse--proper-stage` (agent `sgu`, 5 Dec 2026)

Base: origin/main `e679e7a`. Compiled files (strict `leanq build`, receipts in `research/agents/coordinator/checks/leanq-receipts.jsonl`):
`JainFirst/Unconditional/StageGluing/RightInverse/{Interfaces,Assembly,Frames,Audit}.lean`.

### 0. Verdict

**Closable in principle along the manuscript's standard route, but not as the record is literally read, and not
reliably within the "handful of 1,000–1,500-line packages, one or two sessions each" budget.**

* As literally read the action is not closable: (i) if "proper-stage" includes the base stage `∅` (as it does for
  `preglue-error--proper-stage`), the `∅` part needs `mixed-regularity--base-stage` (open, itself not provable from
  proved inputs today); (ii) if it is read as "for the restored preglue already retained by
  `preglue-error--proper-stage`" (or for every `RestoredPreglue`), it is not provable: that object retains a rotation
  transport chosen by bare existence with no derivative bound uniform in `R`, and the source norm of the splice
  derivative is frame-dependent (see §2).
* The honest statement — stages `s ≠ ∅`; for each broken pair, `M` before `R`; for every large `R` **some** restored
  preglue of the same literal preglue with a right inverse of norm `≤ M` — is compiled as
  `UniformRightInverseProperStage` (§3). No mathematical obstruction to it was found; the abstract fixed-weight
  splice engine applies as is, and the compiled assembly reduces the action to two package statements.
* The remaining work is about 4,500–7,200 new lines in six packages, two of them new constructions with high risk
  (A1: a spliced rotation transport of the preglue core with uniform C¹ control; C: the readback of the restored
  coefficient in the selected middle chart, including the non-solution window). Realistic: 6 package agents
  (two at a time), 3–4 rounds, plus a joint design with the nonlinear-estimates action, which must be proved for the
  same restored preglue (§6).
* Largest honest sub-results available now: the compiled assembly
  (`uniformRightInverseProperStage_of_frames`: action ⇐ `ModelInversesAll` ∧ frame data with small defects), the
  bridging statement `RestoredErrorForEvery` (package P0, small), and `ModelInversesAll` (package D, moderate risk,
  uses only proved inputs).

### 1. Records and scope

* Action (`git show origin/main:blueprint/milestones.json`): "The full physical selected-stage broken-pair splice
  derivative has a right inverse with norm bounded uniformly for all sufficiently large neck lengths." Needs
  `mixed-regularity`, `strip-gluing--stage-preglue`, `preglue-error--proper-stage`. Sole consumer
  `strip-gluing--stage-completed-correction` ("Construct a zero of the original restored-offset completed equation
  for each required selected-stage preglue"; assumptions: same `P(s)`, original weight, full ends, complete finite
  broken-pair carrier, one common eventual neck threshold). `decisions.json`: keep, required by the consumer only.
* Stages: `s ≠ ∅` (each is a height stage, `heightStage_of_chord`; the full stage with disjoint final supports has
  no chords). Justification: the regularity input `AllStripsRegular` exists only for `s ≠ ∅`; the record does not
  list `mixed-regularity--base-stage`. The base stage is recorded as `BaseStageUniformRightInverse` (not part of the
  action). Whether the consumer needs `∅` is not settled by its record ("required"); the downstream records
  (`collar-coverage--broken-collar`, `gluing-uniqueness`) treat the base stage through the local trine datum `S`,
  which suggests it does not, but if it does, that part depends on `mixed-regularity--base-stage`.
* Member and weight: any member `P` with `hw : StageWeight G φ P δ` and `AllStripsRegular G φ P hw` (the conclusion
  of `mixedRegularityAll`, `StageRegularity/Main/AllStrips.lean:78`). Hypotheses have exactly these proved shapes.
* Uniformity: per broken pair `(u, v)`: `M` and the threshold are chosen before `R`; a finite carrier takes the
  maximum (as `finite_family_threshold`). Uniformity over all pairs of a stage is neither needed nor provable
  (no compactness input; `strip-compactness` is open).
* Newton step of the consumer (`StripGluing.exists_unique_zero_in_slice`, `StripGluingNewton.lean:110`): takes any
  bounded right inverse `Q` of the operator `D` used in the remainder, `D ∘ Q = id`, `‖Q‖ ≤ B`; uniqueness only in
  `range Q`. No complement/orthogonality condition; the limit operators are onto with nontrivial kernel, and the
  engine produces some bounded right inverse. Nothing about kernels is needed.

### 2. The operator

* `spliceDerivative B` (Interfaces.lean) = the derivative at `0` of `B.coefficientSection.equation B.offset`
  (= `B.nativeChart.sectionMap`), i.e. `C.tube.spatialLinearization …` of `CoefficientSection.equation_hasFDerivAt_zero`
  (`OrdinaryStagePreglueSection.lean:249`); compiled check `spliceDerivative_hasFDerivAt` (Assembly.lean).
* Spaces: `StripW1p δ (restoredPlanes B) 4 → StripLp 4`. Target fixed. Source: closed subspace of `L⁴(strip; Fibre³)`
  of raw weighted jets `e^{δ|s|}(ξ, ∂ₛξ, ∂ₜξ)` with traces in the moving planes; the weight is centred at the neck
  centre `s = 0`. The norm is the fixed raw jet norm; the subspace depends on `R` (through the preglue core) and on
  the transport `B.transport`. So it is **not** one Banach pair for all `R`; the statement is about a family.
* Symbol form: `spliceDerivative B = stripJetOperator δ (restoredPlanes B) 4 (spliceCoefficient B)` and the `∂ₛ` slot
  of the symbol is the identity (`spliceDerivative_eq`, `spliceCoefficient_ds`, compiled), from
  `spatialLinearization_eq_centreJetOperator` (`SpatialStripCoefficientWeight.lean:64`).
* **Transport issue.** `RestoredPreglue` (`OrdinaryStagePreglueEquation.lean:84`) retains `transport` and
  `coefficientSection` chosen by `exists_preglueCoefficientSection` (`OrdinaryStagePreglueBackground.lean:108`) from
  `exists_stripProductTransport_certified` (bare existence, `SphereStripCertifiedTransport.lean:185`). For two
  transports `T, T' = T g` of the same core the operators are conjugate, `D_{T'} = g⁻¹ D_T g`, but multiplication by
  `g` on the source costs `1 + sup|∂g|`; nothing bounds `∂g` uniformly in `R`. Hence the action is stated with
  `∃ B` (`UniformRightInverseEveryRestored`, the `∀ B` form, is recorded as not provable). The error bound is
  frame-independent (centre frame is an isometry, `frame_zero_norm`, `centreResidual_norm` at
  `OrdinaryStagePreglueSection.lean:264`), so it holds for every `B` (`RestoredErrorForEvery`, package P0).
* Relation with the retained linearizations `(selectedSection P hw hs u).linearization`: no frame or chart
  comparison between `spliceDerivative B` and them exists. The retained frames are not known to have certified tails
  (`selectedSection` is `Classical.choose` of `MixedStageCompatibleCoreFredholmAt`, which does not record it). The plan
  uses auxiliary certified completed sections of `u`, `v` as exterior models (`SpliceModels`) and transfers
  surjectivity from the retained sections by the proved `frameConjugacy` (`StageRegularity/Frame/ConjugacyCentred.lean:176`).
* Not a product: `P(s)` at a height stage is a whole-graph datum on `Dart E → S²` with boundary conditions coupling
  darts (vertex constraint, stage brane); it is not conjugate to a finite product or a zeroth-order perturbation of
  the local trine operators. The local results (`uniform-right-inverse--prescribed-height`, `TrineHeightGluing*`) do
  not transfer; only their general engine does. The closest same-fibre templates are the first-height
  `RoundGraphRelative*` modules (directional right inverses exist there; no round-graph uniform inverse exists).

### 3. Exact statement (compiled, `Interfaces.lean`)

```lean
def HasRightInverseLE (B : RestoredPreglue G φ P u v R δ) (M : ℝ) : Prop :=
  ∃ Q : StripLp 4 →L[ℝ] StripW1p δ (restoredPlanes B) 4,
    (spliceDerivative B).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ M

def StageUniformRightInverse G φ P δ : Prop :=
  ∀ s, s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ M > 0, ∀ᶠ R in atTop, ∃ B : RestoredPreglue G φ P u v R δ, HasRightInverseLE B M

def UniformRightInverseProperStage G φ : Prop :=            -- the action
  ∀ {a εL F aL} (P : OrdinaryStageFamily G φ a F aL) {δ} (hw : StageWeight G φ P δ),
    AllStripsRegular G φ P hw → StageUniformRightInverse G φ P δ
```

Also compiled: `StageUniformRightInverseWithError` (consumer form: one `B` with error `≤ K e^{-κR}` and inverse
`≤ M`, `κ` before the pair, `K, M` before `R`) and `withError_of_action` (proved: action ∧ `RestoredErrorForEvery`
⇒ consumer form); `RestoredErrorForEvery`; `BaseStageUniformRightInverse`, `UniformRightInverseEveryRestored`
(recorded, not part of the action).

Package statements (compiled): `SpliceModels` (certified completed sections of `u`, `v` + coefficient-domain
inclusions), `modelPlanes`/`modelSymbols` (left: `stripDirectionalSymbol (sectionCoefficient left) (-δ)`; neck:
`stripSmoothWeightSpliceSymbol (constantStripJetSymbol (middlePrincipal …)) δ` on the selected-chart planes
`middleTrace`; right: directional `+δ`), `ModelInverses`, `SplicedComparison` (exactly the hypotheses of the engine),
`ModelInversesAll`, `SplicedComparisonAll`; in `Frames.lean`: `SplicedFrameData` (family of restored preglues
+ comparison maps `toWhole/fromWhole` on the three patches with trace maps, inverses and bounds),
`SplicedFrameData.Defects`.

Proved assemblies (compiled, three-axiom audit in `Audit.lean`):
`uniformRightInverse_of_models` (engine application), `uniformRightInverseProperStage_of_packages`,
`splicedComparison_of_frameData` (cut-offs, package F), `uniformRightInverseProperStage_of_frames`:

```lean
theorem uniformRightInverseProperStage_of_frames (hD : ModelInversesAll G φ)
    (hFrames : ∀ … P {δ}, StageWeight G φ P δ → ∀ s (hs : s ≠ ∅) input middle output u v,
      ∃ (M : SpliceModels G φ P u v δ) (D : SplicedFrameData M hs), D.Defects) :
    UniformRightInverseProperStage G φ
```

### 4. Map of the standard proof to the code base

| Step | Status | Where |
|---|---|---|
| Operator = jet operator of a symbol, `∂ₛ` slot identity | (a) general, done | `spatialLinearization_eq_centreJetOperator`, `spatialCentreJetCoefficient_ae` (`SpatialStripCoefficientWeight.lean:64,46`); `spliceDerivative_eq`, `spliceCoefficient_ds` |
| Approximate inverse from local right inverses + Neumann series, fixed weight `e^{δ|s|}` | (a) general, applied | `exists_uniform_fixedWeight_nativeSplice_rightInverse` (`Native/StripAnalysis/StripFixedWeightAsymptoticSplice.lean:37`), inside: `exists_nativeFiniteFibreSplice_rightInverse`, `exists_weightedRightInverse_of_smoothWeightSpliceSymbol`; applied in `uniformRightInverse_of_models` |
| Cut-off splitting, translation of halves, cut-off commutators | (a) general, applied | `exists_threeStripFibreMaps` (`StripThreePieceFibreMaps.lean:76`), `norm_threeStripSource_cutoff_symbol_defect` (`StripThreePieceDefect.lean:47`), `spatialSpliceFramePatch` (`SpatialSpliceThreeFrames.lean`), `shiftedStripPlanes`; applied in `splicedComparison_of_frameData` |
| Exterior models: right inverses at directional weights `∓δ` | (a) right inverse from Fredholm + onto: `exists_stripDirectional_rightInverse` (`StripDirectionalGauge.lean:304`); (b) directional Fredholm: template `RoundGraphRelativeDirectionalRegularity.lean:60` (same fibre), `TrineSpatialGluingFixedWeight.lean:47`; mixed-stage ingredients `exists_mixedStageCompatibleCoreSpatial_endFrame` (`MixedStageCompatibleCoreSpatialEndFrame.lean:69`), proof pattern `MixedStageCompatibleCoreFredholm.lean:102`, criterion `isFredholm_stripJetOperator_directional_of_variablePrincipal` (`StripDirectionalParametrix.lean:130`), end models at `±δ` from `StageWeight` (`HeightChordAdmissible` part 2); onto from `AllStripsRegular` via `frameConjugacy` | package D |
| Neck model invertible with smooth weight transition | (a) `stationary_smoothWeightSplice_isInvertible` (`StripSmoothWeightSplice.lean:120`); (b) transfer of the `StageWeight` end model (some chart `ψ`, not normalized) to the normalized `selectedChart` by a constant conjugation | package D |
| Glued operator on a frame comparable with the component frames | (c) nothing: `RestoredPreglue`'s transport is arbitrary. Trine built its glued tube by splicing component tubes (`TrineHeightGluingSpliceTube.lean`, general `SpatialChordSpliceTube.lean`), but `RestoredPreglue` requires a rotation transport (`StripProductTransport`) of the preglue core | packages A1, A2 |
| Exterior comparison (glued symbol = aligned translated component symbol) | (b) trine `raw_exterior_conjugacy`, first-height `RoundGraphSpliceExteriorCoefficients.lean`; stage ingredients `mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair` (`Frame/RelativeFrameJetIdentity.lean:57`), explicit coefficient maps (`MixedStageCompatibleCoreSpatialTube.lean`, `…Coefficients.lean`) | package B |
| Middle comparison (glued symbol close to the neck model on `|s| < 7R/16`) | (b) trine `middle_symbol_readback`, `compactSpliceCentreModel`, `eventually_trineHeight_middleStationaryDefect_small`, general `eventually_spatialSplice_modelCommutators_of_finiteDefect` (`TrineSpatialGluingCommutatorModels.lean:67`); stage inputs present: `exists_weightedPhysicalPreglue` (`OrdinaryStagePreglueResidual.lean:62`: chart coordinate `η` with `‖η‖+‖Dη‖ ≤ Ce^{-κR}` on the window and the `chartPreglueJetMap` derivative comparison), `exists_matchingTailC1` (`OrdinaryStagePreglueTails.lean:124`), `exists_round_ball` (`…Tails.lean:57`). Missing: readback of the rotation-frame restored coefficient in the selected chart | package C (hardest) |
| Error bound for the chosen `B` | (a)+small bridge | `exists_heightStage_restoredPreglue_error` (`OrdinaryStagePreglueError.lean:145`), `centreResidual_norm` → `RestoredErrorForEvery` (package P0) |

The local-model gluing engines named in the brief: `StripGluingNewton.lean` is general (any Banach spaces);
`StripGluingPreglue.lean` is coordinate-level pregluing (general, unused here); `NativeInterface/V2/Gluing.lean` is a
collar-acceptance interface unrelated to the splice inverse; in `TrineSpatialGluing*`/`TrineHeightGluing*` (158 files,
~7,500 trine-specific lines behind `TrineHeightGluingInverse`) the general parts are the `Native/StripAnalysis/*` and
`Floer/V4/PairExistence/{SpatialSplice*,SpatialChordSplice*,CompactSplice*}` modules (~4,000 lines) and
`eventually_spatialSplice_modelCommutators_of_finiteDefect`; everything typed `TrineProduct`/`TrineArcFibre` must be
redone for `Dart E → S²`.

### 5. Packages

Sizes are new Lean lines. "Hyp" = statements a package may assume (proved nodes or compiled package statements).

* **P0 — `RestoredErrorForEvery`** (Interfaces.lean). 150–300, low risk. Uniqueness of the literal preglue map
  (`PhysicalPreglue` fixes `stripMap m` on the closed strip; density of `stripParameter` image), `equation_zero`,
  `offset_ae`, `centreResidual_norm` (any axes, any transport), then `exists_heightStage_restoredPreglue_error`.
  Template `OrdinaryStagePreglueError.lean`. Independent.
* **D — `ModelInversesAll`** (Interfaces.lean). 900–1,300, medium risk. (i) directional Fredholm at `∓δ` for a
  completed section with certified frame: copy the end-frame part of `MixedStageCompatibleCoreFredholm.lean:102–260`
  with `isFredholm_stripJetOperator_directional_of_variablePrincipal`; end models at `±δ` from `StageWeight` part 2
  (decay in that chart via `StripGluing.exists_exp_end_bound_changeChart`); (ii) onto at weight `δ` from
  `AllStripsRegular` by `frameConjugacy` with `S₀ = M.left.tube`, `b = 0` (uses `left_domain`); (iii)
  `exists_stripDirectional_rightInverse`; (iv) neck: invertibility of `stripConstantPrincipal (middlePrincipal) δ`
  on `middleTrace` from `StageWeight` part 2 by a constant linear conjugation between the two charts at the chord
  start (needs "chart `IsImage` onto a linear plane ⇒ its derivative maps the brane tangent plane onto it"), then
  `stationary_smoothWeightSplice_isInvertible`. Templates `RoundGraphRelativeDirectionalRegularity.lean`,
  `TrineHeightGluingLocalModels.lean`, `TrineHeightGluingStationary.lean`. Independent.
* **A1 — spliced rotation transport.** 1,000–1,500, high risk. For certified completed sections `C_u, C_v` (frames
  `T_u, T_v`) and the literal preglue `m_R` (`eventually_selectedPhysicalPreglue`), construct for `R ≥ R₁` a
  `StripProductTransport T_R` of `(FullPhysicalPreglue.core G hm).straightened a` with: `T_R(z) = T_u(z+R)·K_R` on
  `s ≤ -R/16` and `T_v(z-R)·K'_R` on `s ≥ R/16` (`K_R, K'_R ∈ SO(3)^D` constant, carrying the base point
  `m_R(mid)` to the base points of `u`, `v`; base points are the straightened maps at the square midpoint,
  `fixedRawDirection`); on the neck `L(z)·Exp(β(s)θ(z))` with `L(z) = spherePairRotationMatrix(q_u(z+R), q_R(z))·
  T_u(z+R)K_R`, `θ` the stabilizer angle to the right candidate (the end limits of certified transports are
  constant by `tailFormula`, so `θ` is a small perturbation of a constant); uniform `C¹` bound; certified tails
  (translated tail formulas). Templates `StripSphereTransport.lean`, `SphereStripCertifiedTransport.lean`,
  `StripProductTransport.lean`. Export `T_R` as a definition (not bare existence) so that A2–C can refer to it.
* **A2 — spliced restored preglue and frame data.** 800–1,200, medium-high risk. Hyp: A1. Background
  (`exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails` with A1's certification, or by hand from the
  components' backgrounds), `exists_coefficientSection_of_jetBackground`, offset (`exists_offset_of_ae_norm_bound`),
  the `RestoredPreglue` with `OriginalConstruction.height`; `SplicedFrameData`: exterior `toWhole` = the constant
  alignment `e_R = ι_u⁻¹ K_R ι_R ∈ O(2)^D` (planes map exactly because `m_R = u(·+R)` and frames agree up to `e_R`),
  middle `toWhole` = restored frame⁻¹ ∘ (selected chart derivative)⁻¹ ∘ fixed chart-to-model identification
  (planes exact by `ChartAt.lower_image/upper_image`), with uniform bounds. For the consumer it must also give a
  tube radius and background bounds uniform in `R` (needed by the nonlinear estimate, §6).
* **B — exterior defects.** 500–900, medium risk. Hyp: A2's definitions. On patches 0 and 2 the coefficient of the
  restored preglue equals the `e_R`-conjugate of the model section's coefficient at the translated point. Route:
  formula covariance of `mixedStageCompatibleCoreSpatial{Direction,Ambient,Read,Principal,ZerothResidual}` under
  `T ↦ T K` with the matching base change of `fixedRawDirection` (the ambient tubes agree identically, so the
  Gram-left-inverse readout and the first jets are conjugate by `e_R` exactly); then the weight-transition term is
  small (the weight-transition estimate `eventually_actualExteriorSpliceWeight_small` is `private` in
  `TrineSpatialGluingCommutatorModels.lean:42`; copy it or use `import all`). Template `RoundGraphSpliceExteriorCoefficients.lean`,
  `TrineSpatialGluingCommutatorActual.lean`.
* **C — middle defect (hardest).** 1,200–2,000, high risk. Hyp: A2's definitions. On `|s| < 7R/16`: the restored
  rotation-frame coefficient, conjugated by the middle comparison map, is within `ε` of the constant neck model with
  the smooth weight transition. Needs the readback of the restored coefficient in the selected chart: in the chart the
  equation is `∂ₛη + J(η)∂ₜη` (`exists_round_ball`: pulled structure is round on a ball; `chartPreglueJetMap`); the
  coefficient at the preglue differs from the chart linearization by terms vanishing with the residual; on
  `1 ≤ |s| < 7R/16` the preglue is a translated strip (exact intertwining, a localized
  `shiftedPairFirstJet_intertwines`, `SpatialTubeHamiltonianIntertwining.lean:58`, whose hypotheses are stated on
  the whole strip but used only near `z`), on `|s| ≤ 1` a quantitative estimate by the `C¹` size of `η`
  (`exists_weightedPhysicalPreglue`); then decay in the chart (`exists_matchingTailC1`). Templates
  `CompactSpliceCentreModel.lean`, `CompactChordSpliceCentreComparison.lean`, `TrineSpatialGluingStationary*`,
  `TrineSpatialGluingCommutatorReadback.lean`, `TrineHeightGluingCompactNeck.lean`.
* **E/F — assembly.** Done (compiled): `splicedComparison_of_frameData`, `uniformRightInverse_of_models`,
  `uniformRightInverseProperStage_of_frames`, `withError_of_action`.

Parallelism (two Lean agents at a time on this machine): round 1 `D` ∥ `A1`; `P0` with either (small);
round 2 `A2` (after A1's definition is fixed) ∥ (end of D); round 3 `B` ∥ `C` (both need A2's definitions, not its
proofs, so they can start once A2's `def`s compile). Coordinator: `uniformRightInverseProperStage_of_frames` +
`withError_of_action`, audit, referee.

### 6. Coordination with `nonlinear-estimates--proper-stage` (must be decided by the coordinator)

The consumer needs one `B` with error bound, bounded right inverse **and** the quadratic estimate on a ball of
radius fixed before `R`. The error bound holds for every `B` (P0). The right inverse holds only for a spliced `B`
(A1–A2). The nonlinear estimate, like the inverse, depends on uniform control of the transport, the background
and the tube radius, which the retained `RestoredPreglue` does not provide (the NL survey notes the same: tube and
coefficient domain chosen per `R`). Recommendation: one shared construction module (packages A1–A2, owned jointly)
exporting the spliced family as a definition `splicedRestoredPreglue P hw … R h`, with uniform tube radius and
uniform background bounds; state both URI (as here, with `B := splicedRestoredPreglue … R h`) and NL about it, or
state NL for every `B` satisfying a uniform-frame predicate that A2 proves for the spliced family.

### 7. Hardest missing piece

Package C: the identification of the restored preglue's rotation-frame coefficient with the selected-chart
linearization on the long middle patch, including the window `|s| ≤ 1` where the preglue is not a solution and the
existing intertwining lemmas (which require zero residual) do not apply. Close second: A1, a rotation transport of
the preglue core that agrees with the component frames off the neck and has a `C¹` bound uniform in `R`; nothing
in the code base constructs transports with neck-uniform bounds.

### 8. Risks

* A1: `SphereStripTransport` requires an exact base point (`matrix q *ᵥ u(mid) = u q`), continuity on the compact
  square and a `tailFormula`; translating certified tails through the compactification (`stripParameter`) and the
  stabilizer interpolation may be long. The orientation of the Mathlib sphere chart bases (`fixedRawDirection`) can
  make the alignment `e_R` a reflection depending on `R`; the interfaces allow any bounded, `R`-dependent alignment.
* C: the coefficient formulas (`mixedStageCompatibleCoreSpatialZerothResidual`) depend on second derivatives of the
  ambient tube; the off-solution estimate on the window has no template outside the trine compact-splice centre model.
* D: the chart transfer of `StageWeight`'s end model needs a lemma on derivatives of `IsImage` charts (not located).
* NL coupling (§6): if NL is proved for a different `B`, the consumer cannot combine them.
* Size: 4,500–7,200 lines; packages A1 and C may each exceed 1,500 lines.
* Builds: the 15 `OrdinaryStagePreglue*` artifacts were missing on this checkout (built here with `build_missing`).

### 9. Records and base modules: what looks wrong or mis-scoped

1. The action's `files` field points to `JainFirst/NativeInterface/V2/Gluing.lean`, a collar-acceptance interface
   unrelated to the stage splice inverse.
2. "proper-stage" is used inconsistently: `preglue-error--proper-stage` includes `∅`, while this action's inputs
   only support `s ≠ ∅`. The record should say `s ≠ ∅` (or add `mixed-regularity--base-stage` if `∅` is required).
3. The statement "the full physical selected-stage … splice derivative" presupposes a definite operator, but the
   retained `RestoredPreglue` leaves the transport (hence the source space and its norm) free; the record should
   say "some restored preglue of the same literal preglue" or the preglue node should retain a spliced transport
   (the preglue-error evidence itself notes that no jointly controlled transport is retained).
4. `preglue-error--proper-stage` is listed as an input; the inverse does not use the error estimate, only the
   `RestoredPreglue` object and its constructors from those modules.
5. `selectedSection` does not record that its frame has certified tails, so the retained sections cannot directly
   serve as splice components; the plan uses auxiliary certified sections plus `frameConjugacy`.
6. The consumer `strip-gluing--stage-completed-correction` needs inverse and nonlinear estimate for the same `B`;
   its two open analytic inputs are currently specified independently (§6).

### 10. Files written

* `JainFirst/Unconditional/StageGluing/RightInverse/Interfaces.lean` (statements; strict build passed).
* `JainFirst/Unconditional/StageGluing/RightInverse/Assembly.lean` (proved assemblies; strict build passed).
* `JainFirst/Unconditional/StageGluing/RightInverse/Frames.lean` (frame-level packages + package F; strict build
  passed).
* `JainFirst/Unconditional/StageGluing/RightInverse/Audit.lean` (enforced three-axiom checks; strict build passed).
* `research/agents/stage_gluing/uri/{PLAN.md,STATE.md,sgu_*.log}`.
