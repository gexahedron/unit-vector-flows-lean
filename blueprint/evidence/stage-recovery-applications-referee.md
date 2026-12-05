# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: the six actions Conditional on strip-gluing--stage-completed-correction

Source: `research/agents/weight_actions/recovery/referee/REPORT.md`

## Referee report `bcref` (5 Dec 2026), second assignment: the six recovery actions

Transcribed by the coordinator from the referee's interim and final messages (the referee could not write outside its
folder), condensed, with every verdict and required change kept. The referee's own files are
`research/agents/stage_gluing/base_correction/referee/bcref2_Check.lean` and `bcref2_Deps.lean` with their logs.

### Verdict

All six actions may be recorded as Formalized: `strip-gluing--stage-smooth-recovery`,
`strip-gluing--stage-physical-equation`, `strip-gluing--stage-finite-energy`, `strip-gluing--stage-class-addition`,
`gluing-convergence--proper-stage-total-energy`, `gluing-convergence--proper-stage-physical-jets`. No blocking
problem. The record needs the changes M1, M2 and the wording changes L1–L6 in the same edit.

One structural issue found in the first version of the Lean was resolved before this verdict: the correction
family's neck threshold had been chosen past the class and energy thresholds, so the object of four of the actions
depended on the content of the other two. The family is now exactly a retained choice of the completed correction
from its own threshold; class addition and total energy have their own later neck, stated existentially.

### Compiled checks (against the refactored modules)

All seven sources match passing build receipts; 75 guards in the audit module; no `sorry`.

`bcref2_Check.lean` — strict, exit 0, empty output; 29 enforced guards, all `[propext, Classical.choice, Quot.sound]`:
the family with its existence, congruence and witness theorems, the six closing theorems, `stageRecovery`,
`stageRecoveryOrder`, `pointwiseProperties`, `pointwise_at_action_zeros`, `exists_invariantNeck`,
`retainedZero_smooth_shifted_convergence`, the class and energy eventual theorems of the base stage, and the referee's
own theorems:

- `bcref2_family`: the family is definitionally the same across packet, cap and rate; it witnesses the completed
  correction using only its own constants, threshold, inverses and zeros; the correction clause holds for every
  member and every neck length past the threshold; at s ≠ ∅ the inverse and the zero are literally the retained
  correction, and the recovered strip is built on that retained correction.
- `bcref2_smooth`, `bcref2_equation`, `bcref2_energy`: the three pointwise actions at every neck length past the
  threshold, with the recovered strip unfolded to the supplied-zero constructor.
- `bcref2_class`, `bcref2_total`: a common later neck, and the identities at every neck length past it; the energy
  limit along every filter of neck lengths past the threshold tending to infinity.
- `bcref2_jets`: along sequences of neck lengths.
- `bcref2_order`: the order of choices composed by the referee, with an actual stage weight; `bcref2_order_frozen`.
- `bcref2_everyZero`: the three pointwise properties for every right inverse and zero with the action's correction
  clause.

`bcref2_Deps.lean` — an independent constant-level dependency check (transitive closure over types and values;
it fails with an error if the condition does not hold): the family, the closing theorems of the three pointwise
actions and of the physical jets, and the every-zero theorem reach no class, energy, clock or invariant constant
beyond what the completed correction itself reaches; the every-family form of those four actions reaches none at
all. The completed correction's own reach is 15 constants of the ordered-levels files and one area identity, through
its carrier finiteness (strip-compactness): library lemmas, no arrow, no cycle. Class addition and total energy do
reach the base-stage class and energy lemmas, as intended.

### Verdict per action

- **Smooth recovery** (`Main.lean:78`): the native strip of the retained zero has the literal restored-offset map,
  smooth on the closed strip, for every member at every stage (∅ included) and every neck length R ≥ R₀.
- **Physical equation** (`:84`): the original equation holds on the open strip.
- **Finite energy** (`:90`): the original energy density is integrable.
- **Class addition** (`:96`): there is N ≥ R₀, common to the carrier, with the class identity at every R ≥ N.
- **Total energy** (`:103`): the exact sum of the two component energies at every R ≥ N, and the limit along every
  filter of neck lengths ≥ R₀ tending to infinity (the hypothesis is used; the function is eventually constant).
- **Physical jets** (`:110`): along every sequence of neck lengths ≥ R₀ tending to infinity, with the same zeros and
  no subsequence: the strips shifted by −Rₙ converge to the left component and those shifted by +Rₙ to the right
  component, in every derivative of every chart, uniformly on compact closed-strip windows. The adapter assumes only
  region membership, the equation and norms tending to 0; the norms come from the exponential bound of the family.

Arrows: the proposed inputs are right; `strip-gluing--stage-completed-correction` is a direct input of class
addition, total energy and physical jets; the nondegeneracy lemma of the ordered-levels files used inside the energy
lemma stays a library lemma with no arrow, named in the evidence of total energy. Titles: "Converge selected-stage
total energies" is right; the sentences "the id says proper-stage, but every stage is covered" are right. Nothing
claims filters for the jets, continuity in R, uniformity beyond the common thresholds or a canonical choice at ∅.

### The family

One choice per member of the class of stage families and weight (the weight and regularity proofs are propositions),
an arbitrary inhabitant of the family structure — harmless, since every property used is a field. Fields: its own
constants; a threshold with the completed correction's conclusion; inverses and zeros with the correction clause for
every neck length past the threshold; at s ≠ ∅ literally the retained correction. Nothing is assumed. "The same
selected-stage completed correction" of the six statements is honestly this family: at s ≠ ∅ the retained
corrections, at ∅ one choice of the action's zeros for each neck length, with no continuity in the neck length.

### Required changes (all applied to `edits_recovery.py`)

- **M1.** Physical jets evidence: the kept sentence "…along the original cofinal sequence, without a new subsequence
  or correction selection." named the packet sequence of the earlier construction; replaced by "…along every sequence
  of neck lengths from R₀ on tending to infinity, with the same zeros of the retained family, without a new
  subsequence or correction selection."
- **M2.** Files: the two files of the earlier finite-carrier correction construction are removed from the records of
  smooth recovery, physical equation, class addition and total energy (their evidence says that construction is not
  used); the lists are set to the supplied-zero, class and energy sources actually applied, plus the Recovery modules.
- **L1.** The dependency sentence of the pointwise actions names what the completed correction itself reaches (15
  ordered-levels constants and the area identity, through strip-compactness) and cites the constant-level check.
- **L2.** The every-zero sentence: "at every stage and every neck length past the start of its retained framed
  family, whatever the constants".
- **L3.** The shared head: "one choice, made once, of common constants and a threshold R₀ satisfying that action's
  conclusion and, …".
- **L4.** Class addition evidence: "Past that threshold every native recovery of a regional zero therefore has
  exactly the sum of the two original classes, with the original P, StageWeight, frames, offset, moving planes and
  zero retained."
- **L5.** Physical jets note: "…from its threshold on tending to infinity."
- **L6.** The review basis cites the two compiled checks; this report is at the referee path.

### Other points

- The completed-correction record needs no change for the dependency remark (the reach goes through
  strip-compactness, already its input).
- Downstream records, information only: `pair-square--boundary-weight-identity` — "same-P class/weight attachment
  remain required" becomes partly stale (the class part is now Formalized for this family);
  `collar-coverage--broken-collar` stays accurate (the family's choices are pointwise in the neck length with no
  coherence, so collars must prove coherence or use other choices); `gluing-uniqueness` and
  `collar-coverage--parameter-full-convergence` — nothing becomes false.
- Coordination note: the wording about the Codex boundary lane is corrected at publication ("not shown to coincide
  with" the zeros of the earlier construction; the provided statements are named).
- The referee does not object to two unused Codex files being listed by no active record after the base-correction
  change.


---

## Survey: recovery of the selected-stage completed correction

Source: `research/agents/weight_actions/recovery/survey-PLAN.md`

## Survey `rcs`: the six actions Conditional on `strip-gluing--stage-completed-correction`

5 Dec 2026, read-mostly survey. Blueprint read from `origin/main` at `13f10cc` (remote main is at `c1b7e13`, which only
adds a build-sharing paragraph to `coordination.md`; checked with `gh api`, not fetched).

**Result in one line.** All six close by direct application to the zeros of `CommonCorrection`, once those zeros
are retained as one definite family (package R0, ~90 lines). Five need no adapter beyond R0 (classes and energies need
~10 lines each for the common threshold / limit); the physical-jets action needs one adapter (~135 lines) because
Codex's convergence theorem consumes `RestoredStageCorrectionData`, whose field `norm_by_offset` is not part of
`IsCorrection`. Everything below — family, all six instantiations, the adapter, the proposed acceptance Props
(hypothesis form and order-of-choices form) and their proofs — is **typechecked strictly** (warnings as errors, axiom
guards `[propext, Classical.choice, Quot.sound]` enforced) in
`research/agents/stage_gluing/recovery/scratch/RcsFit2.lean` (567 lines, source sha256 `2f35e1f9…`, leanq receipt
`exit_code 0`, no missing dependency artifact, 28 s). For this I built 16 missing artifacts (log `build_missing.log`):
`NativeBaseStagePreglue{Error,Clocks,Class,Energy}`, `NativeRestoredStageDisplacement`, `NativeStripC0Gradient*` (7),
`TrineHeightProfileSmoothConvergenceFlow`, `NativeStripC0Smooth`, `NativeStripC0SmoothStage`,
`NativeRestoredStageConvergence`.

### 0. The common object (package R0, shared by all six)

`CommonCorrection P hw hreg` (`BaseCorrection/InterfacesBase.lean:193`) is a Prop: `∃ κ M C r R₀, … ∀ b R hR, ∃ Q x,
IsCorrection … Q x ∧ (s ≠ ∅ → Q, x = retainedCorrection …)`. "The same selected-stage completed correction" needs
these zeros as a definite term. R0 retains them once (scratch lines 50–137):

```lean
structure AllStageCorrectionFamily (P) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) where
  rate inverseBound constant radius neck : ℝ      -- with rate_pos, inverseBound_pos, constant_nonneg, radius_pos
  frames_start_le : ∀ b : AllStageBrokenConfigurations G φ P,
    (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ neck
  inverse    : ∀ b R (hR : neck ≤ R), StripLp 4 →L[ℝ] StripW1p δ ((retainedFrames …).restored R _).nativeChart.planes 4
  correction : ∀ b R (hR : neck ≤ R), StripW1p δ ((retainedFrames …).restored R _).nativeChart.planes 4
  isCorrection : ∀ b R hR, IsCorrection ((retainedFrames …).restored R _) inverseBound radius
                   (constant * exp (-(rate * R))) (inverse b R hR) (correction b R hR)
  proper : ∀ b R hR (hs : b.stage ≠ ∅), ∃ hle, inverse b R hR = (retainedCorrection hw hreg hs …).inverse R hle ∧
                                            correction b R hR = (retainedCorrection hw hreg hs …).correction R hle
theorem nonempty_allStageCorrectionFamily : CommonCorrection P hw hreg → Nonempty (AllStageCorrectionFamily P hw hreg)
def allStageCorrectionFamily (G φ) (hε hπ) (hPacket) (hcap) (hd) (P hw hreg) : AllStageCorrectionFamily P hw hreg :=
  Classical.choice (nonempty_allStageCorrectionFamily P hw hreg (stageCompletedCorrection G φ hε hπ hPacket hcap hd P hw hreg))
def AllStageCorrectionFamily.nativeStrip (A) (b) (R) (hR : A.neck ≤ R) : Strip (P.data b.stage) b.input b.output :=
  NativeRestoredStage.retainedFrames_nativeStrip G φ (retainedFrames G φ hw b.left.val b.right.val) R
    ((A.frames_start_le b).trans hR) (A.correction b R hR) (A.isCorrection b R hR).2.2.2.2.1 (A.isCorrection b R hR).2.2.2.2.2.2.1
```

Its `neck` is literally the action's `R₀`; at `s ≠ ∅` its zeros are literally `retainedCorrection` (field `proper`);
at `∅` one choice of the action's `∃ Q x` is retained (the same step as "for each pair one choice … is retained" in
`strip-gluing--stage-pair-correction`). Recommendation: record R0 as part of the completed-correction action's files
(or say in the six records that the retained family is chosen once there).

Fit of our zeros to the supplied-zero theorems (all of them take an arbitrary `W : RetainedFrames G φ hw u v` —
the very type of `retainedFrames G φ hw u v` — any stage including `∅`, any `R`, `hR : W.frames.start ≤ R`, and a
`b ∈ (W.restored R hR).nativeChart.region` with `(W.restored R hR).nativeChart.sectionMap b = 0`): instantiate
`W := retainedFrames G φ hw b.left.val b.right.val`, `hR := (A.frames_start_le b).trans hR`, `b := A.correction b R hR`,
`hb := (A.isCorrection b R hR).2.2.2.2.1`, `hz := (A.isCorrection b R hR).2.2.2.2.2.2.1`. Literal; compiled.

### 1. `strip-gluing--stage-smooth-recovery` (Conditional; needs = [completed-correction])

* Supplied-zero theorems: `NativeRestoredStage.retainedFrames_nativeStrip` (`Pairwise/NativeRestoredStageNative.lean:133`,
  the native `Strip` with fields smooth/equation/finiteEnergy, map `(W.restored R hR).nativeChart.map b` by `rfl`,
  `retainedFrames_nativeStrip_map` :145); `retainedFrames_zero_smooth` (`NativeRestoredStageRecovery.lean:198`):
  `ContMDiffOn 𝓘(ℝ, ℝ×ℝ) Iₛ ∞ (stripMap ((W.restored R hR).nativeChart.map b)) closedStrip`. Hypotheses: `W`, `R`, `hR`,
  `b`, `hb`, `hz` only (positivity of δ from `hw.1`, Hamiltonian identity from `W.restored_framed`, `W.hamiltonian_eq`).
* Fit: literal (section 0). Compiled: `AllStageCorrectionFamily.smoothRecovery` (scratch :140).
* Beyond the supplied-zero theorem: only "the same selected correction" = R0. Nothing missing.
* Acceptance (`Recovery/Interfaces.lean`):
  `SmoothRecoveryAt A := ∀ b R (hR : A.neck ≤ R), (A.nativeStrip b R hR).map = (A.preglue b R hR).nativeChart.map (A.correction b R hR) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap ((A.preglue b R hR).nativeChart.map (A.correction b R hR))) Floer.closedStrip`
  with `A.preglue b R hR := (retainedFrames G φ hw b.left.val b.right.val).restored R ((A.frames_start_le b).trans hR)`;
  hypothesis form `StageSmoothRecovery G φ := ∀ {axes εL} hε hπ {rate δ cap F aL} (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap) P (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw), SmoothRecoveryAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)`.
* Inputs: unchanged. Remove `conditionalOn`; add the Recovery files.

### 2. `strip-gluing--stage-physical-equation` (Conditional; needs = [completed-correction, smooth-recovery])

* Supplied-zero theorem: `retainedFrames_zero_physical_equation` (`NativeRestoredStageEquation.lean:72`):
  `∀ z ∈ Floer.openStrip, stripResidual (P.data stage) ((W.restored R hR).nativeChart.map b) z = 0`; same hypotheses
  (also the `equation` field of the native strip).
* Fit: literal. Compiled: `physicalEquation` (scratch :150). Nothing missing.
* Acceptance: `PhysicalEquationAt A := ∀ b R hR, ∀ z ∈ Floer.openStrip, stripResidual (P.data b.stage) ((A.preglue b R hR).nativeChart.map (A.correction b R hR)) z = 0`; hypothesis form as in 1.
* Inputs: unchanged.

### 3. `strip-gluing--stage-finite-energy` (Conditional; needs = [smooth-recovery, completed-correction, physical-equation])

* Supplied-zero theorem: `retainedFrames_zero_finiteEnergy` (`NativeRestoredStageEnergy.lean:189`):
  `IntegrableOn (stripDensity (P.data stage) ((W.restored R hR).nativeChart.map b)) Floer.openStrip`.
* Fit: literal. Compiled: `finiteEnergy` (scratch :159). Nothing missing.
* Acceptance: `FiniteEnergyAt A := ∀ b R hR, IntegrableOn (stripDensity (P.data b.stage) ((A.preglue b R hR).nativeChart.map (A.correction b R hR))) Floer.openStrip`.
* Inputs: unchanged.

### 4. `strip-gluing--stage-class-addition` (Conditional on smooth-recovery; needs = [smooth-recovery, finite-energy, signed-classes, native-labelled-square, physical-equation], all others proved)

* Supplied-zero theorem (all stages, `∅` included): `eventually_retainedFrames_nativeStrip_class_add_allStage`
  (`Pairwise/NativeBaseStagePreglueClass.lean:211`, args `G φ P u v W`):
  `∀ᶠ R in atTop, ∀ hR b hb hz, (retainedFrames_nativeStrip G φ W R hR b hb hz).polygonClass = u.polygonClass + v.polygonClass`.
  The threshold depends on `P, u, v, δ` only (from `eventually_restoredPreglue_region_class_add_allStage` :180).
  (The proper-stage-only versions `eventually_retainedFrames_nativeStrip_class_add`, `NativeRestoredStageClass.lean:251`,
  need `hs`; not used.)
* Fit: literal per member `b` (u = `b.left.val`, v = `b.right.val`). Common threshold for the whole carrier:
  `Filter.eventually_all` over the finite carrier, finiteness `finite_allStageBrokenConfigurations G φ hPacket P hw hreg`
  (`BaseCorrection/Assembly.lean:166`). ~12 lines; compiled: `eventually_classAddition` (scratch :323),
  `classAddition_retained` (:393).
* Beyond: nothing missing. Design note: the class identity holds past a later eventual threshold (one for the whole
  carrier), not from `A.neck` itself — the same reading as the recorded evidence ("after one eventual neck
  threshold"). If a referee wants it for every `R ≥ neck`, R0 can choose `neck := max R₀ (class/energy/nonstationary
  thresholds)`, as Codex's `RetainedStageCorrectionFiniteData` does (~30 more lines); CommonCorrection's constants are
  unchanged by a larger threshold.
* Acceptance: `ClassAdditionAt A := ∀ᶠ R : ℝ in atTop, ∀ b (hR : A.neck ≤ R), (A.nativeStrip b R hR).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass`.
  (Representatives' classes = quotient-point classes by `Quotient.out_eq`; Codex has the proper-stage lemmas
  `leftRepresentative_polygonClass` on the cbf0 branch.)
* Inputs: unchanged (finite carrier enters through completed-correction ← strip-compactness, chord-finiteness).

### 5. `gluing-convergence--proper-stage-total-energy` (Conditional on smooth-recovery; needs = [smooth-recovery, finite-energy, class-addition, physical-equation])

* Supplied-zero theorem (all stages): `eventually_retainedFrames_nativeStrip_energy_add_allStage`
  (`NativeBaseStagePreglueEnergy.lean:70`, args `G φ P u v W`): `∀ᶠ R, ∀ hR b hb hz, (retainedFrames_nativeStrip …).energy = u.energy + v.energy`
  (exact equality; internally uses `OrderedLevels.stageNondegenerate`, Formalized). Codex's corollary
  `RetainedStageCorrectionFiniteData.tendsto_energy` (`NativeRestoredStageCorrectionFinite.lean:226`) is for Codex's
  proper-stage packets only — not our zeros, not `∅`.
* Fit: literal; limit by `tendsto_const_nhds.congr'` along `length` (~10 lines). Compiled: `tendsto_energy`
  (scratch :345), plus `eventually_energyAddition` (:334, one threshold for the carrier).
* Beyond: nothing missing. "Broken-pair energies": stated with the representatives' energies
  `b.left.val.energy + b.right.val.energy`; equal to the quotient energies (`StripModuli.energy_mk`,
  `Floer/StripOrbitEnergy.lean:104`; Codex's `leftRepresentative_energy` :104 at `s ≠ ∅`; ~15 lines for `∅` if the
  quotient form is wanted).
* Acceptance: `TotalEnergyAt A := ∀ b {ι : Type} {p : Filter ι} (length : ι → ℝ), Tendsto length p atTop → ∀ hNeck : ∀ i, A.neck ≤ length i, Tendsto (fun i ↦ (A.nativeStrip b (length i) (hNeck i)).energy) p (𝓝 (b.left.val.energy + b.right.val.energy))`.
* Inputs: unchanged. Title says "proper-stage"; the proof covers every stage including `∅`.

### 6. `gluing-convergence--proper-stage-physical-jets` (Conditional on smooth-recovery; needs = [smooth-recovery, physical-equation, finite-energy])

* Supplied-packet theorem: `retainedStageCorrection_smooth_shifted_convergence`
  (`NativeRestoredStageConvergence.lean:201`): for `W`, `rate > 0`, `length : ℕ → ℝ → ∞`, `hNeck`, and
  `C : ∀ n, RestoredStageCorrectionData (W.restored (length n) (hNeck n)) M r rate amplitude`
  (`NativeRestoredStageCorrection.lean:66`), both shifted native strips converge in every chart derivative on compact
  windows. Any stage (generic `W`).
* Fit: **not literal.** `RestoredStageCorrectionData` has the field `norm_by_offset : ‖x‖ ≤ 2M‖F(0)‖`, which
  `IsCorrection` does not contain and which is not derivable from it (uniqueness only gives it when `F(0) = 0`; the
  ratio `‖x‖/‖F(0)‖` is not controlled uniformly in `n`). Note: `retainedCorrection` (Correction/Main.lean) does not
  retain it either. The chain itself uses only region, zero and the norm bound.
* Adapter (compiled, scratch :186–310, ~135 lines): `retainedZero_outer_displacement` (from
  `retainedFrames_uniform_physical_displacement`, `NativeRestoredStageDisplacement.lean:137`, which is already
  stated for arbitrary regional `b` with `‖b‖ < η`, and the outer formulas of `(W.restored R hR).construction.physical`)
  and `retainedZero_smooth_shifted_convergence` (any sequence of regional zeros `x n` of the same
  `W.restored (length n) _` with `‖x n‖ → 0`; ends with `nativeStageStrip_smooth_convergence_of_locallyUniformly`,
  `Floer/NativeStripC0SmoothStage.lean:77`). Needs `import all` of `OrdinaryStagePreglueEquation`,
  `Floer.CompactStripShift`, `NativeStripShiftMass` (as Codex's file). Then `tendsto_correction_norm` (from
  `correction_norm_le` and `rate_pos`) and `smooth_shifted_convergence` (scratch :366).
* Beyond: "along the original cofinal family without a new recovery or a new subsequence": the statement is for
  every cofinal sequence `length` of necks `≥ A.neck`, same zeros, no subsequence. Nothing else missing.
* Acceptance: `PhysicalJetsAt A := ∀ b (length : ℕ → ℝ), Tendsto length atTop atTop → ∀ hNeck : ∀ n, A.neck ≤ length n, (∀ y K, IsCompact K → K ⊆ Floer.closedStrip ∩ (stripMap b.left.val.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source → ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt … y ∘ stripMap ((A.nativeStrip b (length n) (hNeck n)).longitudinalShift (-(length n))).map) Floer.closedStrip) (iteratedFDerivWithin ℝ k (extChartAt … y ∘ stripMap b.left.val.map) Floer.closedStrip) atTop K) ∧ (same for b.right.val with shift +length n)`
  (verbatim in scratch :449).
* Inputs: unchanged (the exponential bound comes from completed-correction through smooth-recovery).

### Bundled forms (compiled)

* `RecoveryProperties A := SmoothRecoveryAt A ∧ PhysicalEquationAt A ∧ FiniteEnergyAt A ∧ ClassAdditionAt A ∧ TotalEnergyAt A ∧ PhysicalJetsAt A`;
  `recoveryProperties (A) (hFin : Finite (AllStageBrokenConfigurations G φ P)) : RecoveryProperties A` — holds for
  **every** family, not only the chosen one.
* Hypothesis form `StageRecovery G φ := ∀ … hPacket hcap hd P hw hreg, RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)`;
  `stageRecovery` (hypotheses exactly those of `StageCompletedCorrection`). Per-action closing theorems are its
  conjuncts.
* Order-of-choices form `StageRecoveryOrder G φ` = `StageCompletedCorrectionOrder` with
  `∃ hreg, CommonCorrection P hw hreg` replaced by `∃ hreg, ∃ A : AllStageCorrectionFamily P hw hreg, RecoveryProperties A`;
  `stageRecoveryOrder` from `stageCompletedCorrectionOrder` (scratch :498–530).

### Overlap

* `coordination.md` (origin/main, and the cbf0 branch copy): none of the six ids is claimed; no `Recovery/` lane.
  The Claude base-correction claim covers only `strip-gluing--stage-completed-correction`.
* `origin/codex/paper-frontier-20261205-cbf0` (1 commit `63b5d6e`, draft, "verification in progress"): adds 20 files
  `NativeOrdinaryBrokenBoundary*`, `NativeOrdinaryCorrectionFamily*`, `NativeOrdinaryDiscBoundary*`,
  `NativeOrdinaryCurved*`. `NativeOrdinaryCorrectionFamily.retainedRegular_correctionFamily` is
  `Classical.choice` of Codex's **proper-stage** `RetainedStageCorrectionFiniteData` (its own Newton zeros from
  `exists_retainedStage_corrections`, not `retainedCorrection`; carrier `ProperStageBrokenConfigurations`; no `∅`).
  `NativeOrdinaryCorrectionFamilyAllStageCounts` makes all-stage **counts**, not an all-stage correction family.
  `NativeOrdinaryBrokenBoundaryWeights` proves class addition / monomial products for that Codex family (for
  `pair-square--boundary-weight-identity`, whose input is `strip-gluing--stage-class-addition`). It does not build
  an all-stage correction family and does not do the six applications.
* Other branches: `base-limiting-conservation-…-33b22` (limits of selected profiles: energy-equality,
  class-stabilization), `cylindrical-end-family-…-5fb234` (cylindrical) — no overlap. Untracked files in the shared
  checkout: none uses `retainedFrames_nativeStrip`, `RestoredStageCorrectionData`, `retainedCorrection` or
  `CommonCorrection` outside `StageGluing/BaseCorrection/`.
* **Coherence risk to tell the coordinator / Codex cbf0:** at `s ≠ ∅` there are now two different retained
  correction families: ours (`retainedCorrection`, the pair-correction action, and through it the completed-correction
  action and these six) and Codex's `retainedRegular_correctionFamily`. Codex's boundary-weight lane consumes the
  latter, while its blueprint input `strip-gluing--stage-class-addition` will be closed on ours. Our zeros cannot be
  packed into `RestoredStageCorrectionData` (missing `norm_by_offset`), so their structure cannot be fed from us. What
  they would need from us, if the boundary weights must be about the same corrections: the public
  `AllStageCorrectionFamily`, `allStageCorrectionFamily`, `nativeStrip`, `ClassAdditionAt` (and energy and
  eventual nonstationarity via `eventually_retainedFrames_nativeStrip_nonstationary_allStage`,
  `NativeBaseStagePreglueEnergy.lean:86`, with `Or.inl b.left.property`), and a quotient point
  `stripPoint … ⟨A.nativeStrip b R hR, _⟩`. Cheap to add in R2 (~25 lines).

### Plan

Folder `JainFirst/Unconditional/StageGluing/Recovery/` (additive; nothing under `Pairwise/` or `BaseCorrection/` edited).
All content exists in the compiled scratch; the work is splitting it into modules, strict builds, audits, referee.

| Package | Module | Content (scratch lines) | Size | Risk |
|---|---|---|---|---|
| R0 | `Family.lean` | structure, `nonempty_…`, `allStageCorrectionFamily`, `preglue`, accessors, `nativeStrip` (50–137) | ~110 | none |
| I | `Interfaces.lean` | `SmoothRecoveryAt … PhysicalJetsAt`, `RecoveryProperties`, six hypothesis-form Props, `StageRecovery`, `StageRecoveryOrder` (419–470, 483–512) | ~180 | none |
| R1 | `Pointwise.lean` | actions 1–3 (140–167) | ~40 | none |
| R2 | `Invariants.lean` | actions 4–5, energy addition; optional nonstationary, quotient point and quotient-energy lemmas (323–353, 393–405) | ~70 (+40 optional) | none |
| R3 | `Jets.lean` | adapter + action 6 (186–310, 355–390) | ~170 | low (already compiled) |
| M | `Main.lean`, `MainAudit.lean` | closing theorems per action, `stageRecovery`, `stageRecoveryOrder`, enforced axiom guards, `example`s | ~200 | none |

Order: R0 → I → (R1, R2, R3 in any order; one agent can do all; at most two in parallel: {R1,R2} and {R3}) → M →
independent statement referee → coordinator records. Build cost: the heavy imports (`NativeRestoredStageConvergence`,
`NativeBaseStagePreglueEnergy`) now have artifacts; the scratch check took 28 s.

Risks for the referee: (a) the retained choice at `∅` (R0) — it is a choice of the action's own `∃ Q x`, at `s ≠ ∅`
literally `retainedCorrection`; (b) class/energy addition from a later eventual threshold rather than from `neck`
(see 4; optional variant); (c) the "proper-stage" titles of 5–6 while the proof covers `∅` too; (d) the two-family
coherence issue above (not a defect of these six, but it should be settled before `pair-square--boundary-weight-identity`).

### Verdict

| Action | Verdict | Extra code beyond R0 (~110 lines shared) |
|---|---|---|
| `strip-gluing--stage-smooth-recovery` | closes by application | 0 (one term) |
| `strip-gluing--stage-physical-equation` | closes by application | 0 |
| `strip-gluing--stage-finite-energy` | closes by application | 0 |
| `strip-gluing--stage-class-addition` | closes by application | ~12 lines (common eventual threshold over the finite carrier) |
| `gluing-convergence--proper-stage-total-energy` | closes by application | ~10 lines (limit from exact eventual equality) |
| `gluing-convergence--proper-stage-physical-jets` | closes with an adapter | ~135 lines (Codex chain re-run for regional zeros with `‖x_n‖ → 0`; compiled) |

Nothing is blocked; no other session is doing these applications. All six become provable as soon as the
completed-correction action is recorded; `needs` need no change (only `conditionalOn` removed and the Recovery files
added).
