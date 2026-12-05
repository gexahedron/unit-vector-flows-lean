# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: strip-gluing--stage-completed-correction (base stage) and the four new actions

Source: `research/agents/weight_actions/basecorrection/referee/REPORT.md`

## Referee report `bcref` (5 Dec 2026): base stage of `strip-gluing--stage-completed-correction` and four new actions

Transcribed by the coordinator from the referee's final message (the referee could not write outside its folder),
condensed, with every verdict and required change kept. The referee's own files are
`research/agents/stage_gluing/base_correction/referee/bcref_Check.lean` and `bcref_Consumers.lean` with their logs.

### Verdict

The Lean says what the records claim and nothing is vacuous. No blocking problem. The action
`strip-gluing--stage-completed-correction` and the four new actions (the Hamiltonian chart transfer, the completed
base sections, the base right inverse, the base pair correction) may be recorded as Formalized after the changes M2–M4
and the wording changes. The three Conditional consumers that are conditional on this action alone
(`strip-gluing--stage-smooth-recovery`, `--stage-physical-equation`, `--stage-finite-energy`) have to be re-recorded
in the same change; the referee's instantiation for them compiles (see "Consumers").

### Compiled checks

Both passed strict (warnings as errors), no `sorry`, no new axioms, empty output.

`bcref_Check.lean` — the referee's own theorems, derived from the public theorems:

- `bcref_action_unfolded`: the hypothesis form with every binder explicit and the common-correction and correction
  predicates unfolded into nine clauses plus the literal retained-correction clause at s ≠ ∅; from
  `stageCompletedCorrection`.
- `bcref_order`: the order of choices, assembled by the referee from `selectedWeightOrder_with_originalPacket_baseModels`,
  `mixedRegularityAll` and the hypothesis form; no hypothesis beyond generic axes; it gives an actual stage weight
  and finiteness of the carrier. `bcref_order_frozen`: `stageCompletedCorrectionOrder` has the frozen type.
- `bcref_base_exterior_and_inverse`: for the literal retained family at ∅: exterior models exist with the retained
  frames; both linearizations are onto for every model; a right inverse of the derivative at the centre with a bound
  fixed before the neck length (re-derived from `exists_baseRetainedRightInverse_of_exteriorOnto` and
  `spliceDerivative_hasFDerivAt`, and checked against `baseRetainedRightInverse`).
- `bcref_base_pair`: the base pair correction with the corrected-at predicate unfolded.
- `bcref_O4`, `bcref_O5`: the chart transfer and the base onto statement hold with no hypothesis.
  `bcref_O5_at_models`: the certified-tails and Hamiltonian hypotheses of the base onto statement are discharged by the
  retained family itself.
- `bcref_finite`: finiteness of the fully unfolded carrier.
- `bcref_consumer_fit`: every zero, at every stage including ∅, feeds `retainedFrames_nativeStrip`.
- `bcref_proper_literal`: at s ≠ ∅ the retained correction lies in the common ball and solves the equation.
- `bcref_base_nonvacuous_stationary`: for every base chord the stationary pair has an actual exterior model whose
  left section satisfies the hypotheses of the base onto statement and is onto, and for all large R a corrected
  restored preglue.
- 30 enforced axiom guards, all `[propext, Classical.choice, Quot.sound]`: `stageCompletedCorrection`,
  `stageCompletedCorrectionOrder`, `surjective_baseExteriorLeft/Right`, `baseRetainedRightInverse`,
  `basePairCorrection`, `Onto.spatialChartIndependenceH`, `Onto.spatialTubeRealTube`, `Onto.baseSectionOnto`,
  `finite_allStageBrokenConfigurations`, `commonCorrection_of_finite`, `baseErrorForEvery`,
  `exists_baseRetainedRightInverse_of_exteriorOnto`, `nonempty_baseExteriorModels`,
  `selectedWeightOrder_with_originalPacket_baseModels`, `mixedRegularityAll`, `spliceDerivative_hasFDerivAt`,
  `retainedFrames_nativeStrip`, and the referee's own theorems.

`bcref_Consumers.lean` — 5 guards; see "Consumers".

All 20 sources of the folder match passing build receipts; the guard counts match the verification text; no `sorry`
or axiom declaration in the folder.

### The Lean against the statements

- **Chart transfer** (`Interfaces.lean:108`, proved `Onto/Bridge.lean:304`): the hypotheses (isometric inclusion,
  the ambient structure and field with their C¹ regularity, realization of the target, the Fredholm property) are
  satisfiable (base instance `Onto/Base.lean:125–135`) and none is surjectivity in disguise. Same strip, branes,
  weight and chords throughout. The conclusion is surjectivity of the derivative at the centre of the same target
  chart. The Hamiltonian term enters through `ambient_stripResidualH` (`ChartTubeH.lean:58`), which unfolds the
  actual strip residual.
- **Completed base sections** (`InterfacesBase.lean:79`, proved `Onto/Base.lean:106/140`): base regularity from
  `baseStage_nativeRegular_all_of_localPacket` at the same member, weight and strip, with the vertex brane and the
  base stage brane; the Fredholm property from `isFredholm_baseSection`; for the two exterior models of the literal
  retained family the frames are the retained ones with certified tails and the retained Hamiltonian identity, the
  same family and weight below the cap (`Assembly.lean:85–102`). No re-selection and no shrinking.
- **Base right inverse and base pair correction**: the same retained framed family and restored equation as the
  proper-stage statements; order of choices: the rate before the pair, then the bound, constant and radius before
  the neck length.
- **Carrier** (`InterfacesBase.lean:122–180`): every stage, every ordered chord triple, and a pair of isolated points
  of the translation quotient of nonstationary strips (one from the middle chord to the output, one from the input
  to the middle chord); at ∅ the same shape as the proper-stage carrier. Representatives are fixed before every
  constant, the same convention as the proper part; harmless as long as consumers use the carrier's
  representatives. Finiteness is proved (`Assembly.lean:166`) from the packet, the weight and regularity.
- **Common constants** (`commonCorrection_of_finite`, `Assembly.lean:233–279`): at s ≠ ∅ the inverse and the zero
  are literally those of the retained correction; the relaxation is correct (smaller radius: the ball stays in the
  region, the zero lies in the smaller ball past a later threshold, uniqueness restricts to the smaller ball; smaller
  rate and larger bound and constant).
- **The action**: the recorded statement matches `StageCompletedCorrection`. Its hypotheses are exactly what the
  joint selector and `mixedRegularityAll` conclude for the selected data, and they are jointly satisfiable in the
  order of choices. "The original restored-offset completed equation" is the section map of the restored retained
  preglue, which the correction predicate is about.

### Status and node policy

The action may be recorded as Formalized; nothing in its recorded scope remains unproved. Two qualifications stay
explicit in the record: the carrier is all isolated pairs (that the required index-one pairs are isolated is not part
of this action), and at ∅ no choice of zero is retained. Each of the four new actions is exactly one statement and
is needed. The base error transfer folded into the base pair correction is consistent with the proper-stage record.

Answers to the drafter's questions: (1) the "library lemma, no arrow" decisions are right in all three places (the
proofs do not import the statements of `selection-conjugacy`, `uniform-right-inverse--proper-stage` or
`strip-gluing--stage-pair-correction`; only generic lemmas and definitions from their files); (2) the base Fredholm
property does not need its own node; (3) removing `nonlinear-estimates--proper-stage` from the action's inputs is
correct; (4) the wording at ∅ is accurate and not a problem for the three consumers; (5) the description of the base
model cap is precise ("depending only on ε" helps); the description of the original local packet was too vague (L3).

### Arrows

Owners: the original local packet — `mixed-regularity--base-stage` (selected through the joint selector); the base
model cap and the joint selector — `mixed-regularity--selected-weight`; the completed physical section —
`mixed-regularity--selected-physical-section`; the retained frames — `strip-gluing--stage-uniform-frames`; base
regularity — `mixed-regularity--base-stage`; finiteness — `strip-compactness`,
`ordinary-stage-data--chord-finiteness` and the proper-stage carrier finiteness (a file of the action itself).

Needs: chart transfer — none; completed base sections — the transfer, the base stage, the selected weight, the
selected physical section; base right inverse — its input `mixed-regularity--base-stage` is justified (nondegeneracy
of the product chords of P(∅) gives the normalized neck chart) and the evidence must say so (M2); base pair
correction and the action — the base stage and the selected weight enter as owners of hypothesis objects, and the
action also uses the joint selector in the order form (M2). No current input of the action is unused except
`nonlinear-estimates--proper-stage`, correctly removed.

### Consumers

`strip-gluing--stage-smooth-recovery`, `--stage-physical-equation` and `--stage-finite-energy`: each statement is
proved by instantiation of the supplied-zero theorems (`retainedFrames_zero_smooth`,
`retainedFrames_zero_physical_equation`, `retainedFrames_zero_finiteEnergy`, `retainedFrames_nativeStrip`) at the
zeros of the action. The referee compiled `bcref_consumers_at_action_zeros`: under the hypotheses of the action, the
common constants and, for every member of the carrier, every neck length past the threshold and EVERY right inverse
and zero with the action's correction clause: the recovered map is smooth on the closed strip, solves the original
equation on the open strip, has integrable original energy density, and is the map of an actual strip between the
exterior chords. They can be recorded as Formalized in the same change once an instantiation of this shape is in the
evidence; nothing else is missing.

What their records must say about "the same correction": the properties hold for every zero the action provides,
with its constants, at every carrier member and every neck length past the threshold; at s ≠ ∅ this includes the
retained correction of `strip-gluing--stage-pair-correction`; at ∅ no choice is retained and the property holds for
every right inverse and zero with the action's correction clause, so any choice made later inherits it. Their
evidence must be re-based on this action's zeros and say that the earlier finite-carrier construction with its own
correction packets is not the action's correction. Their premise lists must be dropped.

`gluing-smoothness--proper-stage-spliced-source-identifications` stays Open: it needs C0 identifications of the
moving weighted sources along a neck ray; this action supplies only the start of the ray.

### Required changes

- **M1.** Re-record the three consumers in the same edit, as above.
- **M2.** Arrow justification. Base right inverse evidence: "Input mixed-regularity--base-stage: the nondegeneracy of
  the product chords of P(∅) (vertexProduct_baseStage_nondegeneratePair) gives the normalized neck chart at the middle
  chord (nonempty_baseNeckChart, JainFirst/Pairwise/NativeBaseStageRetainedComparison.lean:50, used by the middle
  patch comparison), and the original local packet of the hypothesis is the packet of that action
  (NativeBaseStageOriginalPacket.lean)." Base pair correction and the action: "Inputs
  mixed-regularity--selected-weight and mixed-regularity--base-stage: owners of the hypotheses (StageWeight and the
  base model cap of the joint initial selector; the original local packet)"; for the action also "and the joint
  initial selector in the order of choices".
- **M3.** Action evidence: replace the ambiguous tail sentence about preserved proper-stage corrections by: "The
  earlier Codex finite-carrier construction RetainedStageCorrectionFiniteData
  (NativeRestoredStageCorrectionFinite.lean), with its own correction packets and native class/energy readouts, is
  not this action's correction: the action uses only its carrier ProperStageBrokenConfigurations and
  properStageBrokenConfigurations_finite, and its zeros at s ≠ ∅ are those of retainedCorrection."
- **M4.** Action files: replace the old list by the files the proof uses (the frozen statements, the assembly, the
  closing module and its audit; the proper-stage correction interfaces and main; the frames main; the proper-stage
  carrier finiteness; all-stage compactness; the joint selector and the base model cap; the original packet; chord
  finiteness; all-strips regularity). Add the retained base audit to the files of the base right inverse.
- **L1.** Chart transfer assumptions: "centred at a core state that need not be 0".
- **L2.** Drop `Onto/ResidualForcing.lean` from the chart transfer's files (a side check outside the proof).
- **L3.** Describe the original local packet precisely (every conclusion of the original local selector for the local
  datum at the weight and its rate: regularity acceptance with end gaps for the local trine chords, off-centre
  spatial regularity of every nonstationary local strip, index parity, isolated regularity, finite chain-index
  additivity, finiteness of the local isolated fibres and the local energy and degree readouts); add "depending only
  on ε" to the cap.
- **L4.** Action statement: "(in particular the packet, weight and base model cap retained by the joint initial
  selector of mixed-regularity--selected-weight)" instead of a phrase that reads as a restriction.
- **L5.** Follow-up, not this edit: align the statement wording of `mixed-regularity--selected-weight` with the joint
  invocation below the minimum of the two caps.
- **L6.** This report at the referee path, citing the two check files.
- **L7.** Optional, for later consumers: a retained base choice would make "the same correction" literal where one
  function of the neck length is needed.
- Keep the three neighbour sentence replacements (`uniform-right-inverse--proper-stage`,
  `strip-gluing--stage-pair-correction`, `nonlinear-estimates--proper-stage`).


---

## Survey: base stage of strip-gluing--stage-completed-correction

Source: `research/agents/weight_actions/basecorrection/survey-PLAN.md`

## Survey `bcc`: base stage of `strip-gluing--stage-completed-correction` (5 Dec 2026, evening)

Read-only survey. Nothing under `JainFirst/` or `blueprint/` was edited; no git state changed. Scratch
typecheck: `scratch/BccStatements.lean` (strict `leanq check`, exit 0, log `scratch/check2.log`): the
statements O4, O5 and C2 below typecheck verbatim (O5/C2 without the two `BaseModelWeightCap` hypotheses,
whose module `NativeBaseStageRetainedInverseWeight` has no local artifact).

Committed head read: local `main` = `a816d48`; remote `main` = `39ed898` (two coordination-only commits
on top, see §5).

### 1. The two premises, exactly

`exists_baseRetainedRightInverse_of_exteriorOnto` (`JainFirst/Pairwise/NativeBaseStageRetainedInverse.lean:45`):

```lean
theorem exists_baseRetainedRightInverse_of_exteriorOnto
    (G) (φ) {axes} {ε cap δ : ℝ} {F : TrineKleinHilbertHeightFamily ε} {aL}
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W)
    (hl : Surjective Mo.left.linearization) (hr : Surjective Mo.right.linearization) :
    ∃ M > 0, ∀ᶠ R in atTop, ∀ hR : W.frames.start ≤ R, HasRightInverseLE (W.restored R hR) M
```

`ExteriorModels W` (`StageGluing/RightInverse/Retained/Interfaces.lean:204`): `left : CompletedPhysicalSection G φ W.axes u δ`,
`right : CompletedPhysicalSection G φ W.axes v δ`, `left_frame : left.frame = W.left`, `right_frame : right.frame = W.right`.
Models exist at ∅: `nonempty_baseExteriorModels` (`NativeBaseStageRetainedExterior.lean:115`).
`W.hamiltonian_eq : (P.data ∅).hamiltonian = (mixedStageRoundData W.axes).hamiltonian`; `W.left_certified` (certified tails).

`CompletedPhysicalSection.linearization` (`SelectedSection/Interfaces.lean:88,158`) is the derivative at `0` of
`C.tube.spatialSectionChart C.background C.domain … (mixedStageCompatibleCoreSpatialPrincipal G φ b (core u) A.J)
(mixedStageCompatibleCoreSpatialZerothResidual G φ b (core u) A.J) … A i o`.

Proved onto theorem in a different chart: `baseStage_nativeRegular_all_of_localPacket`
(`NativeBaseStageRegularProduct.lean:97`), also the last conjunct of `selectedWeightOrder_with_originalPacket_baseModels`
(`NativeBaseStageRetainedInverseSelection.lean:39`):

```lean
∀ P (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
  ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
    C.SectionRealized (P.data ∅) i o (graphBranes G φ .vertex) (nativeStageBrane ∅) ∧
    ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
      HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧ Surjective (fderiv ℝ C.sectionMap b)
```
(its chart is `baseProductSectionChart` of `NativeBaseStageSectionRealized.lean`; the form is `ActualStripStateRegular`.)

Side by side (same datum `A = P.data ∅`, same chords, same branes `B₀ = graphBranes vertex`, `nativeStageBrane ∅`,
same weight `δ`, both growing-weight `StripW1p δ planes 4 → StripLp 4`, no end-jet factor in either):

| | proved onto: `fderiv C₀.sectionMap b` | premise: `Mo.left.linearization` |
|---|---|---|
| chart | product of the local trine charts (`baseProductSectionChart`, radii `r`, `vertexDartEquiv` reassembly) | one mixed-stage spatial tube of the compatible core |
| tube | local trine spatial tubes on the **unstraightened** local maps in `TrineProduct` (`exists_trineHeight_originalFullSection`), or stationary local charts | physical ambient tube `mixedStageCompatibleCoreSpatialAmbient` built on the straightened core (inverse round height flow of `W.axes`) and the rotation transport `W.left` |
| planes | `baseStripPlanes` (local trine planes, normalized) | `mixedStageCompatibleCoreSpatialPlanes G φ W.axes (core u) W.left` |
| Hamiltonian | original nonzero vertex-sum height Hamiltonian, inside the residual read in the local frames | the same, as the ambient term `- spatialAmbientHeightField W.axes` inside the zeroth residual (`MixedStageCompatibleCoreSpatialCoefficients.lean:100`) |
| centre state | `b = L.symm center ≠ 0` | `0` |
| Fredholm | (not needed) | proved: `isFredholm_baseSection` (`NativeBaseStageRetainedExteriorInverseFredholm.lean:40`, needs `hcap`, `δ < cap`, certified tails) |

No fixed isomorphism relates the two operators; they differ by the pointwise gauge
`g(z) = C₀.frame b z ∘ (Mo.left.tube.frame 0 z)⁻¹`, which is bounded with bounded inverse (frame norm bounds of both
realized charts) but has no derivative bound, so only the dense-core / closed-range transfer works.

### 2. Transfer route — additive, under `JainFirst/Unconditional/StageGluing/BaseCorrection/`

Why the existing transfers do not apply as they are:
* `frameConjugacy` / `surjective_linearization_transfer` (`StageRegularity/Frame/ConjugacyCentred.lean:176`,
  `RightInverse/Retained/Exterior/Onto.lean:46`) are stage-generic (they work at ∅ with `W.hamiltonian_eq` and
  `exists_base_compactJetBackground`, `NativeBaseStageRetainedExterior.lean:51`) but compare two **mixed-stage spatial
  tubes**; the base onto theorem lives in a trine-product chart. (Corollary: once ONE completed section of a base strip
  is onto, every one is — free.)
* `surjective_linearization_of_actualStripStateRegular` (`CylindricalRegularity/Conjugacy/Bridge.lean:100`) has the right
  shape (any realized regular chart ⇒ onto, by `surjective_of_denseSpan_intertwining_of_isFredholm`,
  `Conjugacy/Transfer.lean:55`) but needs `A.hamiltonian = 0` (used only in `RealTube.ambient_stripResidual`,
  `Conjugacy/ChartTube.lean:324`) and a target of type `CobordismFixedBoundarySpatialSectionData` (read through
  `selectionTube`).
* Final-frame change: the base Hamiltonian is a round height Hamiltonian (`W.hamiltonian_eq`), so
  `chordFrameNormBound_one_of_height` (`CylindricalEndData/ImageEnd/Transport/Image.lean:67`, K = 1) and the generic
  `transportChart` / `actualStripStateRegular_finalFrame_of_original` (`Transport/ChartTransport.lean`,
  `Transport/Generic.lean:318`, same section map) do apply. But this alone does not close it: the Bridge target type
  still mismatches, and one must also build a final-frame `Strip (chordFinalFrameData A hσ) x' y'` and its chords (no
  generic constructor exists). Kept as fallback route F.

Chosen route H (no frame change): generalize the Conjugacy readout by an ambient Hamiltonian term, read the target
through its own spatial tube, and redo the Bridge with two realized charts. Ambient data at ∅ all exist:
`i = sphereProductInclusion`, isometric (`norm_mvfderiv_sphereProductInclusion`,
`Floer/V4/PairExistence/StationarySphereFrameNorm.lean:80`); `Jt = roundSpatialAmbientStructure (Dart E) A.complexStructure`
(`SpatialAmbientStructure.lean:114,126`, smooth on `univ ×ˢ sphereProductAmbientOpen`); `X = spatialAmbientHeightField W.axes`
(linear; `spatialAmbientHeightField_eq`, `RoundGraphSpatialHeightField.lean:61`, with `sphereHeightStripData`'s Hamiltonian
`sphereProductHeight a`).

Packages (all new files; no base module edited):

* **O1 `Onto/Residual.lean`** (copy of `Conjugacy/TubeResidual.lean` + `TubeSmooth.contDiffAt_tubeResidual` with a term
  `X : ℝ × W → W`): `sliceResidualH Jt X M w t = ∂ₛM + Jt(w.2,M)(∂ₜM − X(w.2,M))`, `ambientVariationH` (+ `DJt·∂εM` and
  `Jt(DX·∂εM)` terms), `tubeAmbientResidualH`, `tubeResidualH`; acceptance: `hasDerivAt_sliceResidualH`,
  `ambientVariationH_congr`, `contDiffAt_tubeResidualH`, `tubeResidualH_hasFDerivAt_apply` and
  `tubeResidualH_derivative_conjugate` = `tubeResidual_derivative_conjugate` (`TubeResidual.lean:372`) verbatim with
  `X`, plus `hX : DifferentiableAt ℝ X (w.2, τ₁ (w, x₁ w))`.
* **O2 `Onto/ChartTubeH.lean`**: `RealTube.ambient_stripResidualH` (hypothesis
  `hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ,W) i x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x)` instead of
  `hZero`), `frame_stripResidual_eqH`, `fderiv_sectionMap_aeH` (copies of `ChartTube.lean:324–451`).
* **O3 `Onto/SpatialTube.lean`**: a `RealTube` of `T.spatialSectionChart …` with `tube := T.tube`, `val b z := T.value b ⟨z,_⟩`
  (from `stripMap_eq_tube`, `SpatialStripTube.lean:135`, `value_smooth`, `core_realized`), and the global identity
  `∀ z ∈ closedStrip, vertical (R.ambient i) z 0 = (mfderiv i _).comp (T.frame 0 z).symm` (from `frame_eq_tubeFrame`,
  `SpatialStripTube.lean:172`, and the field `tube_frame_symm`), hence injective on the closed strip.
* **O4 `Onto/Bridge.lean`** (typechecked statement `SpatialChartIndependenceH`, scratch file): for any datum `A` on `M`
  with isometric smooth `i`, `Jt` (hJt, C¹), `X` (hX, C¹), branes `lower upper`, a strip `u` with
  `ActualStripStateRegular lower upper δ u`, and any spatial tube `T` whose chart is `SectionRealized … lower upper`,
  `T.map 0 = u.map`, `(fderiv (T.spatialSection …) 0).IsFredholm` ⇒ that derivative is onto. Proof = Bridge.lean:100–392
  with source `RealTube` of the regular chart (as now), target `RealTube` of O3 (instead of `selectionTube`), gauge bounds
  from `sr_norm` of both charts, boundary planes from `sr_lower`/`sr_upper` of both charts + O3, intertwining by
  `tubeResidualH_derivative_conjugate`, closure by `surjective_of_denseSpan_intertwining_of_isFredholm`.
* **O5 `Onto/Base.lean`** (typechecked statement `BaseSectionOnto` + `hcap`, `δ < cap`): for the original packet at `δ`,
  every member `P`, base strip `u`, axes `b` with `hH`, `C : CompletedPhysicalSection G φ b u δ` with certified tails:
  `Surjective C.linearization`. From O4 with `baseStage_nativeRegular_all_of_localPacket` (+ `originalLocalPacket_nativeFields`, `NativeBaseStageOriginalPacket.lean:76`),
  `C.realized`, `C.map_zero`, `C.hasFDerivAt`, `isFredholm_baseSection`. Corollaries: `surjective_baseExteriorLeft/Right`
  for every `Mo : ExteriorModels W`, and the unconditional base right inverse
  `∃ M > 0, ∀ᶠ R, ∀ hR, HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M`.

Additive: yes; only imports. It also discharges the onto hypothesis that the base quotient constructor of `843aa4c`
(`NativeBaseStageQuotientEndJets.lean`, `NativeCompletedPhysicalQuotient.lean`) supplies by hand.

### 3. After the premises — piece by piece

| piece | status / proper-stage analogue | applies at ∅? |
|---|---|---|
| uniform right inverse on the retained family | `retainedUniformRightInverse` (`RightInverse/Retained/Main.lean`) | no: needs `AllStripsRegular` (selectedSection exists only for s ≠ ∅). Base: `exists_baseRetainedRightInverse_of_exteriorOnto` + O5. |
| nonlinear estimate on the retained family | `retainedFrames_remainderEstimate` (`Frames/Main.lean:102`) | **yes**, stage-generic |
| Newton step | `exists_zero_of_remainderEstimateAt` (`Nonlinear/ConsumerFit.lean:46`) | **yes**, generic |
| exponential error, some restored preglue | `exists_allStage_restoredPreglue_error` (`OrdinaryStagePreglueEquation.lean:167`, base branch `exists_base_restoredPreglue_error` :141) | **yes** |
| error for every restored preglue (needed: the retained one) | `restoredErrorForEvery` (`Correction/ErrorTransfer.lean:176`) | no: map uniqueness uses the height certificate `physicalPreglue_of_originalConstruction`. Base needs **C1**: two `RestoredPreglue`s of one base pair/neck have equal maps (cases on `construction` at ∅ → `BasePregluePacket.map_formula`, `OrdinaryStagePreglueBase.lean:227`, + ends of `FullPhysicalPreglue`, :142), then `restoredPreglue_centre_norm_eq_of_map_eq` (:141, generic). ~100–150 lines. |
| per-pair correction | `exists_correction_threshold` (`Correction/Main.lean:129`) | no only through the two rows above. **C2** = copy at ∅ (typechecked statement `BasePairCorrection` + hcap). ~150–200 lines. |
| common constants over the finite carrier | Codex `exists_retainedStageCorrectionFiniteData` (`NativeRestoredStageCorrectionFinite.lean:271`), proper stages only, own corrections (not Claude's `retainedCorrection`), finiteness as input | **C3**: carrier `ProperStageBrokenConfigurations ⊕` base part (Σ chords, `IsolatedStrip × IsolatedStrip` at ∅), representatives `Quotient.out`, frames `retainedFrames`; finite by `chordFiniteness` (`OrdinaryStage/ChordFiniteness.lean:100`) and `originalPacket_retainedRegular_allStage_isolated_finite` (`NativeSelectedStageCompactnessAllStages.lean:42`, `RetainedRegular` ⇐ `AllStripsRegular`); κ = min, M, C = max, r = min, R₀ = max; at s ≠ ∅ the zero is `(retainedCorrection hw hreg hs u v).correction R _` (`Correction/Main.lean:273`) with relaxed constants (smaller ball: eventually `‖x‖ ≤ Cₚe^{-κₚR} < r`; uniqueness in the smaller ball and in the same `Q.range`). Min/max helpers there are `private`: re-prove (~30 lines). ~300 lines. |
| action statement + order-of-choices corollary | — | **C4**: `StageCompletedCorrection` with hypotheses `OriginalLocalPacket`, `BaseModelWeightCap`, `δ < cap`, `StageWeight`, `AllStripsRegular`; corollary through `selectedWeightOrder_with_originalPacket_baseModels` and `mixedRegularityAll` (`StageRegularity/Main/AllStrips.lean:78`). Audit module. ~250 lines. |

Draft of C4 (not typechecked: imports an unbuilt module):
```lean
∀ {axes εL} (hε hπ) {rate δ cap F aL}, OriginalLocalPacket εL hε hπ rate δ F aL →
  BaseModelWeightCap G φ εL cap → δ < cap →
  ∀ P (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    ∃ κ > 0, ∃ M > 0, ∃ C ≥ 0, ∃ r > 0, ∃ R₀, (∀ b, (b.frames hw).frames.start ≤ R₀) ∧
      ∀ b R (hR : R₀ ≤ R), ∃ Q x, IsCorrection ((b.frames hw).restored R _) M r (C * exp (-(κ*R))) Q x ∧
        ∀ hs : b.stage ≠ ∅, x = (retainedCorrection hw hreg hs b.left b.right).correction R _
```

### 4. Packages, order, sizes, risks

Wave 1 (parallel): O1 (~450 lines), O3 (~200), C1 (~150).
Wave 2: O2 (~200, after O1); C2 written against an intermediate hypothesis of shape `BaseSectionOnto` (~200).
Wave 3: O4 (~450, after O2, O3). Wave 4: O5 (~250), C3 (~300). Wave 5: C4 + audits (~400), referee.
Total ≈ 2,300–2,900 lines, 10–12 modules. Build missing base artifacts first (`build_missing.py`:
`NativeBaseStageRetainedInverse`, `…ExteriorInverseFredholm`, `…InverseSelection`, `…InverseWeight`, `…RetainedExterior`,
`NativeSelectedStageCompactnessAllStages`).

Risks: O4 is the long pole (medium): boundary planes and the closed-strip smoothness/injectivity of the target gauge
(handled by O3's global frame identity, which Bridge got from `Fr.matrix`); heartbeats (Bridge uses 6·10⁶). O3: the
`value` vs `fullBoundedValue` closed-strip bookkeeping. O5: definitional friction for `hX` (bundled Hamiltonian of
`sphereHeightStripData`). C1: dependent `cases` on `OriginalConstruction` at the literal index ∅. No new mathematics:
the content is standard chart independence of the linearization at a zero, with the Hamiltonian term.

Blueprint (coordinator): the honest input set of the action must add `mixed-regularity--base-stage` (proved; the source
of the base onto charts) — it is not among the eight `needs` now. `mixed-regularity--selected-weight` holds the joint
selector/`BaseModelWeightCap` evidence and may also be listed.

### 5. Overlap

* Nobody claims the base exterior onto-ness, the base correction or this action (coordination.md at `a816d48` and
  remote `39ed898`). The Codex first-disc lane (`936cf`, completed) built the conditional base inverse and stopped at
  these premises (`evidence/native-paper-frontier/base_inverse_onto_obstruction.json` describes route H's ingredients).
* Active Codex base limiting-conservation (`33b22`, `NativeBaseStageLimiting*`, energy/class): disjoint.
* Active Codex generalized cylindrical (`5fb234`): disjoint.
* New on remote main only (`39ed898`, not in the local checkout): Codex ordinary boundary-coefficient lane (`cbf0f`)
  claims `NativeOrdinaryCorrectionFamily*` consuming "retained corrections"; base inverse explicitly untouched. Possible
  overlap only with C3's proper-stage common family — coordinate (reuse `ProperStageBrokenConfigurations`; claim the
  action and `StageGluing/BaseCorrection/` in coordination.md before starting).
* Claude `CylindricalRegularity/Diagonal/` (untracked, in progress) and `CylindricalEndData/` only imported. Untracked
  `NativeBaseStageAudit.lean`, `NativeBaseStageGeometryAudit.lean` are old base-regularity audits (no overlap).
* Remote branches: none ahead of main with base-inverse or onto work.

### 6. Verdict

Closable by this lane, but large (≈2.3–2.9k lines, 5 waves). Not blocked; not owned by another lane. The two premises
follow additively from the proved native base regularity by a Hamiltonian-term version of the existing Conjugacy bridge
(route H); after them the base correction is a short assembly of stage-generic proved pieces plus a base error transfer,
and the action needs a finite-carrier assembly over all stages (base included).
