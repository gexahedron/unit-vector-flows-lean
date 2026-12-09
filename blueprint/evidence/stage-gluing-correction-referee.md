# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: strip-gluing--stage-pair-correction

Source: `research/agents/weight_actions/correction/referee/REPORT.md`

## Statement referee report: the correction of one broken pair (`strip-gluing--stage-pair-correction`, proposed)

Referee agent `pcref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

Basis: `origin/main` = `d845425`; the Lean under review
`JainFirst/Unconditional/StageGluing/Correction/{Interfaces,ErrorTransfer,Main,Audit}.lean`; the record change
`research/agents/weight_actions/edits_correction.py`.

**Verdict: ACCURATE WITH WORDING.**

- The Lean proves the proposed per-pair statement. It is non-vacuous and uses no hypothesis beyond the graph data and
  the regularity of the member.
- The error transfer is right. The published statement did not need correcting.
- Splitting off a new proved action is honest under the node policy.
- What is required is record wording: the new action's base-stage sentence, and the consumer's statement, assumptions
  and stale evidence (M1–M5 below).
- No Lean change is required.

### Build receipts and the referee's check

**The authors' build receipts** (`research/agents/coordinator/checks/leanq-receipts.jsonl`, agent `spc`): all four
modules were built strictly (`-DwarningAsError=true`) and exited 0; each source sha256 equals the current file (Audit
`835de925…`, ErrorTransfer `3b656196…`, Interfaces `a2e61b28…`, Main `e30bc938…`); each artifact sha256 equals the
current `.olean`. `DiscFaceIndex/Interfaces.lean` (agent `dfs`): exit 0; source and artifact hashes match. There is no
`sorry`, `axiom`, `native_decide` or `admit` in `Correction/` or `DiscFaceIndex/`.

**The check:** `research/agents/stage_gluing/referee_correction/pcref_Check.lean`; `leanq.py check … --agent pcref
--memory-mb 8192`; exit 0 in 25.8 s; receipt at 14:34:11; source sha256 `bde46f32…a43c`; the log `pcref_check.log`
contains only `exit 0`. It proves the following.

1. **`pcref_centre_norm_eq`** (the referee's own proof, not the authors' lemma). At a stage `s ≠ ∅`, take any two
   `B B' : RestoredPreglue G φ P u v R δ`, with arbitrary and possibly different auxiliary axes, transport, tube and
   background. Then `B.map = B'.map` and `‖B.nativeChart.sectionMap 0‖ = ‖B'.nativeChart.sectionMap 0‖`.
2. **`pcref_error_every_from_published`.** The conclusion of `RestoredErrorForEvery`, re-derived from the published
   `exists_allStage_restoredPreglue_error` and check 1. Order of choices: κ → pair → K → `∀ᶠ R` → every `B`.
3. **`pcref_nonvacuous_stationary`.** Take generic axes, a weight of every member and any `P₀`. The member given by
   `mixedRegularityAll` is regular. For EVERY chord `z` of every stage `s ≠ ∅`, the actual broken pair (stationary
   `z`, stationary `z`) has, for all large `R`, a genuine `hR : frames.start ≤ R` and some `Q`, `x` satisfying every
   clause of `IsCorrection` at the bound `C e^{-κR}`. The literal map of `x` has the original chord ends. Through the
   separate Conditional theorem `retainedFrames_zero_physical_equation`
   (`Pairwise/NativeRestoredStageEquation.lean:72`), that map has vanishing physical residual on the open strip.
4. **`pcref_retained_fit`.** `(retainedCorrection hw hreg hs u v).correction R hR` is a regional zero of exactly the
   `W.restored R hR` (with `W = retainedFrames G φ hw u v`) that the Conditional consumers take.
5. **`pcref_literal`** (private section). `B.nativeChart.sectionMap = B.coefficientSection.equation B.offset` holds
   by rfl, and the centre value of that equation is `B.offset`.
6. Enforced three-axiom guards for checks 1–5 and for `pairCorrection`, `restoredErrorForEvery` and
   `retainedCorrection`.

### 1. Is the Lean the proposed statement, and is it non-vacuous?

Yes.

**The statement.** `PairCorrection` (`Correction/Interfaces.lean:102–112`) reads, in order: `∀ P δ (hw :
StageWeight)` with `AllStripsRegular G φ P hw`; `∀ s ≠ ∅` and every chord triple; `∃ κ > 0`, chosen before the pair;
`∀ u v`; `∃ M > 0, C ≥ 0, r > 0`, chosen before the neck length; `∀ᶠ R in atTop, ∀ hR : (retainedFrames G φ hw u
v).frames.start ≤ R`; `CorrectedAt (… .restored R hR) M r (C e^{-κR})`.

`IsCorrection` (`:63–78`) asks for: the closed ball of radius `r` lies in `B.nativeChart.region`; `(fderiv ℝ
B.nativeChart.sectionMap 0) ∘ Q = id` and `‖Q‖ ≤ M`; `x` lies in that ball, in the region and in `Q.range`;
`sectionMap x = 0` and `‖x‖ ≤ bound`; `x` is the only zero in the ball that lies in `Q.range`.

`Q` is existential for each `R`, so the slice is the range of the chosen right inverse. The restored preglue is the
retained one of `strip-gluing--stage-uniform-frames`. Its section map is literally the restored equation
`B.coefficientSection.equation B.offset` (check 5; `Audit.lean:203–229`).

**The proof** (`Main.lean:129–203`) is sound: κ is `correctionRate`, taken from the error transfer; it depends neither
on the pair nor on the regularity. `retainedInverse_and_estimate` (`RightInverse/Retained/Main.lean:70–80`) supplies
the right inverse and the estimate on the same `B`. `spliceDerivative_hasFDerivAt` gives `fderiv = spliceDerivative`.
The Newton step is `exists_zero_of_remainderEstimateAt` (`Nonlinear/ConsumerFit.lean:46–64`), with `r = min ρ
(1/(4MK+1))` and `C = 2 M Ke`. The two size conditions are checked at `:144–163`.

**Non-vacuity.** `AllStripsRegular` (`StageRegularity/Main/AllStrips.lean:38–43`) is satisfiable through
`mixedRegularityAll` (`:78–83`). The quantifier over pairs is inhabited by the stationary pair at any chord (check 3).
Not shown in Lean: that some stage `s ≠ ∅` has a chord. The earlier referee reports also left this open.

**What is concluded:** a zero `x` of the completed restored equation in the weighted Sobolev chart `W^{1,4}_δ` of the
retained restored preglue. It lies in the tube's coordinate region, is exponentially small, and is unique in the
slice.

**What is not concluded:** smoothness of `B.nativeChart.map x`, its physical equation and its finite energy — these
are the Conditional actions `strip-gluing--stage-smooth-recovery`, `--stage-physical-equation` and
`--stage-finite-energy`, and this conclusion fits their supplied-zero hypothesis exactly (check 4); any common
threshold over pairs; anything at `s = ∅`.

**The retained object is a genuine single choice.** `retainedCorrection := Classical.choice
(nonempty_retainedCorrection …)` (`Main.lean:273–281`) is one definition in `(P, δ, s, chords, u, v)`; its other
arguments are proofs. The structure `RetainedCorrection` (`:212–246`) holds the inverse bound, the constant, the
radius and a threshold `start ≥ frames.start`. For each `R ≥ start` it holds a right inverse and a correction with
`IsCorrection` at the rate `correctionRate`. The property lemmas are at `:293–368`.

**Axiom guards:** `Audit.lean:237–355` has 30 enforced three-axiom guards; the referee's are check 6.

### 2. Is the error transfer right?

Yes. The published Prop (`RightInverse/Interfaces.lean:203–211`, committed) is proved unchanged
(`ErrorTransfer.lean:176–186`).

**The map is unique** (`:56–109`). At `s ≠ ∅` the certificate `OriginalConstruction`
(`OrdinaryStagePreglueEquation.lean:55–70`) can only be the `height` branch; the `base` branch forces `s = ∅`. So the
map is a `PhysicalPreglue` in the single chart `selectedChart G φ P hs middle` (`OrdinaryStagePreglue.lean:98–101`),
which is chosen from the chord alone. The first clause of `PhysicalPreglue` fixes `stripMap m` on the closed strip to
`chordFlowChartPreglue … c.chart R`. Its end clauses fix the two ends (`:104–117`). Together they fix `m` on the
compact square.

**The centre norm does not depend on the auxiliary data** (`:126–158`). `offset =ᵐ e^{δ|s|} Fp(background, 0)`
(`RestoredPreglue.offset_ae`, `:96–99`), where `Fp` is built from the restored preglue's own auxiliary axes.
`CoefficientSection.centreResidual_norm` (`OrdinaryStagePreglueSection.lean:264–270`) holds for every
`CoefficientSection`. It has no Hamiltonian hypothesis on the axes; `hH` is needed only to construct one (`:196`). It
gives `‖Fp(background z, 0)‖ = ‖stripResidual (P.data s) B.map z‖`, which involves only the stage datum. So two
restored preglues with different auxiliary axes have equal centre norms (the referee's independent proof is check 1).
The weight δ must be the same for both, because it enters the norm; in the statement it is.

### 3. The split

**The split is honest.** The per-pair Newton correction is one self-contained construction with its own proved
status. All its hypotheses come from proved nodes, in the shape their theorems conclude. It works on the same retained
witnesses throughout: `retainedFrames`, then `retainedCorrection`.

**It does not close the consumer.** Making the threshold and constants common needs the carrier of required pairs to
be finite, which waits for `strip-compactness` (Open). The base stage is not covered: there is no uniform right
inverse at `∅`, and the error transfer is proved only for `s ≠ ∅`.

**It is not mere evidence for the consumer.** The consumer's remaining step is a different statement with a different
open input. The downstream Conditional actions consume exactly this per-pair zero. Common constants can be obtained
from the per-pair ones: the max of `M` and `C`, the min of `κ` and `r`; for large `R` the zero stays inside the
smaller ball. So the consumer can keep the same retained corrections.

**But the consumer record is wrong as drafted.** It keeps its old statement ("Construct a zero … for each required
selected-stage preglue"), which now overlaps the new action. Its evidence keeps two sentences that become false
("Lean shape RestoredErrorForEvery, … not proved; this transfer is owned by this action"). The remaining obligations
are put in an appended "This action keeps: …" list, which the node policy rules out. M2–M4 fix this.

**Arrows.** The consumer now takes the stages `s ≠ ∅` through the new action. `uniform-right-inverse--proper-stage`
covers only `s ≠ ∅`, so its direct arrow to the consumer supplies nothing (L1: remove it).
`preglue-error--proper-stage`, `nonlinear-estimates--proper-stage` and `strip-gluing--stage-uniform-frames` also
cover `∅`. Keep their direct arrows only while the base stage stays in the consumer's scope, and say so (M3). Keep
`mixed-regularity`, `strip-gluing--stage-preglue`, `strip-compactness` and `ordinary-stage-data--chord-finiteness`.
The new action should also list `mixed-regularity` (L2). Its statement's hypothesis is that node's conclusion, as in
the record of `uniform-right-inverse--proper-stage`.

**Title and record for the new action.** Keep the drafted title, statement, assumptions and evidence, with M1 and L5
applied. Inputs: `preglue-error--proper-stage`, `strip-gluing--stage-uniform-frames`,
`uniform-right-inverse--proper-stage`, `nonlinear-estimates--proper-stage`, and `mixed-regularity` (L2).

### 4. The disc-face-index note

**Accurate in substance.** Verified: `face-pregluing`, `--disc-residual` and `--disc-corrections` are Open; their
only file, `NativeInterface/V2/Gluing.lean` (71 lines), defines only `frameJetChange` and `NativeEndGluingAcceptance`.
No proved action states a class identity for disc-face smoothings. The index arithmetic is supported by
`nativeSelectedStage_chart_index_sub_eq_maslov` (`Pairwise/NativeSelectedStageRelativeIndex.lean:51–60`), for any two
strips with the same ends; `chordStationaryStrip_polygonClass_zero` (`Floer/HamiltonianStationaryClassCore.lean:94`);
`mixedStageClosedDeterminantMaslov_disc` (`Pairwise/MixedStageDiscClassDifference.lean:132`). The stationary proof
conjugates the linearization to an invertible model (`StageRegularity/Stationary/Main.lean:107`, `:235`) but exports
only surjectivity (`:256`). The Lean shapes in `DiscFaceIndex/Interfaces.lean:83–137` are statements only.

**Overstated or omitted:** the node's scope is "Q=S or selected P(s)"; the note covers only `P(s)` without saying so,
and drops the survey's caveat about the S weight (M5). "gives retained index two" states an unformalized derivation
as fact (L3). The Open `capped-weights--proper-stage-controls` states the same class identity for compactness
sequences, not for correction smoothings, and could be named (L4).

### 5. Required changes

**M1 (new action, assumptions).** Replace "The base stage is not covered (no right inverse there)." by "The base
stage ∅ is not covered: no node supplies a uniform right inverse there (uniform-right-inverse--proper-stage covers
only s ≠ ∅; an inverse at ∅ would need mixed-regularity--base-stage), and the error transfer restoredErrorForEvery is
proved only for s ≠ ∅."

**M2 (consumer, statement).** Replace by: "For the selected member P and its weight δ, choose one eventual neck
threshold and one rate, inverse bound, constant and radius, common to the complete finite carrier of required
matching broken pairs, past which every required selected-stage preglue has a zero of its original restored-offset
completed equation with these constants; at the stages s ≠ ∅ these zeros are the retained corrections of
strip-gluing--stage-pair-correction."

**M3 (consumer, assumptions).** Replace by: "Use the same P(s), original weight, full ends and complete finite
broken-pair carrier (finite by strip-compactness and ordinary-stage-data--chord-finiteness). At the stages s ≠ ∅ keep
the corrections retained by strip-gluing--stage-pair-correction unchanged; only the threshold and the constants
become common. Whether the base stage ∅ is required is undecided; if it is, its pairs need a uniform right inverse at
∅ (mixed-regularity--base-stage), which no node owns, and an error transfer at ∅; the direct inputs
preglue-error--proper-stage, nonlinear-estimates--proper-stage and strip-gluing--stage-uniform-frames are kept for
that case."

**M4 (consumer, evidence).** Replace the whole evidence (the previous record is preserved in the history file). New
text: "At the stages s ≠ ∅ the correction of each matching broken pair is strip-gluing--stage-pair-correction
(Formalized; pairCorrection and the retained corrections retainedCorrection, StageGluing/Correction/Main.lean): the
error bound transferred to the retained restored preglue (restoredErrorForEvery), the uniform right inverse and the
nonlinear estimate on that same preglue, and the Newton step. Its rate depends on the stage and the chord triple, its
bound, constant, radius and threshold on the pair; making them common needs the finiteness of the carrier of required
pairs (strip-compactness, Open). No smoothness, physical finite-energy or collar conclusion is included."

**M5 (disc-face-index note).** After "The base stage has no retained section." add: "This covers the stages P(s),
s ≠ ∅ only. For Q = S the same bookkeeping would use the trine-height relative and chain index theorems, whose
weights are chosen by separate existential statements; whether the accepted S weight lies below them is unchecked."

**L1 (consumer, inputs).** Remove the input `uniform-right-inverse--proper-stage`.

**L2 (new action, inputs).** Add `mixed-regularity`.

**L3 (disc note).** Replace "the relative index formula of local-index-gluing--proper-stage gives retained index
two" by "the relative index formula of local-index-gluing--proper-stage would give retained index two (survey
argument, not formalized)".

**L4 (disc note).** Add: "The Open capped-weights--proper-stage-controls states the same class identity for
compactness sequences at proper-stage first-disc faces, not for the smoothings of a correction family."

**L5 (new action, statement and evidence; report text).** Statement: replace "has a zero x in the coordinate region
of its tube with ‖x‖ ≤ C·e^{−κR}; …, x lies in the range of Q, and x is the only zero" by "has a zero x in the closed
ball of radius r, in the coordinate region of its tube and in the range of Q, with ‖x‖ ≤ C·e^{−κR}; …, and x is the
only zero". Statement: replace "One such correction is retained for each pair and each large R." by "For each pair
one choice of these constants, a neck threshold and, for every neck length past it, such Q and x is retained."
Evidence: replace "holds for every restored preglue of the pair and neck" by "holds, at every stage s ≠ ∅, for every
restored preglue of the pair and neck". Report text: add "at the stages s ≠ ∅" to "the error bound holds for every
restored preglue".

**L6 (optional docstrings).** `Correction/Interfaces.lean:9, 93` name the action
`strip-gluing--stage-completed-correction`; after the split it is `strip-gluing--stage-pair-correction`. Record
wording suffices; no Lean change is required.

---

### Applied by the coordinator (not part of the referee's report)

- M1–M5 and L1–L5: applied with the referee's wording in the record change.
- L6: not done (optional; a docstring edit would force a rebuild of the folder). The records name the new action.


---

## Survey (not refereed): local-index-gluing--disc-face-index

Source: `research/agents/weight_actions/correction/plan_disc/PLAN.md`

## Survey: `local-index-gluing--disc-face-index` ("Compute the minimal-disc smoothing index") — agent `dfs`, 5 Dec 2026

Bound to `origin/main` = `1ac87c8`. Survey only; no proofs. Compiled statement file:
`JainFirst/Unconditional/DiscFaceIndex/Interfaces.lean` (strict `leanq.py build`, exit 0; log `dfs_build_interfaces.log`).

### Verdict

**Not closable now.** The index arithmetic needs no linear gluing theorem: everything numerical is already proved
or is a short corollary of proved code. The obstruction is geometric and lies upstream: there is **no Lean object
for a "genuine native smoothing supplied by the correction family"**, and the one property of such a smoothing that
the index needs — its original integral class equals the stationary class plus the attached disc class — is not the
conclusion of any proved node (nor of any Open node in the current graph). `face-pregluing`,
`face-pregluing--disc-residual`, `face-pregluing--disc-corrections` are Open and define nothing;
`NativeInterface/V2/Gluing.lean` contains only the collar contract `NativeEndGluingAcceptance`. The only "disc
correction" type in the code is `NativeTrineDiscCorrection` (`Floer/MinimalDiscTrineLocalRegularity.lean:100`), an
abbreviation for a local chart map, not a strip family.

The node's current `needs` (`disc-index`, `strip-fredholm`, `round-minimal-disc-charts`) do not fit the route that
works: `disc-index` (disc Riemann–Roch) and `strip-fredholm` are not used at all; the route uses
`local-index-gluing--proper-stage`, `mixed-regularity` (stationary clause), `mixed-regularity--selected-physical-section`
and a class identity that must come from the correction family.

### What the statement means in the code base (P(s), s ≠ ∅)

* Datum/weight/section: a member `P : OrdinaryStageFamily G φ axes F aL`, `hw : StageWeight G φ P δ`, `hs : s ≠ ∅`;
  the retained full derivative of a strip `g` is `fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0`
  (= `.linearization` by `.hasFDerivAt.fderiv`), exactly as in `degree-energy-bound` and
  `local-index-gluing--proper-stage`.
* Face (`FaceRealization`/`RepresentsStationaryBubble`, `NativeInterface/V2/Boundary.lean:473–510`): arity one, a
  chord `z`, the stationary main with ends `[z, z]` and energy 0, and a disc representing an element of the
  Maslov-two evaluation fibre at `z(0)` (lower label) or `z(1)` (upper label). In graph terms the main is
  `chordStationaryStrip (P.data s) z : Strip (P.data s) z z` (`Floer/HamiltonianStationaryStripCore.lean:54`, unique
  by `chordStationaryStrip_unique`), with `polygonClass = 0` (`Floer/HamiltonianStationaryClassCore.lean:94`). The disc
  fibres are `MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (mixedStageDiscMaslov G φ none) ⟨z(0),_⟩`
  resp. `(mixedStageDiscMaslov G φ (some s)) ⟨z(1),_⟩`: exactly the fibres of `round-minimal-disc-charts`
  (`Floer/GraphVertexDiscEndpointCoverage.lean:48`, `Floer/GraphStageDiscEndpointCoverage.lean:83`), and exactly the
  Maslov normalization of the relative index formula (`Pairwise/MixedStageDiscClassDifference.lean:122,132`). So
  "the disc has Maslov two" is literally the fibre's subtype condition; the raw n+2 / one-marked n / endpoint-onto data
  of `DiscEndpointChart` are not needed for the index.
* A smoothing is (would be) an actual `g : Strip (P.data s) z z` produced by the correction family.

### Can it be done without a gluing theorem? Yes, given the class identity

`ind(g) − ind(c₀) = Maslov(class g − class c₀)` is `nativeSelectedStage_chart_index_sub_eq_maslov`
(`Pairwise/NativeSelectedStageRelativeIndex.lean:51`, node `local-index-gluing--proper-stage`), valid for ANY two
actual strips with the same ends. With `c₀ = chordStationaryStrip`, `class c₀ = 0`, and
`class g = PolygonClass.disc (K s) side B`, the right side is `mixedStageDiscMaslov … B = 2`
(`mixedStageClosedStripDifference_val_eq_native` :105, `mixedStagePairClassMap_disc_lower/upper` :60/:80,
`mixedStageClosedDeterminantMaslov_disc` :132; the packaged form with a finite disc family is
`nativeSelectedStage_chart_index_eq_principal_add_boundary_maslov`, `Pairwise/NativeSelectedStageBubbleIndex.lean:114`,
whose artifact is not built). Together with `ind(c₀) = 0` this gives `ind(g) = 2`. Equivalent energy form:
`E(g) − E(c₀) = π(ind g − ind c₀)` (`nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub`,
`NativeSelectedStageFixedIndexEnergy.lean:160`) and `E(c₀) = 0`, so `ind g = 2 ⇔ E(g) = 2π ⇔ |E(g) − 2π| < π`.
Either way a geometric property of the smoothing (its class, or its energy to within π) is required.

`ind(c₀) = 0` is NOT yet a proved statement: `stationaryRetainedRegular` (`StageRegularity/Stationary/Main.lean:256`,
node `mixed-regularity`) exports only surjectivity. Its proof (`surjective_linearization_of_not_nonstationary`, :78)
shows `C.linearization ∘ e = t ∘ M` with `e, t` continuous linear equivalences (`FrameConjugacy`,
`StageRegularity/Interfaces.lean:365–369`) and `M = stripConstantPrincipal …` invertible; so invertibility, hence
index 0 (`gz_index_eq_zero_of_isInvertible`, `Polygon/Caps/Degree/Gluing/Assembly.lean:55`), follows by re-running
that proof with the stronger conclusion.

### Exact Lean statements (compiled as Props in `JainFirst/Unconditional/DiscFaceIndex/Interfaces.lean`)

* `StationaryRetainedIndexZero G φ` — every stationary strip of every stage `s ≠ ∅` has retained index 0.
* `LowerDiscFaceClassIndexTwo G φ` / `UpperDiscFaceClassIndexTwo G φ` — for every `P, δ, hw, s, hs`, chord `z`,
  fibre element `a` (lower: `LowerFaceFibre G φ z`; upper: `UpperFaceFibre G φ z`) and `g : Strip (P.data s) z z`:
  `g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass + PolygonClass.disc (K s) side a.1.val →
   (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2`.
* Target shape for a supplied family `smoothing : T → Strip (P.data s) z z`: `DiscFaceIndexFor G φ P hw hs smoothing`
  (`∀ t, index = 2`), with the missing input `LowerDiscFaceSmoothingClass` / `UpperDiscFaceSmoothingClass`
  (`∀ t, class (smoothing t) = stationary class + disc class`).

The action proper would be `DiscFaceIndexFor … (genuineSmoothing …)` where `genuineSmoothing` is the (nonexistent)
correction family of `face-pregluing--disc-corrections`. Hypothesis sources: `P`, `δ`, `hw` — `ordinary-stage-data`,
`mixed-regularity--selected-weight`; `selectedSection` — `mixed-regularity--selected-physical-section`
(`SelectedSection/Main.lean:95`); fibres — `round-minimal-disc-charts`; relative index — `local-index-gluing--proper-stage`;
stationary onto — `mixed-regularity`. The class identity has no source.

### Packages

| # | Package | Content | Size | Status |
|---|---------|---------|------|--------|
| A | `StationaryIndexZero.lean` | copy of the stationary conjugacy proof concluding `IsInvertible`, then index 0 | ~250 lines | closable now, one short session |
| B | `ClassIndexTwo.lean` + `Audit.lean` | both sides of `…DiscFaceClassIndexTwo` from A + relative index + disc Maslov; enforced axiom guards | ~150 + ~60 lines | closable now (same session as A) |
| C | disc preglue family | definition of the actual marked preglue of (stationary main + Maslov-two disc) on the retained framed family, original ends/labels | large; = `face-pregluing` | Open, unclaimed |
| D | disc corrections | Newton correction at the face, residual and inverse inputs | large; = `face-pregluing--disc-corrections` (+ `--disc-residual`) | Open, unclaimed |
| E | disc class addition | `class(corrected smoothing) = class(stationary) + class(disc)` for the SAME family: preglue chain computation (templates: R51 signed-square sewing `TrineSpatialGluingClass*`, `NativeStripBoundaryScaleDiscClass`, `TrineHeightCriticalClassConservation`) plus invariance under the C⁰-small correction | ~1,500–3,000 lines after C/D exist | no node; should be added |
| F | assembly | `DiscFaceIndexFor` for the genuine family from B + E | ~50 lines | after E |
| S | local trine S | same bookkeeping with `exists_trineHeight_family_uniform_bubbledChain_index` (`TrineHeightBubbledChainIndex.lean:78`, artifact not built), `exists_trineHeight_family_uniform_stationary_index_zero` (`TrineHeightDiagonalIndexEnergy.lean:71`), `trineNativeBoundaryMaslov` (`TrineHeightCriticalDiscIndex.lean:58`); index is the ∃-realization `TrineSpatialSectionHasIndex u T δ m` with certified transports | ~300 lines + the S analog of C–E | the weight caveat below must be resolved first |

A + B (+ S bookkeeping) ≈ 500–700 lines: one agent, one session. They do NOT close the action; they are its
"class ⇒ index" half. C–E are the real work and are not doable in one or two sessions (≫ 1,500 lines, three Open
upstream actions, no definitions).

### Hardest missing piece

The definition of the genuine disc-face smoothing family and its class identity (E). The existing statement of
`face-pregluing--disc-corrections` ("solve the original physical equation … original boundary/end conditions and
finite original energy") carries no class clause, so even after it is proved nothing supplies the class. Recommended
structure (for the coordinator, not done here): add a node analogous to `strip-gluing--stage-class-addition` /
`strip-gluing--trine-class-addition` ("the original integral class of each genuine disc-face correction equals the
stationary class plus the original disc class", needs `face-pregluing--disc-corrections`), make it an input of
`local-index-gluing--disc-face-index`, and replace the unused needs `disc-index`, `strip-fredholm` by
`local-index-gluing--proper-stage` and `mixed-regularity` (and their S analogs). Note the S recovery theorem
`exists_trineHeight_family_uniform_recoveryNativeIndex` (`TrineHeightGluingNativeIndex.lean:91`) also takes the class
identity `hClass` as an input, supplied there by the proved `strip-gluing--trine-class-addition`: same pattern.

### Scope caveats

* P(∅): `selectedSection` exists only for `s ≠ ∅`; a disc face at the base stage has no retained section. Base-stage
  native analysis is `mixed-regularity--base-stage` (Open) and the untracked `JainFirst/Pairwise/NativeBaseStage*`
  sources of another session. If base-stage disc faces are required, they are outside packages A/B.
* S weight: the S relative/chain-index theorems each choose their own `κ` (∃ κ before the datum). The accepted S weight
  `δ` of `local-index-gluing--trine-exact-recovery-index-two` was chosen below the `κ` of
  `exists_trineHeight_family_uniform_recoveryNativeIndex`, not necessarily below the `κ` of the bubbled-chain or
  stationary-index theorems; independent existential weights may not be identified (rules, `strip-fredholm`
  assumptions). Package S must either reuse `TrineSpatialFiniteChainIndexAdditivity D δ` at the accepted δ or reselect
  the weight below the minimum — to be checked before any S work.
* Same witnesses: the smoothings must be `Strip (P.data s) z z` of the same `P`, and the index must be read at
  `selectedSection G φ P hw hs` of the same `hw`, `hs`; no fresh chart, no translation slice (full index, the
  stationary main is not sliced).

### Collision risks

* No lane claims `face-pregluing*`, `collar-coverage--disc-*` or this action except the present scoping row (Claude,
  5 Dec 14:15, `blueprint/coordination.md`). Last commit on `NativeInterface/V2/{Boundary,Gluing,Analysis}.lean`:
  `95310c4` (publication prep); no active work.
* The Claude stage-gluing lane (`JainFirst/Unconditional/StageGluing/{Frames,Nonlinear,RightInverse,Correction}`,
  claim of 5 Dec 14:15) builds the broken-pair preglue/correction for P(s) on the retained framed family. Packages
  C/D for the disc face would reuse its framed family, right inverse and nonlinear estimate; they should be planned
  with that lane, not in parallel files.
* `strip-gluing--stage-class-addition` (Open, unclaimed) is the strip–strip analog of E; a disc-class package and a
  stage-class package would share the chain-level sewing machinery.
* Packages A/B touch only read-only inputs (`StageRegularity/Stationary`, `NativeSelectedStageRelativeIndex`,
  `MixedStageDiscClassDifference`), last changed in `25fd0c3`, `e6fd912`, `7f285c6`; no other lane edits them.
* Codex lanes own the graph-disc endpoint sources (`Floer/Graph*Disc*`); A/B only read their fibre types.
* Base-stage: untracked `NativeBaseStage*` files of another session (see P(∅) caveat).

### Earlier assessment

`research/agents/disc_face_index_gap/REPORT.md` (4 Dec) reached the same obstruction before
`local-index-gluing--proper-stage`, `round-minimal-disc-charts` and the stationary regularity were proved; since then
the index half (A/B) has become a short corollary, and the obstruction has narrowed to the smoothing family and its
class identity.
