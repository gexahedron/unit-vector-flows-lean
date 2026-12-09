# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: uniform-right-inverse--proper-stage

Source: `research/agents/weight_actions/inverse/referee/REPORT.md`

## Statement referee report: `uniform-right-inverse--proper-stage` on the retained framed family

Referee agent `urref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

**Verdict: ACCURATE WITH WORDING.**

- The Lean proves exactly the proposed statement, it is non-vacuous, it follows the standard gluing route, and it
  uses no hypothesis beyond the graph data.
- One record sentence about the base stage should be reworded (M1). Everything else is L.
- No Lean or docstring change is required.

### What was checked

**Build receipts.** There are 31 modules under `JainFirst/Unconditional/StageGluing/RightInverse/Retained/` (5,995
lines). Every module has a `leanq build` receipt: warnings as errors, exit 0, source hash equal to the current file,
artifact hash equal to the current `.olean`. Three `.olean` files are older than their sources by mtime only (the
11:25 checkout sync); their hashes match. There is no `sorry`, `axiom`, `native_decide`, `admit` or `unsafe` anywhere
in `RightInverse/`.

**The referee's check.** File: `research/agents/stage_gluing/referee_uri/urref_Check.lean`. Build:
`leanq.py check … --agent urref --memory-mb 8192` (`lean -DwarningAsError=true`), exit 0 in 29.9 s, receipt 13:11:29,
source sha256 `1dc09144…b0fb9b`. The log `research/agents/stage_gluing/referee_uri/urref_check.log` contains only
`exit 0`. It proves the following.

1. **`urref_retained_fderiv`.** For `B = (retainedFrames G φ hw u v).restored R hR`:
   `B.nativeChart.sectionMap = B.coefficientSection.equation B.offset` (by rfl);
   `HasFDerivAt B.nativeChart.sectionMap (spliceDerivative B) 0`;
   `fderiv ℝ B.nativeChart.sectionMap 0 = spliceDerivative B`.
2. **`urref_action_fderiv`.** The closing theorem with the operator written as `fderiv ℝ B.nativeChart.sectionMap 0`,
   source `StripW1p δ B.nativeChart.planes 4`: first `∃ M > 0`, then `∀ᶠ R`, then a `Q` with `D ∘ Q = id` and
   `‖Q‖ ≤ M`.
3. **Non-vacuity.** `urref_nonvacuous_member`: for generic axes, a weight of every member and a member `P₀`, the
   member given by `mixedRegularityAll` (equal to `P₀` off the height stages) is regular and has the uniform right
   inverse at every stage `s ≠ ∅` and every pair. `urref_nonvacuous_order`: the same along the whole order of
   choices: generic axes exist for `Nonempty E`, a cap, any selector of the accepted shape, the class is nonempty for
   `0 < εL < π`, then the member.
4. **Consumer assembly.** `urref_consumer_assembly`: from `retainedInverse_and_estimate` and an error bound
   `e(R) → 0` for the retained restored preglues (a hypothesis, not proved), the literal restored equation of the
   retained restored preglue has a zero in its coordinate region for all large `R`. The Newton step is
   `Nonlinear.exists_zero_of_remainderEstimateAt`. `urref_consumer_of_errorTransfer`: the same, with
   `RestoredErrorForEvery G φ` (`RightInverse/Interfaces.lean:203–211`; stated, **not proved**) as the only extra
   hypothesis. So the error transfer is the one missing input of the Newton step at a fixed pair.
5. **Enforced three-axiom guards** (`[propext, Classical.choice, Quot.sound]`) for `retainedUniformRightInverse`,
   `retainedInverse_and_estimate` and the five package theorems; `retainedUniformRightInverse_of_readback`,
   `exists_retainedRightInverse_of_patches`, `exists_cutoffComparison_of_patches`; `exists_neckChart_invertible`,
   `NeckChart.exists_rightInverse`, `uniformRightInverseProperStage_of_retained`; the engine
   `exists_uniform_fixedWeight_nativeSplice_rightInverse` and `exists_stripDirectional_rightInverse`;
   `Exterior.surjective_linearization_transfer`, `Exterior.isFredholm_sectionDirectional`,
   `Exterior.retainedFrames_axes_eq`; all six of the referee's own checks.

### 1. Is the Lean what the statement says, and is it non-vacuous?

Yes.

- **The statement.** `RetainedUniformRightInverse` (`Retained/Interfaces.lean:118–127`) says: for every `P`, every
  `δ` with `hw : StageWeight`, `AllStripsRegular G φ P hw`, every `s ≠ ∅`, every chord triple and every pair
  `(u, v)`; `∃ M > 0, ∀ᶠ R in atTop, ∀ hR : (retainedFrames …).frames.start ≤ R,
  HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M`. `M` is chosen before the threshold, per pair.
  `retainedFrames` depends on `hw` only through a proof of a Prop (`Frames/Main.lean:90–98`), so the family is
  determined by `(P, δ, u, v)`.
- **The right inverse.** `HasRightInverseLE` (`RightInverse/Interfaces.lean:150–158`) asks for a bounded
  `Q : StripLp 4 →L StripW1p δ (restoredPlanes B) 4` with `spliceDerivative B ∘ Q = id` and `‖Q‖ ≤ M`. This is a
  genuine right inverse with a genuine norm bound.
- **The operator.** `spliceDerivative` (`:112–126`) is the spatial linearization of `B`'s coefficient section, from
  the weight-δ completion on `restoredPlanes B` (`:98–107`: the brane tangent planes along the straightened literal
  core, read in `B.transport`) to `L⁴`. For the retained object it is the actual derivative at the centre of the
  literal restored equation (`OrdinaryStagePreglueEquation.lean:84–111`; check 1, and
  `RightInverse/Assembly.lean:44–52`).
- **The closing theorem.** `retainedUniformRightInverse` (`Retained/Main.lean:58–62`) takes only `G` and `φ`.
- **The regularity hypothesis.** It is satisfiable: check 3, via `mixedRegularityAll`
  (`StageRegularity/Main/AllStrips.lean:78–83`). It is genuinely used: `Exterior/Onto.lean:99–131`.

### 2. Are the package statements honest and the chain complete?

Yes. None of the package statements can be satisfied trivially, none is false-but-unused, and all are used.

**The package statements.**

- **`PatchComparison`** (`Retained/Interfaces.lean:139–197`). The defect (`:193–197`) is measured against
  `stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hR)) δ`. That is the symbol of `spliceDerivative`
  (`spliceDerivative_eq`, `RightInverse/Assembly.lean:55–64`), compared with the named model symbol at the shifted
  point. The defect is `≤ ε` eventually for every `ε`, so it really tends to zero. `toWhole ∘ fromWhole = id` on the
  patch (`:187–188`) and the plane `MapsTo` clauses rule out degenerate maps. The bounds are structure fields, so
  they are fixed before `R`.
- **`ExteriorModels`** (`:204–218`). The models are `CompletedPhysicalSection G φ W.axes u δ` and the same for `v`,
  with `left.frame = W.left` and `right.frame = W.right`. These are the actual strips with exactly the retained
  certified transports. They are built by `exists_completedPhysicalSection_with_frame` (`Exterior/Models.lean:79–94`),
  which runs the construction of `mixed-index--physical-section` (`MixedStageCompatibleCoreSpatialSection.lean:85`)
  on the prescribed transport.
- **`NeckChart`** (`:251–268`). It is a chart centred at the middle chord with the brane images and the round
  principal part. `exists_neckChart_invertible` (`Assembly.lean:51–60`) takes it from the second clause of
  `HeightChordAdmissible`, invertible at `δ`. `NeckChart.exists_rightInverse` (`:64–78`) applies
  `stationary_smoothWeightSplice_isInvertible`. `MiddleComparison` holds for every neck chart.
- **`ExteriorComparison`** (`:335–344`) has no `s ≠ ∅` hypothesis. It is proved at every stage, which is stronger
  than needed and harmless.
- **`ZerothReadbackWithResidual`** (`:358–395`) is the published readback identity without its zero-residual
  hypothesis, plus the exact correction term. It is proved at `Readback/Main.lean:56`.

**Cut-off assembly** (`Assembly.lean:85–213` and `:218–271`). The patches `s < −R/16`, `|s| < 7R/16` and `s > R/16`
(`SpatialSpliceThreeFrames.lean:36–37`) cover the line. Each overlap has width `6R/16`, and the cut-off supports lie
inside the patches (`:46–62`). `exists_threeStripFibreMaps` gives fibre maps with `Σ b_i c_i = id` and bounds fixed
before `R`. The commutator is controlled by `norm_threeStripSource_cutoff_symbol_defect`
(`StripThreePieceDefect.lean:47–60`): the defect is at most `ε/2 + (64·cutoffDerivativeBound/R)·m₀`, which becomes
`≤ ε` once `R ≥ max 16 (2Km₀/ε)` (`Assembly.lean:176–186`). The engine
(`StripFixedWeightAsymptoticSplice.lean:37–90`) is a Neumann series followed by the smooth-weight conversion. Its
inverse is transported to `spliceDerivative` at `Assembly.lean:268–271`.

**Exterior right inverses.**

- **Onto at δ.** `surjective_linearization_transfer` (`Onto.lean:46–95`) applies `frameConjugacy` twice through one
  auxiliary tube of the same core. This uses `W.axes = a` (`Geometry.lean:101–109`, from the antipode argument at
  `:51–98`).
- **Why a right inverse exists at the directional weight ∓δ.** `exists_stripDirectional_rightInverse`
  (`StripDirectionalGauge.lean:304–327`) works as follows: the directional operator intertwines the weight-δ
  operator through source and target maps; the target map has dense range; Fredholmness makes the range closed, so
  the operator is onto, and a right inverse follows. The signs are consistent: the left piece sees the weight
  `e^{δR}e^{−δσ}`, i.e. `a' = −δ`, as used at `Comparison/Main.lean:154–159`.
- **The Fredholm input is genuine.** `isFredholm_sectionDirectional` (`Directional.lean:64–216`) uses the parametrix
  criterion with end frames on the certified transports; end models invertible at `±|a'| ≤ δ`, from `StageWeight`;
  `C¹` decay moved into that chart (`exists_stageEnd_geometry`, `Geometry.lean:119–201`).

**Middle comparison on the window** (`Middle/Main.lean:50–235`). The comparison map is the inverse of the rotation
chart transition of the retained core and transport. The constants are fixed before `R`: `η₀` and `Bc` from
compactness of the frame class at `Λ = W.frames.bound` (`Middle/Compact.lean:67`, `Pointwise.lean:104`); `BA`, `ρA`,
`ρr` from the chart alone. `middle_defect_le` (`PointDefect.lean:48–108`) bounds the defect by
`Bc‖J_ψ(w)−J_ψ(0)‖ + const·‖Dw‖`, where `w` is the chart coordinate of the straightened preglue. It uses
`ZerothReadbackWithResidual` at every point of the patch. The correction term is `O(‖Dw‖)`. So the proof does **not**
use that the preglue solves the equation on the plateaus. Smallness holds uniformly on the whole patch
(`eventually_rawCore_small`, `Small.lean:188–301`): on the window `|s| ≤ 1`, from `exists_weightedPhysicalPreglue`
(`OrdinaryStagePreglueResidual.lean:62–91`: `‖η‖+‖Dη‖ ≤ Ce^{−κR}`); on the plateaus, from the end decay
`exists_matchingTailC1` of `u` and `v`. The bound is therefore uniform in `R`.

**Exterior defect** (`Comparison/Main.lean:117–224`, `Patch.lean:49–190`). On `s ≤ −1` the retained core is the
translate of `u`, and the transport is `W.left` translated times `leftAlign R` (`:74–92`); the right side is
symmetric. The coefficients are exactly conjugate under that alignment. The only defect is the weight term, at most
`δ/s² ≤ δ(16/R)²`.

**The chain is complete.** `retainedUniformRightInverse_of_readback` (`Assembly.lean:326–332`) needs exactly X, D, B,
C1 and C1⇒C2, and all five are proved.

### 3. Is the route the standard one?

Yes. It is standard Floer gluing: right inverses of the two exterior pieces from their regularity, moved to the
directional weights; an invertible neck model, because δ lies below the end gap; a cut-off splice of the three model
inverses; comparison defects that tend to zero; a Neumann series. The manuscript only says "Breaking and gluing"
(`s2_flows_bridgeless_graphs.tex:1341`), so this is its route. The comparison maps adapt to the family as built and
use no smallness of the transport derivative on the window. Nothing departs from what the correction needs:
`exists_unique_zero_in_slice` accepts any bounded right inverse of the actual derivative on the same `B`.

### 4. Honesty of recording the action as proved; scope; arrows; other edits

**Status.** Recording the action as proved is honest under the node policy: it is one statement about the same
retained data. The three steps the committed record assigned to this action are all done: models on prescribed
frames, the identification of the axes, and the inverses through a frame change. `retainedInverse_and_estimate` is
presented as a consumer-fit corollary, not as a second conclusion.

**Scope.** The statement says "every stage s ≠ ∅", which matches the Lean exactly. The proposed sentence "no
retained sections exist there" is misleading. The retained framed family of `strip-gluing--stage-uniform-frames`
does exist at ∅; what is undefined at ∅ is the retained completed section `Cᵤ`. The sentence should also say that no
node owns a base-stage inverse (M1).

**`needs`.** Keep the four committed inputs: `mixed-regularity` (the hypothesis, and `frameConjugacy`);
`strip-gluing--stage-uniform-frames` (`retainedFrames`, the certified transports, the spliced form,
`UniformlyFramed`); `strip-gluing--stage-preglue` (`OriginalConstruction`, `selectedChart`, `exists_matchingTailC1`,
`exists_weightedPhysicalPreglue`); `preglue-error--proper-stage` (`RestoredPreglue`, `CoefficientSection`). Adding
`mixed-regularity--selected-weight` is **required**. The proof uses its conclusions directly: the invertible end
model at the middle chord, for the neck (`Assembly.lean:59`); the end charts invertible at `±|a'|` and the `C¹`
decay; `0 < δ`. `mixed-regularity--selected-physical-section` is **not required**. Only its object `Cᵤ` is used, and
only as the subject of mixed-regularity's conclusion. `mixed-index--physical-section` is optional (L7). Its
construction builds the exterior models, and it is already an ancestor through
`selected-weight → mixed-index--fredholm-derivative`.

**Consumer note.** It is accurate and nothing is overstated. `retainedInverse_and_estimate` (`Main.lean:70–86`)
gives `M`, `ρ` and `K` before `R`, on the same `B`. Its "what remains" list is correct but omits two routine items
(L5): the Newton lemma takes `fderiv ℝ B.nativeChart.sectionMap 0`, while the inverse is of `spliceDerivative B`
(they are equal, but no public lemma states it; it needs `import all JainFirst.Pairwise.OrdinaryStagePreglueEquation`,
as in check 1); the finite carrier also uses `ordinary-stage-data--chord-finiteness`.

**Other edits.** `files` drops `RightInverse/Assembly.lean`, which the proof uses (`spliceDerivative_hasFDerivAt`,
`_eq`, `spliceCoefficient_ds`, `exists_rightInverse_congr`) (L3). Evidence item (4) mentions "the preglue solves the
equation on the plateaus", which the proof does not use (L1). "off the neck" in item (2) is vague (L2). The `checks`
text for `spliceDerivative` says "the retained tube", but the definition is for any restored preglue (L4). In the
change description, the "it" in "With the nonlinear estimate it holds…" is ambiguous (L6).

### 5. Verdict: ACCURATE WITH WORDING

No Lean or docstring change is required.

**M1** (assumptions). Replace "The base stage is not covered: no retained sections exist there and an inverse at ∅
would need mixed-regularity--base-stage." with "The base stage is not covered: the regularity hypothesis concerns the
retained completed physical sections of mixed-regularity--selected-physical-section, which are defined only at the
stages s ≠ ∅ (the retained framed family of strip-gluing--stage-uniform-frames does exist at ∅); an inverse at ∅
would need mixed-regularity--base-stage, and no node owns it (open decision recorded in
strip-gluing--stage-completed-correction)."

**L1** (evidence, item (4)). Replace "on the plateaus the preglue solves the equation and smallness comes from the
end decay of the two strips, on the window |s| ≤ 1 from the exponential smallness of the chart coordinate of the
preglue; the bounds on the chart transition are uniform in the neck length." with "the comparison map is the inverse
of the rotation chart transition of the retained core and transport; with the readback of (3) at every point of the
patch the defect is bounded by ‖J_ψ(w) − J_ψ(0)‖ and ‖Dw‖, w the chart coordinate of the straightened preglue, which
tend to zero uniformly on |s| < 7R/16: on the plateaus 1 ≤ |s| < 7R/16 by the end decay of the two strips, on the
window |s| ≤ 1 by the exponential smallness of the chart coordinate of the preglue; the bounds on the chart
transition are fixed before the neck length by compactness of the frame class at the jet bound of the family."

**L2** (evidence, item (2)). Replace "off the neck the splice derivative" with "on the patches s < −R/16 and
s > R/16 the splice derivative".

**L3** (files). Add `RightInverse/Assembly.lean`.

**L4** (checks, `spliceDerivative`). Replace "Definition: the spatial linearization of the retained tube, the
derivative at the centre of the restored equation." with "Definition: the spatial linearization of the coefficient
section of a restored preglue B, from the weight-δ completion on restoredPlanes B to L⁴; it is the derivative at the
centre of the restored equation (spliceDerivative_hasFDerivAt)."

**L5** (consumer note). Replace "What remains for the Newton step at the stages s ≠ ∅: the transfer of the error
bound of preglue-error--proper-stage to the retained restored preglue (owned by this action) and the size conditions;
then the common threshold over the finite carrier (strip-compactness)." with "What remains for the Newton step at
the stages s ≠ ∅: the transfer of the error bound of preglue-error--proper-stage to the retained restored preglue
(owned by this action; Lean shape RestoredErrorForEvery, not proved), then the size conditions and the
identification of spliceDerivative B with fderiv ℝ B.nativeChart.sectionMap 0, which
exists_zero_of_remainderEstimateAt takes (routine: spliceDerivative_hasFDerivAt; both checked in the referee's
compiled assembly); then one common threshold and bound over the finite carrier of pairs (strip-compactness,
ordinary-stage-data--chord-finiteness), since the bound and the threshold depend on the pair."

**L6** (change description). Replace "With the nonlinear estimate it holds on the same restored preglue." with
"Together with the nonlinear estimate on the retained family, the inverse holds on the same retained restored preglue
(retainedInverse_and_estimate)."

**L7** (optional). Either add `mixed-index--physical-section` to the inputs, or in evidence item (1) replace
"completed physical sections of the two strips whose frames are exactly the retained certified transports" with
"completed physical sections of the two strips, built by the construction of mixed-index--physical-section on the
retained certified transports, whose frames are exactly those transports".

**Not required.** The `MiddleComparison` docstring (`Retained/Interfaces.lean:397–408`) describes the planned route
("published identity on the plateaus"), while the proof uses the readback with the residual kept on the whole patch.
That is acceptable as a description of the plan; L1 puts the realized route in the record, and no rebuild is needed.

---

### Applied by the coordinator (not part of the referee's report)

- M1, L1–L6: applied with the referee's wording in the record change. L7: the evidence wording is used (no extra
  arrow). The input `mixed-regularity--selected-weight` is added as the referee requires.
- No Lean or docstring change.
