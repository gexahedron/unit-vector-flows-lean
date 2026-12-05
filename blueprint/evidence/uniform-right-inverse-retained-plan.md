# Architect plan for `uniform-right-inverse--proper-stage` on the retained framed family

Tracked copy of the plan of the Claude lane (5 Dec 2026; the `research/` folder is not tracked). It is a design, not a proof, and it has not been refereed: the action is Open. Compiled statements and reductions: `JainFirst/Unconditional/StageGluing/RightInverse/Retained/`. Source: `research/agents/stage_gluing/uri2/PLAN.md`.

---

# PLAN — `uniform-right-inverse--proper-stage` on the retained framed family (architect `ura`, 5 Dec 2026)

Base: origin/main `653b645` (records), checkout with the uniform-frames modules (`StageGluing/Frames/`).
Compiled (strict `leanq build`, logs `ura_*.log`): see §8.

## 0. Verdict

**Closable completely in one round of 4 agents (packages XD, B, C1, C2; a 5th agent if C2 is split
into C2a/C2b+c), no mathematical obstruction found.** The action is fixed as `RetainedUniformRightInverse` (§1) about the retained
object `retainedFrames G φ hw u v` itself, as the record says (option (a) of the brief). Its
reduction to four package statements is compiled and proved
(`retainedUniformRightInverse_of_packages`, §3). Every package rests only on proved nodes and
existing lemmas (§4); new code ≈ 2,550–4,000 lines, every package ≤ ~1,500 lines. The hardest
piece is C2 (middle comparison, uniform bounds + window readback), whose risk is size, not
mathematics (§5). Not yet verified by proofs: this is a design verdict, checked against the Lean
definitions with file:line.

## 1. The action (compiled, `RightInverse/Retained/Interfaces.lean`)

```lean
def RetainedUniformRightInverse (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a εL F aL} (P : OrdinaryStageFamily G φ a F aL) {δ} (hw : StageWeight G φ P δ),
    AllStripsRegular G φ P hw →
    ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M
```

`HasRightInverseLE B M` (published, `RightInverse/Interfaces.lean:150`): `∃ Q, spliceDerivative B ∘ Q = id ∧ ‖Q‖ ≤ M`,
`spliceDerivative B` = derivative at `0` of `B.coefficientSection.equation B.offset` (checked by
`spliceDerivative_hasFDerivAt`). Hypotheses have exactly the proved shapes (`StageWeight`,
`AllStripsRegular` = conclusion of `mixedRegularityAll`). `M` before `R`, per broken pair. Proved:
it implies the survey's `UniformRightInverseProperStage` (`uniformRightInverseProperStage_of_retained`).

**Option (a) is provable**: completed sections whose frames are exactly the certified `W.left`,
`W.right` exist (package X: the construction of `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`,
`MixedStageCompatibleCoreFredholm.lean:97-160`, uses its chosen transport only through its certified
tails, so it runs verbatim with `W.left_certified`), and they have the directional Fredholm property
the engine needs (package D: the same proof, second half, with
`isFredholm_stripJetOperator_directional_of_variablePrincipal` in place of the index theorem). No
rebuilt family (option (b)) is needed.

## 2. What exists for the realized family (and what does not)

Only the record fields of `RetainedFrames` are usable (`retainedFrames` is a `Classical.choice`,
`Frames/Main.lean:90`): axes `W.axes` with the stage Hamiltonian; certified `W.left`, `W.right`;
`W.frames` (`PreglueFrameFamily`, `Frames/Interfaces.lean:207`: `jet_le`, `left_eq`/`right_eq` on
`s ≤ -1`/`s ≥ 1`, `rightAlign_eq`, `leftAlign_tendsto`, `window_tendsto` — `C⁰` only); `restored`
with `restored_map`, `restored_transport` (matrices), `restored_framed` (`UniformlyFramed`: aux axes
`= W.axes`, background `≤ frames.bound`, radius `≥ W.radius`). Not recorded: smallness of `dT_R` on
the window, jet bounds of `W.left`/`W.right`. The route below needs neither.

Comparison maps, per patch of `spatialSpliceFramePatch R` (`SpatialSpliceThreeFrames.lean:36`):

| patch | model | comparison map | exact on planes | defect |
|---|---|---|---|---|
| `s < -R/16` | `Mo.left` (frame `W.left`), directional `-δ`, shift `+R` | constant `e_R⁻¹`, `e_R := L_u⁻¹ ∘ leftAlign R ∘ L_R` per dart (`L_b` = `fixedRawDirection` at the base point `b`, isometric per dart) | yes: `left_eq` + `preglue_straightened_left` (`OrdinaryStagePreglueBackground.lean:76`), `K b_R = b_u` from the two `transport` fields | weight term only: `δ(1-|s|/√(s²+1)) ≤ δ/(2s²)` (log-derivative `stripWeightLogDerivative`, `BlockF2WeightGauge.lean:59`) |
| `|s| < 7R/16` | constant model of a `NeckChart` `N` with the full smooth weight transition | `H_R(z) = (rotation chart transition of the restored core in its transport for N.chart)⁻¹` (`MixedStageCompatibleCoreRotationChartTransition.lean:112`) | yes: `mixedStageCompatibleCoreRotationChartTransition_maps_planes` (`MixedStageCompatibleCoreRotationChartTrace.lean:46`) | `H((J_ψ(w)-J_ψ(0))∂ₜ + S_ψ(w) + corr)`, `w = N.chart ∘ U_R` |
| `s > R/16` | `Mo.right` (frame `W.right`), `+δ`, shift `-R` | constant `e'_R⁻¹` from `rightAlign R` | yes (`right_eq`) | weight term only |

On the plateaus `1 ≤ |s| ≤ R/16` the neck model is compared (in the chart frame); there the
preglue solves the equation (`PhysicalPreglue`, last clause, `OrdinaryStagePreglue.lean:121`) and the
published zero-residual readback `fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart`
(`MixedStageCompatibleCoreSpatialZerothEnd.lean:77`) applies verbatim to the restored tube; smallness
comes from the end decay of `u`, `v` at `|s ± R| ≥ 9R/16` (`exists_matchingTailC1`,
`OrdinaryStagePreglueTails.lean:124`). On the window `|s| ≤ 1` the preglue is not a solution: the
readback acquires the correction `corr = (∂ₓ(∂ₓΦ)⁻¹·)(r)`, linear in the chart CR residual `r` of the
core (package C1), and `‖w‖ + ‖Dw‖ ≤ C e^{-κR}` there (`exists_weightedPhysicalPreglue`,
`OrdinaryStagePreglueResidual.lean:62`, as used in `Frames/Neck/HeightNeck.lean:201`), so
`‖r‖ ≤ C'‖Dw‖` is small too. The frame derivative `dT_R` (only bounded) cancels exactly in the
conjugation (`stripFibreCRCorrection_pullbackZerothOrder_eq_zero`,
`Native/StripAnalysis/CoordinateChangeEstimates.lean:35`) and enters only the derivative bounds of
`H_R` (`jet_le`).

**The published `SplicedFrameData` cannot be instantiated as is**: (i) `SpliceModels` fixes the
model axes to the class axes `a`, whereas the retained models have `W.axes` (equal only
propositionally, by a lemma not in the code base — the stage Hamiltonian determines the axes);
(ii) `modelSymbols` fixes the neck model to `selectedChart`, whose constant model's invertibility is
not supplied by any proved input (`StageWeight` gives it for its own chart; the transfer is a missing
lemma); (iii) its family is existential. The reduction is therefore restated with free model planes
and symbols, per-patch comparison data (`PatchComparison`), the family fixed to `W.restored`, and a
`NeckChart` taken from `StageWeight` (§3). The engine, the cut-off lemmas and
`exists_rightInverse_congr`, `spliceDerivative_eq`, `spliceCoefficient_ds` are reused unchanged.

## 3. Compiled statements and proved reductions

`RightInverse/Retained/Interfaces.lean` (statements only):
`RetainedUniformRightInverse` (the action), `PatchComparison W X A₀ i` (per-patch comparison data:
maps, inverses, exact plane maps, bounds fixed before `R`, defect `→ 0`), `ExteriorModels W`
(`left/right : CompletedPhysicalSection G φ W.axes · δ`, `left_frame : left.frame = W.left`,
`right_frame`), `ExteriorModels.leftSymbol/rightSymbol`
(`stripDirectionalSymbol (sectionCoefficient ·) (∓δ)`), `NeckChart P s middle` (chart at the middle
chord, transverse model, both brane images, principal = `J₀` pushed forward at `0`),
`NeckChart.symbol`, and the package Props `ExteriorModelsExist`, `ExteriorModelInverses`,
`ExteriorComparison`, `ZerothReadbackWithResidual`, `MiddleComparison`.

`RightInverse/Retained/Assembly.lean` (proved, three-axiom audit in `Retained/Audit.lean`):
`exists_neckChart_invertible` (neck chart with invertible constant model from the second clause of
`HeightChordAdmissible`), `NeckChart.exists_rightInverse`, `exists_cutoffComparison_of_patches`,
`exists_retainedRightInverse_of_patches`, and

```lean
theorem retainedUniformRightInverse_of_packages (G φ)
    (hX : ExteriorModelsExist G φ) (hD : ExteriorModelInverses G φ)
    (hB : ExteriorComparison G φ) (hC : MiddleComparison G φ) : RetainedUniformRightInverse G φ
theorem retainedUniformRightInverse_of_readback (G φ) (hX hD hB)
    (hC₁ : ZerothReadbackWithResidual G φ)
    (hC₂ : ZerothReadbackWithResidual G φ → MiddleComparison G φ) : RetainedUniformRightInverse G φ
theorem uniformRightInverseProperStage_of_retained (G φ) :
    RetainedUniformRightInverse G φ → UniformRightInverseProperStage G φ
```

## 4. Packages (statements compiled in `Retained/Interfaces.lean`; new modules under `RightInverse/Retained/<Pkg>/`)

Acceptance theorems (exact, all `(G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)`, no further hypothesis):

```lean
theorem exteriorModelsExist : ExteriorModelsExist G φ                               -- XD, folder Retained/Exterior/
theorem exteriorModelInverses : ExteriorModelInverses G φ                           -- XD, folder Retained/Exterior/
theorem exteriorComparison : ExteriorComparison G φ                                 -- B,  folder Retained/Comparison/
theorem zerothReadbackWithResidual : ZerothReadbackWithResidual G φ                 -- C1, folder Retained/Readback/
theorem middleComparison_of_readback :
    ZerothReadbackWithResidual G φ → MiddleComparison G φ                           -- C2, folder Retained/Middle/
```

Then `retainedUniformRightInverse_of_readback G φ exteriorModelsExist exteriorModelInverses
exteriorComparison zerothReadbackWithResidual middleComparison_of_readback : RetainedUniformRightInverse G φ`
(coordinator, a few lines).

### XD — exterior models and their inverses (`ExteriorModelsExist`, `ExteriorModelInverses`), 700–1,100 lines, medium risk
* X (150–300): background of `(core u, W.left)` by
  `exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails` (`MixedStageCompatibleCoreSpatialFeatureTail.lean:118`;
  `W.left_certified`; end charts and decay from `stageWeight_endDecay`, `SelectedWeight/ConsumerFit.lean:83`,
  end constancy `chordFlowStraightenedMap_atOutput/atInput`); section by
  `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground` (`MixedStageCompatibleCoreSpatialSection.lean:85`,
  Hamiltonian `W.hamiltonian_eq`; it does not export the coefficient-domain inclusion, which is
  therefore not a field of `ExteriorModels`); `ends_fixed` as in
  `exists_completedPhysicalSection_of_fredholmAt` (`SelectedSection/Main.lean:62`).
* D1 (60–100): `W.axes = a` at a height stage: `(P.data s).hamiltonian` is both
  `sphereProductHeight W.axes` and `sphereProductHeight a` (`P.height`), and `∑_d ⟪a_d, x_d⟫` determines
  `a` (evaluate at `x_d = ±e_k`).
* D2 (100–180): `Surjective Mo.left.linearization` from `AllStripsRegular` (retained `selectedSection`) by
  `frameConjugacy` (`StageRegularity/Frame/ConjugacyCentred.lean:176`) applied twice through one
  auxiliary tube `S₀` of `core u` with its own coefficient domain and `b = 0` (once with
  `C := selectedSection`, once with `C := Mo.left`): exactly the pattern of
  `StageRegularity/Stationary/Main.lean:88-107` (`exists_mixedStageCompatibleCoreSpatialCoefficientDomain`,
  `exists_mixedStageCompatibleCore_spatialStripTube`); after `subst` of D1 (state the lemma for a
  variable axes `b` with `b = a`).
* D3 (350–550): directional Fredholmness of `stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol`: copy
  `MixedStageCompatibleCoreFredholm.lean:146-262` with `T := W.left`, the local geometry from the second
  clause of `HeightChordAdmissible` (chart, model, invertibility for all `|δ'| ≤ δ`, hence at `±δ`) and
  decay transferred to that chart by `StripGluing.exists_exp_end_bound_changeChart` (as in
  `exists_matchingTailC1`), end frames `exists_mixedStageCompatibleCoreSpatial_endFrame`
  (`MixedStageCompatibleCoreSpatialEndFrame.lean:69`), round neighbourhoods `P.ends_round`, and the
  criterion `isFredholm_stripJetOperator_directional_of_variablePrincipal`
  (`Native/StripAnalysis/StripDirectionalParametrix.lean:130`, `a := -δ`; right side `a := δ`).
* D4 (40–80): `exists_stripDirectional_rightInverse` (`StripDirectionalGauge.lean:304`, `|∓δ| ≤ δ`),
  onto via `spatialLinearization_eq_centreJetOperator`.
* Templates: `MixedStageCompatibleCoreFredholm.lean`, `SelectedSection/Main.lean`,
  `StageRegularity/Stationary/Main.lean` (uses `frameConjugacy`).

### B — exterior comparison (`ExteriorComparison`), 600–1,000 lines, medium risk
* B1 (250–400) covariance of the coefficient maps under `T ↦ T·K` (`K ∈ SO(3)^D` constant, `K b_R = b_u`):
  through the parametric coefficients `principal_eq_param`, `zerothResidual_eq_param`
  (`Nonlinear/Lipschitz/ParamCoefficients.lean:283+`): `paramDirection (M K) L = paramDirection M (K∘L)`,
  `K ∘ L_R = L_u ∘ e`, `paramAmbient((f, L∘e), w) = paramAmbient((f, L), e w)`, Gram left inverse of
  `A∘e` is `e⁻¹∘(Gram A)`; hence `Principal_R(Ψ_K j, 0) = e⁻¹ Principal_u(j, 0) e` and the same for the
  fibre derivative of the zeroth residual.
* B2 (150–250) jets: `jet_R(z) = Ψ_K jet_u(z + (R,0))` on `s < -1` (feature map, `fderivWithin` on the
  relatively open set, translation invariance of `closedStrip`), from `left_eq`, `restored_transport`,
  `preglue_straightened_left`, `restored_map`, `UniformlyFramed` (aux axes).
* B3 (100–200) planes: `restoredPlanes(side, s) = e⁻¹(Mo.left.planes(side, s+R))` on `s ≤ -1`
  (`mixedStageCompatibleCoreSpatialPlanes`, edge frame `= chordFlowTangentTransport ∘ T.tangentFromModel`,
  `mixedStageCompatibleCoreSpatialDirection_eq_native`).
* B4 (100–150) assembly: a.e. under translation, the weight term, bounds `‖e_R‖, ‖e_R⁻¹‖ ≤ 1`
  (per-dart isometries, `frameClass` in `Nonlinear/Lipschitz/Center.lean:52`); right side symmetric.
* Templates: `RoundGraphSpliceExteriorCoefficients.lean`, `Nonlinear/Lipschitz/ParamCoefficients.lean`.

### C1 — zeroth-order readback off a zero (`ZerothReadbackWithResidual`), 250–400 lines, low-medium risk
Generalize the chain without `hzero`, keeping the exact correction `(fderiv (x ↦ (∂ₓΦ(z,x))⁻¹) 0).flip r`:
`fderiv_spatialChartCRResidual_in_frame` (`Analysis/SpatialChartCRDifferential.lean:37`; the only use
of `hzero` drops `(dH v)(r)`), `..._in_inverseFrame` (:80), `fderiv_spatialStripCRResidual_eq_pullbackZerothOrder`
(`Native/StripAnalysis/SpatialStripCRFrameTransition.lean:38`), `fderiv_geometricResidualInFrame_eq_pullback`
(`Floer/V4/PairExistence/SpatialTubeFrameTransition.lean:148`),
`fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow` (`SpatialTubeFlowComparison.lean:135`),
`fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint` (`SpatialTubeFrozenRoundEnd.lean:40`),
`fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart` (`MixedStageCompatibleCoreSpatialZerothEnd.lean:77`).
Independent of every other package.

### C2 — middle comparison (`ZerothReadbackWithResidual → MiddleComparison`), 1,000–1,500 lines, high risk (size)
* C2a (300–500) the map: `H_R := (K_R)⁻¹`, `K_R(z) = mixedStageCompatibleCoreRotationChartTransition`
  of the restored core and transport for `N.chart`; smoothness
  (`mixedStageCompatibleCoreRotationChartField_smooth`, `…RotationFrameField.lean:76`), inverse (`:61`),
  planes (`…_maps_planes`, upper image rewritten by `mixedStageCompatibleCore_chordFlow_eq`); **uniform**
  value/derivative bounds of `K_R`, `H_R` over `R` by compactness: parametrize the transition by the
  direction map `L` (as `paramAmbient`) and bound on the compact set {core point in a fixed closed
  ball of the chart, matrices in `SO(3)^D`, `L` in the frame class} (template `Nonlinear/Lipschitz/CompactClass.lean`),
  using `jet_le`; the same compactness bounds `‖∂ₓ(∂ₓΦ)⁻¹‖` for the correction.
* C2b (250–400) smallness of `w = N.chart ∘ U_R` in `C¹` on `|s| < 7R/16`: window from
  `exists_weightedPhysicalPreglue` + `straightened_eq_chart_symm_of_tube` (`Frames/Neck/HeightNeck.lean:101`)
  in `selectedChart`, plateaus from `exists_matchingTailC1` (translated by `±R`), chart change
  `selectedChart → N.chart` (`StripGluing.exists_exp_end_bound_changeChart` on the plateaus, a direct
  `C¹` composition bound on the window); round structure along the core from `exists_round_ball`
  (`OrdinaryStagePreglueTails.lean:57`); pointwise `C¹` coefficient bounds from
  `StripGluing.exists_local_C1_bound` (`StripGluingChartBounds.lean:30`, private: `import all`), the
  pointwise core of `exists_stripChart_coefficients_decay_of_C1` (`Native/BlockF2ActualEndCoefficients.lean:38`).
* C2c (300–500) the defect: principal parts exactly `Jref` (`mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet`,
  `…CompactCentreComplex_of_round`) intertwined with `J_ψ(w)` (`…RotationChartField_intertwines`, `:104`);
  zeroth-order readback: published identity on the plateaus (residual zero), C1 on the window;
  algebra `stripFibreCRCorrection_pullbackZerothOrder_eq_zero`; bound
  `‖H‖(‖J_ψ(w) - J_ψ(0)‖ + ‖S_ψ(w)‖ + ‖corr‖) → 0`.
* Templates: `MixedStageCompatibleCoreSpatialEndFrame.lean` (the same identities at an end),
  `TrineSpatialGluingCommutatorReadback.lean`, `Native/StripAnalysis/FibreDefect.lean`.

### Parallelism
All four packages are stated against compiled Props and can start at once: XD ∥ B ∥ C1 ∥ C2 (C2 assumes
the C1 Prop; it does not wait for its proof). Two build slots: pair XD with C1 and B with C2 if builds
queue. Coordinator: `retainedUniformRightInverse_of_readback`, audit, referee, record update.

## 5. Hardest piece and risks

* **C2 (hardest)**: (1) uniform-in-`R` bounds of the chart transition and of the second fibre
  derivative of the coordinate tube need a parametric version of `rotationChartFamily` (private in
  `MixedStageCompatibleCoreRotationChartTransition.lean:91`; `import all`) with the base direction as a
  parameter, and a compactness argument — the only genuinely new analytic infrastructure; (2) the
  correction term on the window is expressed through `Φ = coordinateTube` of the
  Hamiltonian-undone tube, so C2 must identify `Φ(z, ·)` near `0` with the parametric family
  (`mixedStageCompatibleCore_chartFibreFDeriv_undoHamiltonian_eq` does it at `x = 0`; the derivative in
  `x` needs the tube formula off `0`); (3) size may exceed 1,500 lines.
* B: the plane covariance passes through manifold tangent spaces (`branePlaneInFrame`,
  `tangentFromModel`); the jet identity needs `fderivWithin` on `closedStrip` under translation.
* XD: re-running the Fredholm end-frame machinery with `StageWeight`'s charts instead of the uniform
  end profiles (`exists_mixedStageCompatibleCore_uniform_normalizedEndC1` needs a cap `ε(a)` not known
  to exceed `δ`; use `HeightChordAdmissible` instead).
* Coordination: none with other lanes (nonlinear estimate already proved on the same family,
  `retainedFrames_remainderEstimate`).

## 6. Anything wrong or mis-scoped in the published statements

1. `RightInverse.SpliceModels`/`modelSymbols`/`SplicedFrameData` (published `RightInverse/{Interfaces,Frames}.lean`)
   cannot be instantiated by the retained family without a cast along `W.axes = a` and without a
   missing invertibility transfer to `selectedChart`; `ModelInversesAll` (for every `SpliceModels`,
   neck at `selectedChart`) needs that transfer, which no package of the first survey listed. Not
   false, but the first plan's package D under-scoped it. The new reduction avoids both.
2. The record's assumptions say "If the retained family is not built as the family of
   SplicedFrameData …, the comparison of its frames with a spliced frame … is part of this action":
   with the realized family that comparison is the constant alignment `e_R` (exterior) and the
   chart transition (middle); no further frame change is needed. The record could cite
   `RetainedUniformRightInverse` and `retainedUniformRightInverse_of_packages`.
3. The record's `files` still lists `JainFirst/NativeInterface/V2/Gluing.lean` (unrelated collar
   interface); `needs` lists `preglue-error--proper-stage`, which the inverse does not use (only its
   structure `RestoredPreglue`).
4. `PreglueFrameFamily` records neither jet bounds of `Tu`, `Tv` nor `C¹`-smallness of the spliced
   transport on the window; the inverse does not need them (exact conjugation), so no change is
   required — but no later action should assume `dT_R → 0` on the window.
5. `RightInverse/Interfaces.lean` docstring (§ "Why the action is an existence statement in `B`") is
   now superseded by the retained form; it says so itself.

## 7. Base stage

Not covered (record: `s ≠ ∅`). At `∅` the models need `mixed-regularity--base-stage` (open) and a
base `HeightChordAdmissible` (only per factor); `retainedFrames` itself exists at `∅`.

## 8. Files written

* `JainFirst/Unconditional/StageGluing/RightInverse/Retained/Interfaces.lean` (statements)
* `JainFirst/Unconditional/StageGluing/RightInverse/Retained/Assembly.lean` (proved reductions)
* `JainFirst/Unconditional/StageGluing/RightInverse/Retained/Audit.lean` (enforced audit)
* `research/agents/stage_gluing/uri2/{PLAN.md,STATE.md,ura_*.log}`; final strict builds against the coordinator's
  rebuilt StageGluing artifacts: `ura_final_{interfaces,assembly,audit}.log` (all exit 0).
