# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: strip-gluing--stage-uniform-frames

Source: `research/agents/weight_actions/frames/referee/REPORT.md`

## Statement referee report: `strip-gluing--stage-uniform-frames`

Referee agent `sfref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

**Verdict: ACCURATE WITH WORDING.** The Lean proves the proposed statement at every stage, the base stage ∅
included. The statement is not vacuous and no gap was found in the proof chain. Before publishing, three record texts
must change because they are false (H1–H3) and two should change (M1–M2). Some Lean docstrings should also change
(M3, M4, L4).

### Compiled check

- **File:** `research/agents/stage_gluing/referee_frames/sfref_Check.lean`. Log:
  `research/agents/stage_gluing/referee_frames/sfref_check.log`.
- **Build:** `leanq.py check … --agent sfref --memory-mb 8192`, strict. Exit 0, no warnings, no errors.
- **Receipts:** all 34 `Frames` modules have build receipts with exit 0 whose sha256 matches the current sources
  (`research/agents/coordinator/checks/leanq-receipts.jsonl`). A grep finds no `sorry`, `axiom` or `native_decide`.

What the check proves:

1. **`sfref_framed_unfolded`:** `FramedRestoredPreglueExists` with `UniformlyFramed` unfolded through
   `CoefficientSection.background_eq`.
   - The bound Λ bounds the true jet
     `mixedStageCompatibleCoreSpatialJetAt G B.auxiliaryAxes (core of B.construction.physical) B.transport z` on the
     closed strip.
   - It also gives `B.auxiliaryAxes = a`, `r₀ ≤ tube.radius`, and an `OriginalConstruction` certificate for the
     centre.
2. **`sfref_framed_hamiltonian`:** the same, with axes that have the stage Hamiltonian, via `retainedFrames`. The
   frozen Prop does not record the Hamiltonian; the record's wording holds through the retained family.
3. **`sfref_base_stage`:** the statement at `s = ∅`.
4. **`sfref_retained_consumer`** (the consumer shape), for every stage and pair:
   - ρ > 0 and K ≥ 0 are fixed before the neck length.
   - For every `R ≥ (retainedFrames …).frames.start`, the retained restored preglue has the family's literal map,
     with its certificate; stage-Hamiltonian axes; fixed frame bounds `(axes, bound, radius)`;
     `RemainderEstimateAt … ρ K`.
5. **`sfref_retained_matrix`, `sfref_retained_spliced`, `sfref_leftAlign_limit`:** these hold for the transport of
   the retained restored preglue itself, not only for the family's transport.
   - On `s ≤ −1` it equals `Tu(·+R)·leftAlign`; on `s ≥ 1` it equals `Tv(·−R)·rightAlign`.
   - `leftAlign ∈ SO(3)`. `rightAlign ∈ SO(3)` is not a field; it is derived from `rightAlign_eq`.
   - `Tu` and `Tv` have certified tails.
   - `Eu·leftAlign R → 1`.
6. **`sfref_retained_window`:** the retained transport converges uniformly to 1 on `|s| ≤ 1`.
7. **`sfref_family_trueJet`:** `PreglueFrameFamily.jet_le` bounds the actual `fderivWithin` of the frame matrices
   and of the raw straightened literal preglue by `2·bound`. So the jet bound is a bound on true derivatives.
8. **`sfref_retained_trueJet`:** the same bound, read on the retained restored preglue's own jet.
9. **Axiom guards:** enforced `[propext, Classical.choice, Quot.sound]` for `framedRestoredPreglueExists`,
   `retainedFrames`, `retainedFrames_remainderEstimate`, `Transport.splicedPreglueFrames`,
   `uniformPreglueNeckControl`, `Sections.retainedFramedCoefficientSections`, and the referee's own theorems.
10. **Dependency trace** from `framedRestoredPreglueExists` and `retainedFrames`, through all bodies (81,854
    constants; the bodies of the Frames proofs were available):
    - `framedRemainderEstimate` is not reached.
    - Nothing in `RightInverse`, `SelectedSection` or `StageRegularity` is reached.
    - From `SelectedWeight`: `StageWeight`, `HeightChordAdmissible`, `HeightChordPairAdmissible`,
      `stageWeight_endDecay`.
    - From `Nonlinear`: the frozen statements, plus frame-class lemmas of the nonlinear action's Lean in
      `Nonlinear/Lipschitz/{Center,CompactClass,ParamCoefficients}.lean`: `frameClass`, `isCompact_frameClass`,
      `frameClass_center_mem`, `paramFiberDerivative_zero_injective`, `paramAmbient`, `paramAmbient_core`,
      `fiberDerivative_paramAmbient_core`, `coreDirection` and others.

### Q1. Is the Lean what the statement says, and non-vacuous?

Yes.

- **Quantifier order** (`Nonlinear/Interfaces.lean:222-229`): `∀ P δ, StageWeight → ∀ s input middle output u v,
  ∃ a Λ r₀, 0 < r₀ ∧ ∀ᶠ R, ∃ B, UniformlyFramed`. Axes and bounds come before the threshold. Every `s` is covered,
  including ∅. `P`, δ and `(u, v)` are the same throughout. The closing theorem is `Frames/Main.lean:70-74` and
  takes no hypothesis.
- **The centre is the literal preglue.** `RestoredPreglue.construction : OriginalConstruction … map`
  (`OrdinaryStagePreglueEquation.lean:84-100`), and the certificate pins the map: at height stages, `PhysicalPreglue`
  in `selectedChart … middle` has `EqOn (stripMap m) (chordFlowChartPreglue …) closedStrip`
  (`OrdinaryStagePreglue.lean:104-117`), and continuity on the compact square then determines `m`; at the base
  stage, `BasePregluePacket.map_formula` does the same. The offset is the weighted physical residual
  (`OrdinaryStagePreglueEquation.lean:95-99`).
- **The bound is on the true jet.** `UniformlyFramed` (`Nonlinear/Interfaces.lean:129-136`) bounds the background,
  and `background_eq` (`OrdinaryStagePreglueSection.lean:170-171`) identifies it with the true jet (check 1).
- **`StageWeight`** is satisfiable: `referee_nonvacuous`
  (`research/agents/weight_actions/selected/referee/RefereeCheck.lean:42-51`). Its content is used: its C¹ end-decay
  clause `hw.2.1` and `hw.1` for the height fixed strips (`Neck/HeightStrips.lean:62,69`); for the height neck,
  through `exists_weightedPhysicalPreglue`, `exists_matchingTailC1` and `stageWeight_endDecay`
  (`Neck/HeightNeck.lean:217-218`, `OrdinaryStagePreglueTails.lean:124`); `0 ≤ δ` for the tube at every stage
  (`Sections/Main.lean:141`). The base neck and base strips do not use it (`Neck/BaseMain.lean:53,73`, `_hw`).
- **"Retained" is real.** `retainedFrames` (`Main.lean:90-98`) is one definition (`Classical.choice`). Its
  `RetainedFrames` structure (`Retained.lean:53-92`) holds axes with `hamiltonian_eq`; certified fixed transports
  `left` and `right`; `frames : PreglueFrameFamily`; `radius > 0`; and, for every `R ≥ start`, `restored R`,
  `restored_map`, `restored_transport` (all matrices equal the spliced ones) and `restored_framed`.

### Q2. Are the package statements honest, and is the chain complete?

Yes. The chain is `Main.lean:70-74` → `Assembly.lean:143-149` → `Nonlinear/Interfaces.lean:291-301`. None of the
package Props is trivially satisfiable, and none is false-but-unused.

- **`PreglueNeckControl`** (`Frames/Interfaces.lean:121-140`). It bounds `fderivWithin` of the raw straightened
  literal preglue on `closedStrip ∩ {|s| ≤ 1}`, for every certificate `(m, h)`, with one Λ₁. That is the right object
  (the position slot of the jet), and the bound is uniform over all `m` and `h`. It also requires convergence to the
  straightened middle-chord point. It is not vacuous, because certificates exist for all large R
  (`Interfaces.lean:76-92`).
- **`FixedStripFrames`** (`:173-186`): a certified transport with bounded true jet for each fixed strip
  (`HeightStrips.lean:45-117`, `BaseStrips.lean:44-90`).
- **`PreglueFrameFamily`** (`:207-256`). `construction` forces the literal preglue for `R ≥ start`. `transport` is a
  `StripProductTransport`, i.e. a `SphereStripTransport` per dart (`StripSphereTransport.lean:178-191`): continuous
  on the compact square, in SO(3) everywhere, with the exact base point `T(q)u(½,½) = u(q)`, smooth on the closed
  strip, and with the tail formula at both ends. `left_eq` and `right_eq` hold on nonempty regions, and `start` is a
  real number, so neither is vacuous. The two limits are genuine. `rightAlign ∈ SO(3)` is missing as a field but
  derivable (check 5).
- **`SplicedPreglueFrames`** is universal in the fixed transports.
- **`RetainedFramedCoefficientSections`**: the restored preglue's transport matrices equal those of `T`.

**Spot check (a): the spliced transport.**

- **Form:** `spliceFrame c f (U, Tu(q+R)Euᵀf, Tv(q−R)Evᵀf, β)·Π` (`Transport/Splice.lean:116-125`), built by
  `SpliceData.transport` (`:284-300`).
- **Each field of `SphereStripTransport`:** continuity on the compact square — `lengthShift` fixes both end columns
  (`:195-202, 233-236`); SO(3) (`:287-290`); base point, from `Π b_R = c`, `Frame(c,f)ᵀc = e₀` and
  `Frame(U,g)e₀ = U` (`:291-298`); smoothness (`:238-245`); tail formula, inherited from `Tu`/`Tv` with
  `A' = A·Euᵀ Π` (`:248-281`, `Compactified.lean:195-216`).
- **Exterior identities and end columns:** the exterior identities hold including the compactified end column
  (`Transport/Instance.lean:252-286`); the end matrices are constant in t (`Compactified.lean:171-191`).
- **`Good` for large R:** the blend is exactly a unit vector off the window (`Splice.lean:183-191`) and bounded below
  on the window by compactness (`SpliceFunction.lean:147-195`, `Window.lean:41-130`).
- **Jet bound uniform in R:** one constant on the compact set `closedBall 1 ∩ {blend ≥ ¼}`
  (`SpliceFunction.lean:131-143`, `Derivative.lean:89-189`); the raw derivative is bounded by Λ₁ on the window and by
  the translated fixed jets off it (`JetBound.lean:88-142`); the total bound is fixed before R
  (`Transport/Main.lean:94-97`).
- Sound.

**Spot check (b): base-stage neck control** (`Neck/BaseNeck.lean:49-150`).

- **Chart form:** every certificate at ∅ is a vertex packet (`BaseChart.lean:58-70`); the straightened preglue is
  the vertex-chart readout of the interpolated local coordinate (`BaseChart.lean:94-140`).
- **Derivative bound:** the bound is `Σ N_j C_j`: readout bounds on a closed ball (`BaseLocal.lean:50-74`) times
  uniform local neck C¹ bounds (`BaseLocal.lean:77-113`); it passes from the open window to the closed window
  (`BaseAnalysis.lean:47-66`).
- **Convergence:** by continuity of `ψ_j.symm` at 0 (`BaseChart.lean:72-92`).
- No weight is used. Sound.

**Spot check (c): uniform tube radius.**

- **Constants:** the generalized tube lemma and `exists_compact_fiberDerivative_radius` on the compact frame class
  give `r` from `(G, φ, a, Λ)` only (`Sections/Radius.lean:159-197`).
- **Transfer to every core:** every jet-bounded core lies in the class at every point of the plane, via the clamp
  (`:207-240`); the result transfers to the actual tube (`:245-290`).
- **Tube and restored preglue:** a tube of radius exactly `r` (`Sections/Tube.lean:38-163`); the restored preglue on
  the given `(h, a, T)` (`Sections/Main.lean:108-145`).
- Sound.

### Q3. Is the route the standard one?

Yes.

- **Construction:** off a fixed window, the frame is the translated fixed frame of each piece times a constant
  alignment through the common end chord. On the window it is a cutoff blend of the two frames, projected to the
  tangent plane and orthonormalized, where the preglue is C¹-close to the chord point.
- **Bounds:** uniform from the fixed jets, the neck control and compactness. The tube radius is uniform over the
  compact class.
- **Standard and manuscript:** this is the standard splice of trivializations. The manuscript only says "Breaking
  and gluing" (`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:1341-1342`), and nothing there departs from
  it.
- **Changes from the surveys:** the window is fixed at `|s| ≤ 1` and there is no stabilizer angle. Both are
  strengthenings: the right-inverse exterior patches `s < −R/16` and `s > R/16`
  (`SpatialSpliceThreeFrames.lean:36-37`) lie inside `s ≤ −1` and `s ≥ 1` for R ≥ 16.
- **Not supplied here** (see M2): exterior models built on the retained transports; an identification of the
  retained axes with the member's axes.

### Q4. Is recording as proved honest? Which arrows, and are the other notes accurate?

- **Recording:** honest. The node is one construction plus the specification of its one retained witness. The
  spliced form is a property of the same selected witness, so it need not be split off.
- **Statement text:** exact; checks 1–8 cover every clause.
- **Assumptions text:** two clauses are false.
  - "nothing of it is used at the base stage": wrong, because `0 ≤ δ` is used for the tube at every stage
    (`Sections/Main.lean:141`). See H1.
  - "chosen once for each strip": wrong. The transports are fields of a per-pair `Classical.choice`
    (`Retained.lean:65-75`, `Main.lean:90-98`). No per-strip choice exists, so the transport of u in (u, v) need not
    be the same as in (u, v′) or (w, u). See H2.
- **needs:** keep `strip-gluing--stage-preglue` and `preglue-error--proper-stage`. Add
  `mixed-regularity--selected-weight` (as proposed; confirmed, because its end-decay conclusion is used directly).
  Recommended: add `nonlinear-estimates--proper-stage`. The uniform tube radius uses the compact frame-class lemmas
  from that action's Lean (trace, check 10). The estimate itself is not used, and adding the arrow creates no cycle.
  The minimum alternative to that arrow is disclosure in `files`/`evidence` (M1).
- **Notes for the other records:**
  - **Estimate:** accurate. L1 is a small precision.
  - **Right inverse:** accurate on the spliced form, the R ≥ 16 inclusion and the remaining work. Its last sentence
    offers to swap in a family built from other exterior frames. That contradicts this record's binding and the
    policy "keep the same selected witnesses". It also does not mention three facts: `SpliceModels` is over the
    member's axes, while the retained axes are only "some axes with the stage Hamiltonian"; no constructor builds a
    `CompletedPhysicalSection` on a prescribed certified frame; `exists_completedPhysicalSection_of_fredholmAt`
    (`SelectedSection/Main.lean:63-75`) chooses its own frame. See M2.
  - **Correction:** accurate.
  - **Made false by this change:** the `preglue-error--proper-stage` evidence still says "are the Open action
    strip-gluing--stage-uniform-frames". See H3.

### Q5. Required changes

**H1** (action `assumptions`). Replace "(StageWeight: its end decay is used for the fixed strips and for the neck
control at the stages s ≠ ∅; nothing of it is used at the base stage)" with "(StageWeight: its C¹ end decay is used
for the fixed strip frames and for the neck control at the stages s ≠ ∅; its sign 0 ≤ δ is used for the coordinate
tube at every stage, the base stage included; nothing else of it is used at the base stage)".

**H2** (action `assumptions`). Replace "the fixed transports are certified transports chosen once for each strip;
the family is one choice (retainedFrames), kept by the later actions." with "the fixed transports T_u, T_v are
certified transports of the two strips, chosen together with the family of each pair (the transport of one strip
need not be the same in different pairs); the family is one choice for each pair (retainedFrames), kept by the later
actions."

**H3** (add an edit to the `preglue-error--proper-stage` evidence). Replace "Restored preglues with frame bounds
fixed before the neck parameter are the Open action strip-gluing--stage-uniform-frames;" with "Restored preglues with
frame bounds fixed before the neck parameter are the action strip-gluing--stage-uniform-frames (Formalized 5 Dec;
retained family retainedFrames, StageGluing/Frames/Main.lean);".

**M1** (action `needs_add`, `files`, `evidence`, `decision_reason`). `needs_add`: the weight and the estimate.
`files`: add `Nonlinear/Lipschitz/{Center,CompactClass,ParamCoefficients}.lean`. `evidence` item (4): after
"(uniform injectivity radius over the compact frame class)" insert "; the compact frame class and the injectivity of
the fibre derivative at its centres are the lemmas frameClass, isCompact_frameClass, frameClass_center_mem and
paramFiberDerivative_zero_injective of the Lean of nonlinear-estimates--proper-stage (Nonlinear/Lipschitz/Center.lean,
CompactClass.lean, ParamCoefficients.lean); its estimate is not used". `decision_reason`: the end of the last
sentence becomes "the weight of mixed-regularity--selected-weight, whose end decay the proof uses, and
nonlinear-estimates--proper-stage, whose compact frame class gives the uniform tube radius, are now inputs." If the
second arrow is declined: keep the `files` and `evidence` additions, and drop the estimate from `needs_add` and from
`decision_reason`.

**M2** (right-inverse `append_evidence`). Replace the last sentence ("The spliced family exists for any fixed
transports … provided the correction uses that same family.") with: "The exterior models must therefore be completed
physical sections whose frames are the family's fixed transports (the certified fields left and right of
retainedFrames). Three steps are part of this action: constructing such sections on prescribed frames
(exists_completedPhysicalSection_of_fredholmAt chooses its own frame); identifying the family's axes with the
member's axes at s ≠ ∅ (both have the stage Hamiltonian); and their right inverses from the regularity of the
retained sections by a frame change. A family built from other fixed transports (splicedPreglueFrames accepts any
transports with bounded jets) may replace retainedFrames only if this record, strip-gluing--stage-uniform-frames and
strip-gluing--stage-completed-correction are re-bound to it together."

**M3** (Lean docstrings, `Frames/Interfaces.lean`). At `:258-262`, replace "The fixed transports are arbitrary, so
that the right inverse can use the frames of its own exterior models (`RightInverse.SpliceModels.left.frame`,
`.right.frame`, whose backgrounds bound their jets)." with "The fixed transports are arbitrary rotation transports
with bounded true jets. The retained family `retainedFrames` (`Retained.lean`, `Main.lean`) uses certified transports
chosen with it; later actions build their exterior models on those transports, or re-bind all consumers together to a
family built from other transports." At `:277-279`, replace "Later actions retain this family
(`PreglueFrameFamily`)." with "Later actions use the retained family `retainedFrames` (`Main.lean`), which contains
one such `PreglueFrameFamily`."

**M4** (Lean docstring, `Nonlinear/Interfaces.lean:216-221`). Heading: "/-! ## The action
strip-gluing--stage-uniform-frames: existence of framed restored preglues -/". Docstring: "/-- **Action
`strip-gluing--stage-uniform-frames`** (proved as `Frames.framedRestoredPreglueExists`,
`StageGluing/Frames/Main.lean`). For every stage, chord triple and broken pair there are axes `a` and frame bounds
`Λ, r₀ > 0` such that restored preglues with these frame bounds exist for all large `R`. The construction (a spliced
rotation transport along the preglue family with uniformly bounded first derivatives, and a uniform tube) is in
`StageGluing/Frames/`. -/". This means rebuilding the StageGluing folder.

**L (minor):**

- **L1.** Estimate note: "for every neck length" → "for every neck length from the start of the family on".
- **L2.** Action `checks`: `"exists_retained"` → `"PreglueFrameFamily.exists_retained"`.
- **L3.** Action `statement`: "the left rotations converge as R → ∞" → "the left rotations converge, as R → ∞, to
  the transpose of the end matrix of T_u at s = +∞".
- **L4.** Docstrings that still call the action open or not proved: change them to "the action … (proved in
  StageGluing/Frames/Main.lean)". Locations: `Nonlinear/Interfaces.lean:54-56, 63-65, 141-142`;
  `Nonlinear/Main.lean:24`; `Frames/Assembly.lean:14, 107`; `Frames/AssemblyAudit.lean:10, 69`;
  `RightInverse/Interfaces.lean:55`.
- **L5.** Optional Lean lemma: at s ≠ ∅ the retained axes equal the member's axes, because the height Hamiltonian
  Σ⟨a_d, p_d⟩ determines a. The right inverse needs this to build `SpliceModels` on `retainedFrames.left/right`
  without casts.
- **L6.** Optional arrow to `ordinary-stage-data`: its fields are used directly, but the dependency is already
  present transitively.
- **L7.** The right-inverse record's older clause "the spliced transport and its restored preglue (shared with
  strip-gluing--stage-uniform-frames)" is stale. The appended update supersedes it, so it may be deleted.

---

### Applied by the coordinator (not part of the referee's report)

- H1, H2, H3, M2, L1, L2, L3, L7: applied with the referee's wording in the record change.
- M1: the files and the evidence sentence are added. The second arrow (to `nonlinear-estimates--proper-stage`) is
  not added: the proof uses lemmas of that action's Lean, not its conclusion, and the arrows of this graph record
  the use of conclusions; the dependency is disclosed in the record instead (the referee's stated alternative).
- M3, M4, L4: docstrings corrected; every module of `JainFirst/Unconditional/StageGluing` rebuilt strictly
  afterwards.
- L5, L6: not done (optional); L5 is left to the right-inverse action.


---

## Construction plan: strip-gluing--stage-uniform-frames

Source: `research/agents/weight_actions/frames/plan/PLAN.md`

## PLAN — `UniformPreglueJets` (packages N0a, N0b), architect `sfa`, 5 Dec 2026

Compiled (strict `leanq build`, 5 Dec): `JainFirst/Unconditional/StageGluing/Frames/{Interfaces,Assembly,AssemblyAudit}.lean`
(337 + 151 + 78 lines; statements, proved assemblies, enforced three-axiom audit). Nothing else written.

### 0. Verdict

**Reachable completely, for every stage including the base stage `s = ∅`.** The construction below uses only
`FullPhysicalPreglue` (common to both original constructions), two transports of the fixed straightened strips with
bounded true jets, and the neck control N0a. N0b (the transport) is stage-independent. The only stage-dependent
input is N0a; at the base stage it is longer (vertex-product bookkeeping over local trine preglues) but rests on
proved local facts — no missing mathematics was found. Not yet verified by proofs: the verdict is a design verdict.

The frozen `UniformPreglueJets` asks only for *some* `StripProductTransport` with bounded true jet; no certified tails
are needed, and this is consistent with `CoefficientSection` (§1).

### 1. What the frozen statements need (checked against the definitions)

* `SphereStripTransport u` (`StripSphereTransport.lean:178`): `matrix : C(Q, M₃)` (continuous on the **compact**
  square), `orthogonal : matrix q ∈ SO(3)`, `transport : matrix q *ᵥ u(½,½) = u q` (exact base point at the square
  midpoint = strip point `(0, ½)`, `stripParameter 0 = ½`, `StripDomain.lean:41`), `smooth` (strip coordinates on
  `closedStrip`), `tailFormula` (each end: `∃ n p A r`, threshold strictly inside, and for `q.1` beyond `r`:
  `matrix q = sphereTransportMatrix(column samples of u at q.1) (n+1) * (spherePairRotationMatrix p u(q.1,½) * A)`).
  `StripProductTransport` (`StripProductTransport.lean:47`) = one per dart.
* "Certified" (`SphereStripCertifiedTails`, `SphereStripCertifiedTransport.lean:35`) adds non-antipodal certificates
  for the tail formula. It is used by the existing per-`R` construction only to *derive* bounded jets
  (`exists_jetBackground_of_raw_tails`, `OrdinaryStagePreglueRawBackground.lean:51`, via
  `StripProductTransport.exists_certified_end_C1`, `StripProductTransportTailC1.lean:42`).
* True jet `mixedStageCompatibleCoreSpatialJetAt` (`MixedStageCompatibleCoreSpatialCoefficientDomain.lean:71`):
  value of the feature map `w ↦ (chordParameter w.2, (d ↦ ofLp U(w) d), T.matrixMap(w))` and its two
  `fderivWithin closedStrip` derivatives. Norm: product/sup norms, matrices in the scoped `Matrix.Norms.Operator` norm.
  So `‖jet‖ ≤ Λ` ⇔ bounded first derivatives of the raw straightened preglue and of the frame matrices.
* `CoefficientSection` (`OrdinaryStagePreglueSection.lean:157`) needs a bounded continuous background equal to the
  jet on the closed strip with `closure(range) ⊆ fst⁻¹(range features)`; `exists_stripJetFeatureBackground_mem_domain`
  (`StripJetFeatureBackground.lean:114`) needs only the feature map's smoothness and eventual derivative bounds at both
  tails — a global jet bound `Λ` supplies them. Nothing about tail limits or certification. So the frozen
  `UniformFramedCoefficientSections` (any transport with jet `≤ Λ`) is consistent; agent `sfc` confirms the same route.

### 2. The construction (per pair `(u, v)`, axes `a` with the stage Hamiltonian)

Notation (per dart `d`; all vectors raw `Fin 3 → ℝ`):
`U_R := stripSphereCoordinate ((core h).straightened a) d` (straightened literal preglue),
`ũ, ṽ` the straightened fixed strips `(ofStrip u).straightened a`, `(ofStrip v).straightened a`,
`c := middle.val chordStart d` (the straightened middle chord is constant),
`Tu, Tv` fixed transports of `ũ, ṽ` (any, with bounded true jets),
`Eu := Tu(chordFinish, ·)`, `Ev := Tv(chordStart, ·)` (constant in `t`: the tail formula at the end column of a
constant column is `spherePairRotationMatrix p c * A`, `sphereTransportMatrix_eq_one_of_eq_const`,
`FiniteSphereTransport.lean:78`); `Eu b_u = c`, `Ev b_v = c` (`b_u = ũ(½,½)`, `b_v = ṽ(½,½)`),
`f₀ ⊥ c` a fixed unit vector, `b_R := U_R(½,½)` (neck centre), `Π_R := spherePairRotationMatrix b_R c`
(`SpherePairRotation.lean:32`, defined once `b_R + c ≠ 0`),
`Frame(x, y) := [x | y | x ⨯₃ y]` (columns), `β` a fixed smooth cutoff of `s` (`0` on `s ≤ -1`, `1` on `s ≥ 1`;
on the square `β̃(x) = Real.smoothTransition ((x - stripParameter(-1)) / (stripParameter 1 - stripParameter(-1)))`),
`shift_R q := (lengthShift R q.1, q.2)` (`CompactLengthShiftCore.lean:53`; fixes both ends, `lengthShift R
(stripParameter s) = stripParameter (s + R)`).

```
L(q)  := Tu(shift_R q) · Euᵀ          Rr(q) := Tv(shift_{-R} q) · Evᵀ
w(q)  := (1 - β̃(q.1)) L(q) f₀ + β̃(q.1) Rr(q) f₀
h(q)  := w(q) - (w(q)·U_R(q)) U_R(q)        g(q) := h(q) / |h(q)|
T_R(q) := Frame(U_R(q), g(q)) · Frame(c, f₀)ᵀ · Π_R
```

* **Off the neck** = `s ≤ -1` and `s ≥ 1` (fixed, independent of `R`). There `U_R = ũ(·+R)` resp. `ṽ(·-R)`
  (`preglue_straightened_left/right`, `OrdinaryStagePreglueBackground.lean:76,89`, valid for every
  `FullPhysicalPreglue`, both stages; at the compactified end column from the end chords). Hence on `s ≤ -1`:
  `w = L f₀` is a unit vector orthogonal to `U_R = L c`, so `g = L f₀`, and since rotations commute with `⨯₃`,
  `Frame(Lc, Lf₀) = L Frame(c, f₀)`, giving **`T_R = Tu(·+R) · (Euᵀ Π_R)`**; on `s ≥ 1`, **`T_R = Tv(·-R) · (Evᵀ Π_R)`**.
  Alignments `leftAlign R = Euᵀ Π_R`, `rightAlign R = Evᵀ Π_R = Evᵀ Eu leftAlign R`, both in `SO(3)`,
  `leftAlign R → Euᵀ` (`Π_R → 1` since `b_R → c`, `spherePairRotationMatrix_self`). The URI exterior patches
  `s < -R/16`, `s > R/16` lie inside for `R ≥ 16`.
* **Base point**: `Π_R b_R = c`, `Frame(c, f₀)ᵀ c = e₀`, `Frame(U_R, g) e₀ = U_R`, so `T_R(q) b_R = U_R(q)` exactly,
  for any `g ⊥ U_R` — no interpolation of base points needed.
* **Neck** (`|s| ≤ 1`): for `R → ∞`, `Tu(shift_R q) → Eu` and `Tv(shift_{-R} q) → Ev` uniformly (continuity on the
  compact square at the end columns), so `L f₀, Rr f₀ → f₀`; `U_R → c` uniformly (N0a), hence `h → f₀`,
  `|h| ≥ ½` for `R ≥ start`; `T_R → Frame(c,f₀)Frame(c,f₀)ᵀ = 1` uniformly (`window_tendsto`).
* **Uniform first derivative**: `T_R(z) = Φ(U_R(z), Tu(z+R), Tv(z-R), β(z.1), Π_R)` with one fixed function `Φ`
  smooth on the open set `{|h| > ¼}` and a compact set `K = {|x| = 1, A, B, Π ∈ SO(3), b ∈ [0,1], |h| ≥ ½}` containing
  all values for `R ≥ start`; so `‖dT_R(z)‖ ≤ sup_K ‖DΦ‖ · (‖dU_R(z)‖ + ‖dTu(z+R)‖ + ‖dTv(z-R)‖ + sup|β'|)`. Here
  `‖dU_R‖ ≤ Λ₁` on `|s| ≤ 1` (N0a) and `= ‖dũ(z+R)‖` / `‖dṽ(z-R)‖` for `|s| > 1`; `‖dTu‖, ‖dũ‖ ≤ Λu` etc. from the fixed
  jet bounds. All constants are fixed before `R`.

Choice of fixed transports: N0b is **universal** in `Tu, Tv` (only `tailFormula` of `SphereStripTransport` and a jet
bound are used). The exported statement `UniformPreglueFrames` uses certified transports from
`exists_stripProductTransport_certified` (`SphereStripCertifiedTransport.lean:185`), chosen once per strip — available at
every stage, including `∅`. At `s ≠ ∅` the retained `selectedSection` frames also qualify (no certification needed;
their backgrounds bound their jets: `stripFrameJetBound_of_completedSection`, compiled), and so do the URI's
`SpliceModels.left/right.frame`; the right inverse should call N0b with the frames of its own exterior models.

### 3. Field-by-field (single sphere first, then the product)

| Field | Argument | Lemmas |
|---|---|---|
| `matrix` continuous on `Q` | composition: `U_R` (continuous), `Tu.matrix ∘ shift_R` (`continuous_lengthShift`), `β̃` (continuous on `[0,1]`), normalization on `h ≠ 0` (all of `Q` for `R ≥ start`; `= 1` off the neck incl. end columns), polynomial `Frame` | `CompactLengthShiftCore.lean:66`, `compactStripShift` (`CompactStripShift.lean:46`) |
| `orthogonal` | `U_R, g` orthonormal ⇒ `Frame(U_R,g) ∈ SO(3)` (det = `(x⨯y)·(x⨯y) = 1`, `triple_product_eq_det`, `cross_dot_cross`); transpose; `Π_R ∈ SO(3)` | `spherePairRotationMatrix_mem_specialOrthogonal` (`SpherePairRotation.lean:36`) |
| `transport` | `Π_R b_R = c` (`spherePairRotationMatrix_mulVec`, `:43`), `Frame(c,f₀)ᵀ c = e₀`, `Frame(U,g)e₀ = U` | — |
| `smooth` | strip coordinates: `U_R` smooth (`straightened_smooth`, `contMDiff_unitSphere_raw` `SphereRawTransport.lean:32`), `z ↦ Tu(z+R)` (`(Tu.coords d).smooth` and `closedStrip + (R,0) = closedStrip`), `β`, `Φ` smooth on `h ≠ 0` | `StripProductTransport.matrixMap_smooth` (`:71`), `lengthShift_stripParameter` (`:104`) |
| `tailFormula` (`-`) | for `q.1 ≤ r' := min(stripParameter(-1), stripParameter(s_u - R))` (`r_u ∧ ½ = stripParameter s_u`, `r_u` from `Tu`): `T_R = Tu(shift_R q)·K_R` and `Tu`'s formula at the shifted column; columns of `ũ` at `lengthShift R q.1` = columns of `U_R` at `q.1` ⇒ same `n, p`, `A' := A · leftAlign R` | `compactStripShift_finite`, `preglue_straightened_left`, `Strip.atOutput` (`StripCore.lean:68`) |
| `tailFormula` (`+`) | same with `Tv`, `rightAlign R` | `preglue_straightened_right`, `Strip.atInput` |
| record `jet_le` | value slot: `|t| ≤ 1`, raw `≤ 1`, matrices of `SO(3)` bounded; derivative slots: `‖dU_R‖` (N0a on `|s| ≤ 1`, fixed jets off it by local equality `fderivWithin` congruence as in `exists_preglueCoefficientSection`), `‖dT_R‖` (compact chain rule) | `mixedStageCompatibleCoreSpatialFeatureMap_time`, product `fderivWithin` (pattern `OrdinaryStagePreglueRawBackground.lean:100`) |
| `left_eq`/`right_eq` | algebra above, `β = 0/1` | `Frame` equivariance (checked, §6) |
| `leftAlign_mem`, `rightAlign_eq` | `SO(3)` closure, `Eu Euᵀ = 1` | — |
| `leftAlign_tendsto` | `b_R = U_R(0,½) → c` (N0a at `z = (0,½)`), continuity of `spherePairRotationMatrix` at `(c,c)` | `contDiffOn_spherePairRotationMatrix` (`:77`), `spherePairRotationMatrix_self` (`:50`) |
| `window_tendsto` | uniform convergence of `U_R, L f₀, Rr f₀, Π_R` on the window, uniform continuity of `Φ` on `K` | — |
| `start` | max of: existence of the construction (`eventually_exists_originalConstruction`, compiled), N0a thresholds for `Λ₁` and for closeness `η₀` (gives `b_R + c ≠ 0` and `|h| ≥ ½`), end-continuity thresholds of `Tu, Tv` | — |
| `map`, `construction` | `Classical.choose` of the eventual existence (junk below `start`) | — |

### 4. Packages

#### N0a — neck control and fixed strips (900–1,400 lines), stage-dependent; give to a fresh agent
Statements (compiled, `Frames/Interfaces.lean`): `PreglueNeckControl` (per pair), `UniformPreglueNeckControl`
(stage form), `FixedStripFrames`.
* *Neck, height stage* (350–450): from `h` (`cases`), `PhysicalPreglue` ⇒ `stripMap m = chordFlowChartPreglue …` on
  `closedStrip`; `exists_weightedPhysicalPreglue` (`OrdinaryStagePreglueResidual.lean:62`): on the buffer `|s| ≤ 2`,
  `stripMap m = chordFlowChartTube (t, η_R)` hence (with the stage Hamiltonian) `U_R = chart.symm ∘ η_R`; `η_R → 0`
  uniformly on the buffer (`eventually_chordFlowPreglue_coordinate_buffer`, any radius); `‖Dη_R‖ ≤ C e^{-κR}` on the
  window (open in `t`: extend to `t ∈ {0,1}` by continuity of `fderivWithin` on the buffer); `D(raw ∘ chart.symm)`
  bounded on the closed coordinate ball (compactness). Closeness: `chart.symm 0 = middle.val chordStart`.
* *Neck, base stage* (400–600): `BasePregluePacket.map_formula` (`OrdinaryStagePreglueBase.lean:227`), per vertex the
  same argument for the local chart preglue in `baseChart middle j` (local tails: `exists_trineHeight_uniform_C1` as in
  the private `exists_baseStrip_raw_tails`, `OrdinaryStagePreglueBaseBackground.lean:76`, `import all`), and
  `base_chordFlow_local` (`OrdinaryStagePreglueBaseAxes.lean:94`) to identify the global straightening blockwise.
* *Fixed strips* (150–300): `exists_stripProductTransport_certified` + `exists_jetBackground_of_raw_tails`; raw tail
  decay of a fixed straightened strip: height — `stageWeight_endDecay` (`SelectedWeight/ConsumerFit.lean:83`) and
  `exists_closedStrip_tail_C1_smoothReadout` (`TailChartReadout.lean:36`) exactly as in `exists_preglueCoefficientSection`
  (shift `0`); base — the private `exists_baseStrip_raw_tails`. Jet bound := `‖background‖`.
* Risks: dependent `cases` on `OriginalConstruction` at a fixed stage (do `cases` at general `s` first);
  base-stage product bookkeeping (`blockAssemble`, `vertexDartEquiv`, `toPi`); window open in `t`.

#### N0b — the spliced transport (1,400–1,900 lines), stage-independent; `sfa` continues here (`Frames/Transport/`)
Statement (compiled): `SplicedPreglueFrames` ⇒ `PreglueFrameFamily`. Modules:
1. `FrameAlgebra` (150–200): `Frame`, `SO(3)` membership, equivariance `M(x⨯y) = Mx ⨯ My` (via adjugate — a
   20-line feasibility check compiled, §6), `Frame(c,f₀)ᵀ c = e₀`, unit `f₀ ⊥ c`.
2. `Compactified` (150–200): `β̃`, `lengthShift` monotone/inverse, end-column constancy of `Tu, Tv`, end columns of
   `ũ, ṽ` equal `c`, exterior column identities of `U_R` incl. the compactified end column.
3. `Splice` (300–400): single-sphere data and `SphereStripTransport` fields except tails.
4. `Tails` (150–200): both tail formulas.
5. `Window` (200–300): uniform convergences, `|h| ≥ ½`, `b_R + c ≠ 0`, `Π_R → 1`, `window_tendsto`, `leftAlign_tendsto`.
6. `Derivative` (300–400): compact chain-rule bound and `jet_le`.
7. `Main` + `Audit` (150–200): product over darts, the record, `splicedPreglueFrames : SplicedPreglueFrames G φ`.
* Risks: continuity on the compact square at the two end columns (handled by exact exterior identities there);
  `fderivWithin` chain rule on `closedStrip` (`UniqueDiffOn`; the lemma `uniqueDiffOn_closedStrip` is private in
  `Native/BlockF2TraceBound.lean:35` — `import all` or reprove); norm conventions (sup norms on `Fin 3 → ℝ`,
  scoped operator norm on matrices, dot-product normalization); elaboration of jet terms whose types depend on
  `(construction R hR).physical`.

#### Assembly (compiled, `Frames/Assembly.lean`)
`uniformPreglueFrames_of_packages`, `uniformPreglueJets_of_frames`, `uniformPreglueJets_of_packages`
(N0a ∧ N0b ⇒ frozen `UniformPreglueJets`), `framedRestoredPreglueExists_of_framePackages` (+ frozen N0c ⇒
`FramedRestoredPreglueExists`, via `Nonlinear.framedRestoredPreglueExists_of_packages`),
`PreglueFrameFamily.eventually_jet_le`, `PreglueFrameFamily.exists_retained`, `framedRestoredPreglueExists_of_retained`,
`stripFrameJetBound_of_completedSection`. Proved in `Interfaces.lean`: `eventually_exists_originalConstruction`,
`exists_stageAxes`, `uniformFramedCoefficientSections_of_retained`. Audit: `AssemblyAudit.lean` (three axioms each).

### 5. Base stage

Nothing in N0b differs: `FullPhysicalPreglue` gives the exterior identities at `∅`, `baseAxes` gives the Hamiltonian
(`base_height`), fixed transports come from `exists_stripProductTransport_certified`. Only N0a differs (vertex product of
local preglues in the local charts). The base stage is therefore covered by the statements and not an obstruction
for this action. (Separately, the uniform right inverse at `∅` still needs `mixed-regularity--base-stage`.)

### 6. Checks done

* Strict builds: `Frames/Interfaces.lean`, `Frames/Assembly.lean`, `Frames/AssemblyAudit.lean` (logs `sfa_*.log`).
* Feasibility (`leanq check`, scratch file, Mathlib only): `(M x) ⨯₃ (M y) = adj(M)ᵀ (x ⨯₃ y)` by `fin_cases; simp; ring`,
  `adj M = Mᵀ` on `SO(3)`, hence rotations commute with `⨯₃` — compiled (exit 0).

### 7. Frozen statements and base modules: findings

1. `Nonlinear.UniformFramedCoefficientSections` (frozen) does not retain the transport of the restored preglue
   (`∃ B, B.map = m ∧ UniformlyFramed …`). The right inverse needs the restored preglue *whose transport is* the
   spliced one (to read the exterior conjugacy). Added `RetainedFramedCoefficientSections` (transport matrices of `B`
   equal those of `T`) with the proved implication to the frozen Prop; `sfc`'s sharper lemma (restored preglue built on
   the given `h, a, T`) proves it by `rfl`. Not a falsity, only an information loss.
2. `Nonlinear.UniformPreglueJets` (frozen) is true as written and needs no certified tails; it forgets the spliced
   form, hence the exported record `PreglueFrameFamily`.
3. The NL plan's N0b (blend on the neck, `f := g_R(midpoint)`) and the URI plan's A1 (splice on `|s| ≥ R/16`, stabilizer
   angle) are replaced by the fixed window `|s| ≤ 1`, the tangent-vector blend and the explicit alignments
   `Euᵀ Π_R`, `Evᵀ Π_R` (no angles, no `R`-dependent splice region).
4. `uniqueDiffOn_closedStrip` and `exists_baseStrip_raw_tails` are private (need `import all`).
5. The retained `selectedSection` frames are usable as fixed transports at `s ≠ ∅` (bounded jets; certification is not
   needed), contrary to the URI plan's §9.5 concern, which matters only for constructions that need certified tails.

### 8. N0b: closed (5 Dec)

`theorem splicedPreglueFrames : SplicedPreglueFrames G φ` (`Frames/Transport/Main.lean:74`), strict builds, audit
`Frames/Transport/Audit.lean` (121 enforced three-axiom guards, `example`s). Modules (lines): FrameAlgebra 241,
SpliceFunction 197, Compactified 271, Splice 307 (incl. the tail formulas), Window 132, Derivative 191, Instance 321,
JetBound 209, Main 178, Audit 515. Construction exactly as §2 (`orthoVec` gives `f₀`, `spliceCutoff` gives `β`,
`splicedTransport` is defined for every `FullPhysicalPreglue`); the record's alignments are `Euᵀ Π_R` / `Evᵀ Π_R`
for `R ≥ start` (junk `1` below). Only `tailFormula` of the fixed transports and their jet bounds are used: no
certified tails, no `StageWeight`. Deviation from §4: modules regrouped (Tails merged into Splice; SpliceFunction,
Instance, JetBound added); size 2,050 proof lines vs. the 1,400–1,900 estimate.
