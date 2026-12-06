# Neck continuity of the retained frames (strip-gluing--stage-neck-continuous-frames)

Tracked copies of the statement referee report and of the design plan cited by the blueprint records of the Claude stage-gluing lane (the `research/` folder is not tracked). Sources are named above each document.


---

## Referee ncref: neck continuity of the retained frames and the re-choice of retainedFrames

Source: `research/agents/weight_actions/neckcontinuity/referee/REPORT.md`

## Referee report `ncref` (6 Dec 2026): neck continuity of the retained frames and the re-choice of `retainedFrames`

Transcribed by the coordinator from the referee's final message (the referee could not write outside its folder),
condensed, with every verdict and required change kept. The referee's own files are
`research/agents/stage_gluing/neck_continuity/referee/ncref_Check.lean` and its logs.

### Verdict

The Lean passes: it proves what the action `strip-gluing--stage-neck-continuous-frames` is meant to say and it is not
vacuous. The planned re-choice of `retainedFrames` is safe: no published statement or proof depends on the body of
`retainedFrames`. Nothing in the Lean blocks. Two conditions for the record: the complete reverse closure of
`Frames/Main.lean` must be rebuilt (67 modules at the time of the report, not 64: three general-family modules of
`Recovery/` were added since the count), and the record texts must be the ones given below.

### Compiled check

`ncref_Check.lean`: strict, exit 0, empty log, no `sorry`, no warnings; 26 enforced guards, all
`[propext, Classical.choice, Quot.sound]`.

- `ncref_exists_unfolded`: the existence statement with every binder explicit and the predicate unfolded into its
  five clauses, from `existsNeckContinuousRetainedFrames`.
- `ncref_exists_uniform`: the topologies made explicit — the map and matrix clauses are uniform convergence on the
  whole compact square, both ends included; the jet clause is an ε-statement on the whole closed strip.
- `ncref_planned_type`: the planned body `retainedFramesOf G φ (existsNeckContinuousRetainedFrames G φ) hw u v` has
  definitionally the type of the published `retainedFrames`.
- `ncref_rechosen`: for the planned body: its five clauses; continuity in the neck length of the centres and of the
  transport matrices of its restored preglues; two published field-only consequences (the remainder estimate and the
  eventual framing).
- `ncref_base_stage`: at the base stage, under the hypotheses of the base inverse, the planned body is
  neck-continuous and carries the published base right inverse (both onto premises discharged).
- `ncref_base_stationary`: non-vacuity at the base stage on actual objects (the stationary pair of every base chord).
- The frozen package statements hold with no hypothesis; N2, N3, N4 and N5 give the existence statement.
- Guards: the closing theorem and the assembly; the packages and shared lemmas (N1, N2, N3a, N3, N4, N5a, N5,
  `fixedStrip_jetDerivativeTails`, `jointFeature_spec`, `continuous_straightened_family`); the retained choice and its
  two specifications and the current `retainedFrames`; the base-stage results used; the referee's own theorems.

### The Lean against the statement

- The predicate (`NeckContinuity/Interfaces.lean:98–110`): the preglue map and the transport matrices are continuous
  into continuous maps on the compact square with the compact-open topology, i.e. uniformly in (s, t) including both
  compactified ends; both alignments are continuous matrices; the jet clause is uniform convergence on the whole
  closed strip ℝ × [0, 1] at every neck length of the ray. The jet is the true first jet (time, raw straightened
  positions, transport matrices, and their derivatives within the closed strip in both directions).
- The ray `[start, ∞)` is the whole domain of the family.
- The predicate is neither too weak for the planned consumers nor weaker than the record wording. It does not give,
  and the record must not claim, continuity of the literal chart planes or of the restored tubes, radii, coefficient
  sections, offsets and regions. It is per pair; nothing is uniform in the pair.
- The existence statement has the same binders as the published nonemptiness theorem, and its witness is a genuine
  retained framed family of the published structure.
- One family throughout the assembly: a single spliced family from N2 started past the thresholds of N3 and N5; N3,
  N4 and N5 are applied to that same family and to the same certified transports.
- The per-neck choice of the preglue certificate is harmless: N3 is stated for every ray of certificates and N3a's
  formula holds for every certificate. The uniqueness lemma N1 is proved but used nowhere; docstrings saying N3
  consumes it were false (corrected by the coordinator).
- N5/N5a cover the closed strip by three regions; decay at both ends for both stage kinds: the base stage through the
  C¹ tails of the local factor strips, the height stages through the decay clause of the stage weight, the matrix
  derivatives through the certified tails.
- `retainedFramesOf` has the same binders and type as the published `retainedFrames`, with its specification.

### The re-choice

Use sites: every occurrence of `retainedFrames` under `JainFirst/` was read (260 in 40 files, comments included).
No unfolding, rewriting or specification-of-choice use; the nonemptiness theorem is used only in `Frames/Main.lean` and
its audit; no `import all` of that module. No import cycle. Preserved: the type, every statement's text, every proof,
the axioms, every field-derived property. Not preserved: the identity of the witness (no equality with the earlier
choice; start, bound, radius, axes, transports and restored preglues may differ), and hence the derived choices
(`retainedCorrection`, `allStageCorrectionFamily`), and old build receipts.

Also required: (a) rebuild the full reverse closure, recomputed right before the rebuild; (b) commit the
neck-continuity sources and audits in the same change; (c) in `Frames/MainAudit.lean` add guards for
`retainedFrames_neckContinuous` and the existence theorem and a definitional pin of the new body, keeping the existing
guard; (d) fix docstrings that become false or stale (`RightInverse/Retained/Interfaces.lean:25`, `Frames/Main.lean`,
`NeckContinuity/Retained.lean`, `NeckContinuity/Interfaces.lean`, the N1 claims in `Packages.lean` and `Assembly.lean`);
(e) announce in the coordination file to the lanes whose modules are rebuilt.

### Inputs of the action

`strip-gluing--stage-uniform-frames` (the structures, the fixed strip frames, the neck control, the coefficient
sections, the axes, the transport construction lemmas), `strip-gluing--stage-preglue` (the original construction and
its formulas, its eventual existence) and `mixed-regularity--selected-weight` (the stage weight and its decay clause)
are used. `mixed-regularity--selected-end-jets` and `mixed-regularity--base-stage` are not used. The base-stage decay
is a supporting lemma (not the statement of an action), covered through uniform-frames; cited in the evidence. No
arrow back to uniform-frames.

### Records that get an evidence sentence after the complete rebuild

- Tailored sentence: `strip-gluing--stage-uniform-frames`.
- The consult's sentence: `uniform-right-inverse--proper-stage`, `uniform-right-inverse--base-stage`,
  `strip-gluing--stage-pair-correction`, `strip-gluing--base-pair-correction`,
  `strip-gluing--stage-completed-correction`, `strip-gluing--stage-smooth-recovery`,
  `strip-gluing--stage-physical-equation`, `strip-gluing--stage-finite-energy`,
  `strip-gluing--stage-class-addition`, `gluing-convergence--proper-stage-total-energy`,
  `gluing-convergence--proper-stage-physical-jets`, `local-index-gluing--proper-stage-recovered-index-two`; for those
  whose statements involve the retained corrections, with the added clause that the retained corrections are the
  choices for the new family and are not claimed equal to the earlier ones.
- Evidence-only mention, files not rebuilt (`nonlinear-estimates--proper-stage`, `preglue-error--proper-stage`): at
  most "retainedFrames_remainderEstimate, cited above, holds for every retained family and is rechecked on the new
  choice."
- Rebuilt only, no mention: no sentence; receipts in the metadata.

### Required changes

- **H1.** Rebuild the full reverse closure of `Frames/Main.lean` at integration time; until it passes, the action is
  not recorded as Formalized and no evidence sentence is added.
- **M1.** Use the referee's texts for the action's statement, assumptions, evidence and files (every weight, the
  topologies, the pair quantifiers; "continuity at every neck length, uniformly in the strip point", not "uniform
  continuity in the neck parameter").
- **M2.** The evidence sentences as listed above.
- **M3.** `Frames/MainAudit.lean`: two new guards and the definitional pin.
- **M4.** The stale and false docstrings.
- **M5.** Commit the sources and audits with the change; the unused uniqueness module is not among the action's files.
- **L1–L4.** A docstring that overstates what the consumers need from the predicate; transitive imports of the new
  modules by unrelated records (no mathematical cycle; noted in the metadata); an unused import; elaboration time of
  the new body (settled by the rebuild).


---

## Design plan: neck continuity of the retained frames

Source: `research/agents/weight_actions/coherent/neck-continuity-PLAN.md`

## B0: neck continuity of the retained frames (architect `b0a`, 6 Dec 2026)

Status: **statements frozen and strictly built. The existence theorem is not proved (planned, N1–N6).**
`retainedFrames` has not been redefined. No existing file was edited. No git command that changes
anything was run.

### 0. Verdict

1. **Design (confirmed, with one addition).** Keep `PreglueFrameFamily` and `RetainedFrames` as they
   are. Add a Prop-valued structure `NeckContinuousFrames W` with five clauses: `map`, `matrix`,
   `leftAlign`, `rightAlign` and `jet` (the C¹-in-(s,t) clause). Add the existence Prop
   `ExistsNeckContinuousRetainedFrames G φ`. Both are frozen and strictly built. The later change is
   one definition body in `Frames/Main.lean`.
2. **The redefinition is safe for the published statements.** All statements and proofs stay the
   same. There are 204 code occurrences of the term `retainedFrames`, in 29 files. Every one uses it
   only as a term, a record projection, or the `W` of a lemma that holds for every `W`. Nothing
   unfolds it or uses `Classical.choice_spec` on it. Only `Frames/Main.lean` changes. The rebuild
   covers 64 modules, about 30 minutes of serial compile.
3. **New obstruction, not in the survey.** Action B as the survey states it
   (`ContinuousWeightedSourceGaugeFamily` on the literal planes `(W.restored R _).nativeChart.planes`,
   which needs `base_forward = 1` and norm-continuous fields) **cannot be proved for any retained
   family, including the explicit spliced one.**
   - Those planes read the model fibre through the Mathlib chart frame of the unit sphere at the
     transport base point `U_R(½,½)`.
   - That chart is `stereographic' 2 (-x)`. Its orthonormal basis is `stdOrthonormalBasis` of `xᗮ`,
     a `Classical.choice`. Even its orientation is not determined.
   - The base point moves with the neck length `R`.
   - B0 is chart-free on purpose: it is about ambient positions and matrices. **B0 is sufficient for B
     after a constant fibre isometry `Θ_R ∈ O(2)^D` per neck (the "twist", §4).** B's frozen
     statement has to change to this twisted form. **This needs a user/referee decision before B1.**
4. **Proof plan.** Packages N1–N6, about 1.7–3.0k new lines plus an audit. The main risk is N5, the
   uniform convergence of the jets. The twist adds about 200–400 lines to B1.

### 1. Design decision and reasons

* Keep the structures and add a predicate rather than add fields to `PreglueFrameFamily` or
  `RetainedFrames`. Adding fields would change the type of every published statement's object, and
  every structure literal would need new arguments. With a predicate, the only edit to published code
  is the body of `retainedFrames`, plus one theorem `retainedFrames_neckContinuous`.
* **The clauses are ambient and chart-free.** They cover:
  - the literal preglue in `C(Square, Pt)`;
  - the transport matrices in `C(Square, M₃)`;
  - the two alignments in `M₃`;
  - the true first jet `mixedStageCompatibleCoreSpatialJetAt`: time, raw positions, matrices, and
    their within-derivatives in both strip directions.

  These are the quantities the existence proof can actually make continuous, and the ones every
  later consumer needs: the projector profiles `p` and `dp` of the trace planes, the jet background of
  the restored equation, and the coefficients.
* The neck set is the whole ray `[W.frames.start, ∞)`, with the subspace topology of ℝ.
  - `map` and `matrix` use the compact-open topology on the compact square. This is uniform in
    `(s, t)`, including both compactified ends.
  - `jet` is `TendstoUniformlyOn` on the whole closed strip at every base neck `R₀`, as `R → R₀`
    inside the ray.
  - Nothing is uniform in the pair: there is one predicate per pair, and the finite carrier is
    handled by B2.
* `leftAlign` and `rightAlign` follow from `matrix` together with `left_eq`/`right_eq`, or from
  `rightAlign_eq`. They are kept as fields because the URI and exterior patches consume the
  alignments directly, and they cost about 20 lines.
* `map` and `matrix` would follow from `jet` by density of the strip in the square. They are kept
  explicit because B1 needs them on the compact square, including the ends.

### 2. Frozen statements (verbatim)

File `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean`, namespace
`JainFirst.Unconditional.StageGluing.Frames.NeckContinuity`. Section variables are the implicit data of
`RetainedFrames` (`G φ axes₀ ε F aL P δ hw s input middle output u v`).

```lean
-- :64
abbrev NeckRay (W : RetainedFrames G φ hw u v) : Type := Ici W.frames.start
-- :68
abbrev neckCore (W : RetainedFrames G φ hw u v) (R : NeckRay W) : MixedStageCompatibleCoreMap G s :=
  FullPhysicalPreglue.core G ((W.frames.construction R.val R.property).physical G φ P)
-- :76
abbrev neckJet (W : RetainedFrames G φ hw u v) (R : NeckRay W) (z : ℝ × ℝ) :
    RoundGraphSpatialJetFeatures E :=
  mixedStageCompatibleCoreSpatialJetAt G W.axes (neckCore W R) (W.frames.transport R.val R.property) z
-- :98
structure NeckContinuousFrames (W : RetainedFrames G φ hw u v) : Prop where
  map : Continuous fun R : NeckRay W ↦ W.frames.map R.val
  matrix : ∀ d : Dart E,
    Continuous fun R : NeckRay W ↦ ((W.frames.transport R.val R.property).coords d).matrix
  leftAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.leftAlign R.val d
  rightAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.rightAlign R.val d
  jet : ∀ R₀ : NeckRay W,
    TendstoUniformlyOn (fun R : NeckRay W ↦ neckJet W R) (neckJet W R₀) (𝓝 R₀) Floer.closedStrip
-- :119
def ExistsNeckContinuousRetainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ W : RetainedFrames G φ hw u v, NeckContinuousFrames W
```

* Strict build: `leanq.py build … --agent b0a --memory-mb 8192`, exit 0, no output (`b0a_interfaces1.log`).
* Audit `NeckContinuity/InterfacesAudit.lean`: enforced three-axiom guards for `NeckContinuousFrames`,
  `ExistsNeckContinuousRetainedFrames` and `neckJet`. Strict build exit 0 (`b0a_audit1.log`). There are
  no theorems in `Interfaces.lean`.

### 3. Where the current existence proof loses continuity

The original construction is explicit. Continuity is lost in three places:

1. **`Frames/Transport/Main.lean:74–114` (`splicedPreglueFrames`) — the main loss.** It builds the
   explicit family and then exports only `Nonempty (PreglueFrameFamily …)`, through the Props
   `SplicedPreglueFrames` (`Frames/Interfaces.lean:265`) and `UniformPreglueFrames` (:283). After that:
   - `nonempty_retainedFrames_of_packages` (`Frames/Retained.lean:96–108`) re-extracts some `W`;
   - `retainedFrames := Classical.choice (nonempty_retainedFrames …)` (`Frames/Main.lean:90–98`) picks
     an arbitrary element of `RetainedFrames`.

   The fields of `RetainedFrames` leave a lot free:
   - `leftAlign R` is constrained only by `leftAlign_mem` and `leftAlign_tendsto`;
   - on the window `|s| ≤ 1` the transport is constrained only by `jet_le`, `window_tendsto` and being
     a rotation transport, so it is free up to a q-dependent rotation about `U_R(q)`.

   So the chosen family may jump in `R`.
2. **`Transport/Main.lean:84–86`: `mp R := (∃ m, OriginalConstruction … R m).choose`.** This is a
   per-neck choice of the literal preglue. It is harmless: the preglue is unique at every neck. At
   height stages `PhysicalPreglue` pins `stripMap m = chordFlowChartPreglue …`
   (`Pairwise/OrdinaryStagePreglue.lean:109`); at the base stage `BasePregluePacket.map_formula`
   (`Pairwise/OrdinaryStagePreglueBase.lean:227`) does. Both pin the map on the closed strip, and the
   strip is dense in the square. The missing piece is a lemma (N1). The `map` clause even holds for
   the **current** `retainedFrames` once N1 and N3 are proved.
3. **`Frames/Retained.lean:107`: `choose B … using hB`.** This is a per-neck choice of the restored
   preglue. It is harmless for B0, because what B0 and its consumers read is pinned:
   - the planes are pinned by `restored_map`, `restored_transport` (the matrices) and
     `UniformlyFramed.1` (auxiliary axes `= W.axes`);
   - the background is pinned on the closed strip by `background_eq`;
   - the offset is pinned a.e. by `offset_ae`;
   - the tube is pinned by `compactTube_eq` and `compactTube_pullback`.

   What remains free is the radius (`≥ W.radius`) and the domain `U`.

The explicit alignment `leftAlign R = (endLeft Tu)ᵀ · spherePairRotationMatrix (U_R(½,½)) c`
(`Transport/Main.lean:101–103`, `Transport/Splice.lean:122`) and the explicit matrix
`spliceFrame c f (U_R(q), Tu(lengthShift R q.1, q.2) Euᵀ f, Tv(lengthShift (-R) q.1, q.2) Evᵀ f, β(q.1)) · Π_R`
(`Splice.lean:117–125`) are continuous in `R`. Only the continuity lemmas are missing (N4). The tools
exist: `continuous_lengthShift` (jointly in shift and point, `Floer/CompactLengthShiftCore.lean:66`),
`contDiffOn_spliceFrame` on `spliceOpen` (`SpliceFunction.lean:76`), and `Good` gives
`blend·blend ≥ 1/4` and non-antipodal `U_R(½,½)` and `c`.

### 4. The chart frame: why the literal planes cannot be neck-continuous, and the twist

* `(W.restored R _).nativeChart.planes` is, by definition, `mixedStageCompatibleCoreSpatialPlanes G φ
  aux core T` (`OrdinaryStagePreglueSection.lean:273–275`).
* That is `branePlaneInFrame brane (edge point) (T.tangentFromModel q)`
  (`MixedStageCompatibleCoreSpatialPlanes.lean:78–90`).
* `tangentFromModel q` is the `mfderiv` of the rotation `T(q)` **at the base point `x = U(½,½)`**, read
  from the model fibre through `chartAt x` (`Floer/V4/PairExistence/StripProductTransport.lean:91–104`).
* Equivalently, in ambient terms (`mixedStageCompatibleCoreSpatialDirection_eq_native`,
  `MixedStageCompatibleCoreSpatialTube.lean:98`, and my scratch lemma below):
  `v ∈ planes ↔ T(q) · ι_x(v) ∈ T brane`, where `ι_x = mfderiv (↑) x : ℝ² → xᗮ`.
* Typechecked by `rfl` (`scratch/B0aChartFrame.lean`, `b0a_chartframe1.log`):
  ```lean
  theorem direction_eq_chartFrame (M) (x) (d) :
      mixedStageCompatibleCoreSpatialDirection G a u M x d =
        M d *ᵥ ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun y : UnitSphere ↦ (y : Vec3))
          (u.straightened a (stripTransportMidpoint, stripTransportMidpoint) d) (x d))
  ```
* In Mathlib:
  - `chartAt x = stereographic' n (-x)` (`Geometry/Manifold/Instances/Sphere.lean:336, 355`);
  - its basis is `OrthonormalBasis.fromOrthogonalSpanSingleton` (`InnerProductSpace/PiL2.lean:1143`);
  - that is `stdOrthonormalBasis`, a `Classical.choose` per subspace (`PiL2.lean:1058`).

  So `ι_x` is an isometry onto `xᗮ` with an **arbitrary basis, even an arbitrary orientation, for each
  line `ℝx`**. For the literal preglue, `x_R = U_R(½,½)` moves with `R`.
* The transports are in SO(3) (`SphereStripTransport.orthogonal`) and fix the base point, so they can
  absorb an SO(2) change of `ι` but not an orientation flip. Hence:
  - continuity of `R ↦ planes_R` in the model fibre cannot be proved, for any choice of retained
    frames;
  - a `ContinuousWeightedSourceGaugeFamily` of the literal planes forces that continuity (survey
    §B.4), so B as stated in `GlsStatements.lean` (`StageSplicedSourceData`) cannot be proved for any
    choice of retained frames.
* The same chart frame enters the compact tube direction and the coefficients `Gp` and `Fp`.
  Continuity in `R` of the restored equation in model coordinates (needed for action A's coherent
  family) has the same issue.
* Local S has no such issue: `chordSplicedPlanes` (`SpatialChordSpliceCompatibility.lean:165`) is built
  from fixed tubes and a fixed chart, so its neck dependence is pure translation.

**Fix (no change to any existing definition).** Twist by a constant fibre isometry per neck:

* Per dart `d`, set `Θ_{R,d} := ι_{x_R d}⁻¹ ∘ Π_{R,d}ᵀ ∘ ι_{c d}`. Here `c` is the straightened middle
  chord point and `Π_{R,d} = spherePairRotationMatrix (x_R d) (c d)` is the splice alignment of the
  construction. `Θ_{R,d}` is in O(2), possibly orientation-reversing, and constant in `(s, t)`.
* The twisted ambient frame is `T_R(q) Π_Rᵀ ι_c`. For the explicit family this is exactly
  `spliceFrame(c, f)(input_R q) · ι_c`.
* For an abstract `W` with `NeckContinuousFrames`, `Π_R` is computed from `W.frames.map`, so the
  twisted frame is continuous by `map` and `matrix`. It is defined once `x_R` is not antipodal to `c`,
  which holds for large `R` by the proved `uniformPreglueNeckControl`.
* The literal sources are then identified by `Θ_b ∘ g♯_{a→b} ∘ Θ_a⁻¹`, where `g♯` is a continuous
  gauge family of the twisted planes `(planes_b).comap Θ_b`. These maps are genuine isomorphisms of
  `StripW1p δ planes 4` and are isometric up to the gauges. They are C⁰ as read through the ambient
  frames, which do not depend on the chart. All estimates (URI bound, remainder constant, radius)
  transfer verbatim because `Θ` is an isometry.

Typechecked candidate (scratch, `scratch/B0aPackages.lean:280`):

```lean
structure TwistedStageSplicedSourceData (W : RetainedFrames G φ hw u v) where
  neck : ℝ
  start_le : W.frames.start ≤ neck
  twist : Ici neck → ((Dart E → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
  ambient_continuous : ∀ (q : ChordInterval × ChordInterval) (x : Dart E → EuclideanSpace ℝ (Fin 2)),
    Continuous fun b : Ici neck ↦ ambientFrame W ⟨b.val, start_le.trans b.property⟩ q (twist b x)
  gauges : ∀ a : Ici neck, ContinuousWeightedSourceGaugeFamily
    (fun b : Ici neck ↦ fun (side : Bool) (t : ℝ) ↦
      ((W.restored b.val (start_le.trans b.property)).nativeChart.planes side t).comap
        (twist b).toLinearEquiv.toLinearMap) a
```

Here `ambientFrame W R q x = mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R)
((W.frames.transport R.val R.property).matrixMap q) x`. The `ambient_continuous` clause keeps the twist
honest: the twist cannot hide a jump of the geometry. **Decision needed:** restate B (record and Lean
statement) in this twisted form; the record text says "C0 identifications … actual curved full trace
planes". A's coherent family must likewise be continuous in twisted coordinates.

### 5. What B1 and B2 need from B0

* **B1 (projector profiles).** `projectionContinuousWeightedSourceGaugeFamily`
  (`Pairwise/TrineSpatialGluingGaugeFamilyContinuous.lean:65`) needs `p, dp : α → Bool → ℝ →ᵇ End(Fibre)`
  with `Continuous (fun a ↦ p a b)` and `Continuous (fun a ↦ dp a b)` (sup norm over `s ∈ ℝ`),
  `ContDiff ℝ ∞ (p a b)`, `dp = deriv p`, idempotent, and `p v = v ↔ v ∈ planes♯`. Take
  `p♯_R(side)(s)` to be the orthogonal projector onto `planes♯_R(side, s) =
  {x | T_R(q_s) Π_Rᵀ ι_c x ∈ T_{edge_R(side,s)} brane}`. Each B1 input comes from:

  | B1 input | Source |
  |---|---|
  | sup-continuity of `T_R` on the boundary lines | `matrix` (uniform on the square) |
  | sup-continuity of `Π_R`, `x_R = U_R(½,½)` and the edge points | `map`, plus continuity of straightening in the compact-open topology |
  | `dp`: sup-continuity of `∂_s T_R(q_s)` and `∂_s U_R(q_s)` on the lines `t = 0, 1` | `jet` (restricted to the boundary lines) |
  | smoothness in `s` | `matrixMap_smooth`, `straightened_smooth` (pointwise in `R`) |

  Extra B1 lemmas, not continuity:
  - planes pinning: `nativeChart.planes = mixedStageCompatibleCoreSpatialPlanes G φ W.axes (neckCore W R)
    (W.frames.transport R _)`, via `import all` of `OrdinaryStagePreglueSection` and
    `OrdinaryStagePreglueEquation`, `restored_map`, `restored_transport`, `UniformlyFramed.1`, and
    `SphereStripTransport` ext (its only data field is `matrix`);
  - `ι_x` is an isometry: Mathlib `hasFDerivAt_stereoInvFunAux` (`Sphere.lean:139`) plus the basis repr;
  - the `fderivWithin` jet slot along the boundary direction equals `deriv` of the restriction;
  - smoothness of the brane projector in the point.

  **Sufficient.**
* **B2 (wrapper and common neck).** `StageSplicedSourceData` (twisted) for `retainedFrames G φ hw
  b.left.val b.right.val` for every `b : AllStageBrokenConfigurations G φ P`
  (`BaseCorrection/InterfacesBase.lean:135`). B0 provides `retainedFrames_neckContinuous` for every
  pair. The neck of each pair comes from `uniformPreglueNeckControl` (non-antipodal base point). The
  common neck is the maximum over the finite carrier (`finite_allStageBrokenConfigurations`), followed
  by restricting the gauge families from `Ici neck` to `Ici N`. **Sufficient.**
* **Later (coherent corrections, action A).** Continuity of the background (from `jet`), of the
  twisted coefficients `Θ⁻¹ Gp(·, Θ ·)` (from `jet`, the twist, and smoothness of `Gp`/`Fp` on a compact
  domain), and of the offset. The offset is supported in `|s| ≤ 1`, because the residual vanishes for
  `|s| > 1` (last clause of `PhysicalPreglue`), so its continuity follows from `jet` on the window. No
  further B0 clause is foreseen, so the redefinition should be needed only once.

### 6. Proof packages (acceptance statements typechecked: `scratch/B0aPackages.lean`, `b0a_scratch4.log`)

All are Props in the scratch file (line numbers there). Future modules go in
`Frames/NeckContinuity/`. None of them may import `Frames.Main`, because `Main` will import their
assembly.

| Id | Statement (scratch line) | Content | Size | Risk |
|---|---|---|---|---|
| N1 | `OriginalConstructionUnique` (:49) | `OriginalConstruction … R m → … R m' → m = m'`. Cases height/base; both sides `EqOn` the same formula on the closed strip; density (`denseRange_stripParameter.equalizer`, as in `Native/StripAnalysis/AmbientWeightedTopology.lean:47`). | 80–150 | low |
| N2 | `SplicedFormula` (:83), `ExistsSplicedFormulaFamily` (:112) | Copy of the `splicedPreglueFrames` term, keeping the witness: for every `N₀` a family with `N₀ ≤ start`, `Good` on the whole ray, matrices `= splicedTransport` matrices, `leftAlign = endLeftᵀ · align`. | 150–250 | low |
| N3a | `LiteralPreglueJointlySmooth` (:170) | On `|s| ≤ 2` the raw straightened preglue is one jointly `C^∞` function of `(R, z)` from some `N` on. Height: chart blend `chordFlowChartPreglue`; base: `basePreglueFormula` (vertex assembly of the same blends). Check the local-S parameter-smoothness modules first (`TrineSpatialGluingSmoothParameterBackground.lean`, `TrineSpatialGluingParameterBackground.lean`); they handle the same `chordFlowChartPreglue`. | 250–500 | medium |
| N3 | `OriginalConstructionContinuous` (:61) | From `N₀` on, every ray of certificates is continuous in `C(Square, Pt)`. Exterior: `m q = u.map (lengthShift R q.1, q.2)` on `q.1 ≤ stripParameter (-1)` (and the right analogue), with joint continuity of `lengthShift`. Window: N3a. Glue on the closed cover of the square; `ContinuousMap.curry`. | 200–400 | medium |
| N4 | `SplicedMatricesContinuous` (:127) | From N2 and `map` continuity: continuity of straightening in `C(Square, ·)`, `spliceFrame` on `spliceOpen` (`Good`), `spherePairRotationMatrix` off the antipode (`Good`, second clause), `lengthShift`; `rightAlign` via `rightAlign_eq`. | 250–450 | low–medium |
| N5a | `FixedJetTranslationContinuous` (:188) | The true jet of a fixed straightened strip in a certified transport is uniformly continuous under `s`-translation: the value and derivative slots have limits at both ends. Raw `C¹` tail decay as in `Neck/HeightStrips.lean:44` (from `StageWeight`) and `Neck/BaseStrips.lean:44` (local strips); matrix tails from `SphereStripCertifiedTails` and `StripProductTransportTailC1`; pattern `exists_jetBackground_of_raw_tails` (`OrdinaryStagePreglueRawBackground.lean:51`). | 300–500 | medium–high |
| N5 | `SplicedJetsContinuous` (:145) | Cover the closed strip by `s < -1`, `|s| ≤ 2` and `s > 1`. Exteriors: the jet is the translated fixed jet times the alignment (`hasFDerivWithinAt_translate`, `Transport/Derivative.lean:40`; N5a; N4 for the alignments). Middle: joint `C¹` of the explicit formulas (N3a and `spliceFrame`) on a compact `(R, z)`-set, then Heine–Cantor; identify `fderivWithin` with the partial derivative (`uniqueDiffOn`). | 400–700 | medium–high |
| N6 | `Assembly` (:205) ⟹ `ExistsNeckContinuousRetainedFrames` | Axes (`exists_stageAxes`), fixed certified transports with jet bounds (`fixedStripFrames`), neck control (`uniformPreglueNeckControl`), N2 with `N₀` above all thresholds, restored preglues via `PreglueFrameFamily.exists_retained` (`Frames/Assembly.lean:120`) and `Sections.retainedFramedCoefficientSections`, then the clauses from N3–N5. | 100–180 | low |
| Audit | — | Three-axiom guards and `example`s for every package theorem. | 60–100 | — |

Total about 1.7–3.0k lines.

* **Order:** N1 ∥ N2 ∥ N3a ∥ N5a → N3, N4 → N5 → N6 → audit → statement referee → user decision →
  redefinition and rebuild.
* **Parallel agents:**
  - A: N1 + N2;
  - B: N3a, then N3;
  - C: N5a;
  - D: N4, then N5, after the N2/N3a statements are compiled;
  - N6 last.

### 7. The later one-definition change, use sites, rebuild

**Change (only `JainFirst/Unconditional/StageGluing/Frames/Main.lean`):**

* Imports (lines 3–6): add `public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Main`.
  That module contains N6 and `exists_retainedFrames_neckContinuous`, the instance of
  `ExistsNeckContinuousRetainedFrames G φ` at `hw u v`.
* Lines 88–98: replace the body `Classical.choice (nonempty_retainedFrames G φ hw u v)` by
  `Classical.choose (NeckContinuity.exists_retainedFrames_neckContinuous G φ hw u v)`. The signature
  and binders are unchanged. Optionally update the docstring.
* After line 98, add
  `theorem retainedFrames_neckContinuous … : NeckContinuity.NeckContinuousFrames (retainedFrames G φ hw u v) := Classical.choose_spec _`.
* Keep `nonempty_retainedFrames` (lines 77–86) unchanged; `MainAudit.lean:44–46` audits it.
* `Frames/MainAudit.lean`: add guards for the two new theorems. The existing guard for
  `retainedFrames` (:48) stays `[propext, Classical.choice, Quot.sound]` if N1–N6 use only these.

The shape is simulated and typechecked as `retainedFramesNew` and `retainedFramesNew_neckContinuous`
(`scratch/B0aPackages.lean:220, 229`). A field-only consumer (`exists_remainderEstimate`) compiles
unchanged on the new choice.

**Use sites (checked by reading and by `scratch/b0a_uses.py`; closure by `scratch/b0a_revdeps.py`).** There are 204 code
occurrences of the term `retainedFrames` in 29 files:

* this lane: `StageGluing/{Frames/Main, Frames/MainAudit, RightInverse/Interfaces,
  RightInverse/Retained/{Interfaces, Main, Assembly, Comparison/Main, Exterior/{Main, Onto, Geometry},
  Middle/Main}, Correction/{Interfaces, Main, Audit, ErrorTransfer},
  BaseCorrection/{Interfaces, InterfacesBase, Main, Assembly, PairCorrection, PairCorrectionAudit,
  ErrorTransfer, ErrorTransferAudit}, Recovery/{Interfaces, Family, Main, Pointwise, Invariants, Jets}}`;
* other lanes: `Pairwise/NativeRestoredStageCorrection` (9), `NativeRestoredStageCorrectionFinite` (1),
  `NativeSelectedStageChainFredholmRecovered` (2).

Every occurrence is one of:

* the term in a statement;
* a projection (`.frames.start`, `.restored R hR`, `.axes`, `.radius`, …);
* `let`/`set W := retainedFrames …` (e.g. `RightInverse/Retained/Middle/Main.lean:60`, whose `hWdef`
  is unused; `Exterior/Onto.lean:107, 125`; `NativeRestoredStageCorrection.lean:127`);
* an argument to lemmas quantified over every `W : RetainedFrames`.

There is:

* no `unfold`/`delta`/`simp`/`rw`/`dsimp` with `retainedFrames`;
* no `Classical.choice_spec`, `choose_spec` or `Nonempty.some` on it;
* no mention of `nonempty_retainedFrames` outside `Frames/Main.lean` and `MainAudit.lean`;
* no `import all JainFirst.Unconditional.StageGluing.Frames.Main` anywhere.

Since `Classical.choice` does not reduce, no defeq check can have depended on the old body.

**Impact:** no source change outside `Frames/Main.lean`, `MainAudit.lean` (new guards) and optional
docstrings. Stale wording to update at publication:
* `RightInverse/Retained/Interfaces.lean:25` ("`retainedFrames` is a `Classical.choice`");
* the module docstring of `Frames/Main.lean`;
* the evidence of `strip-gluing--stage-uniform-frames`.

The modules `NativeRestoredStage{Native,Class,Energy,EnergyAdd,Equation,Recovery}` and
`NativeBaseStagePreglue{Class,Energy}` have `retainedFrames_*` names but take an arbitrary `W`. They are
not in the closure and need no rebuild.

**Rebuild:** the reverse import closure of `Frames.Main` has 63 modules, all tracked, about 11.9k lines.
* 42 are in `StageGluing` (Frames/MainAudit, RightInverse/Retained, Correction, BaseCorrection, Recovery);
* 21 are other lanes' `Pairwise` modules: `NativeRestoredStage{Correction, CorrectionAudit,
  CorrectionFinite, Displacement, Convergence, ConvergenceAudit, ResidualStability,
  ResidualStabilityAudit}`, `NativeBaseStageRetained{Neck, Comparison, Exterior, ExteriorInverse,
  ExteriorInverseFredholm, ExteriorInverseGeometry, Inverse, InverseAudit, InverseSelection,
  InverseWeight, Audit}`, `NativeSelectedStageChainFredholm{Recovered, Audit}`.

That is **64 modules with `Frames.Main` itself**. The last successful build times add up to about
1,750 s (58 of 64 have receipts), so about 30–35 minutes serial. The new `NeckContinuity` proof modules
come on top. `rebuild_folder.py` covers only the `StageGluing` part; the 21 `Pairwise` modules need
their own ordered leanq builds by the coordinator. They are other lanes' files: their sources are
unchanged, but their artifacts are republished.

### 8. Risks

* **Chart frame (decided by the user/referee, not by proof).** B and A must be stated in twisted
  coordinates (§4). Without that decision B1 cannot be finished; with it, B1 grows by about 200–400
  lines (the isometry `ι_x`, the construction of `Θ`, `ambient_continuous`).
* **N5/N5a:** decay of the first derivatives of the fixed straightened strips and of their transports
  at both ends, for the height stages (from `StageWeight`) and the base stage (from local strips).
  Bookkeeping at `|s| = 1` is avoided by the overlapping cover.
* **N3a:** joint smoothness of the chart blend in the neck parameter. The blend must stay in the chart
  target, which is why each statement carries a threshold `N₀`; the base stage needs the vertex
  assembly.
* **Dependent types:** `W.frames.transport R hR` lives over the core of `construction R hR`.
  Statements use `R : Ici start` and proof irrelevance, and it typechecked.
* **Rebuild of other lanes' modules:** needs coordination, but their sources do not change.
* **Object change:** the uniform frames, URI, pair/completed correction and six recovery actions will
  refer to a different chosen family. Their statements and proofs are unchanged. The blueprint evidence
  needs a sentence; the coordinator decides that with the referee.

### 9. Verdict on the redefinition

**Safe.** After N1–N6 the only source change is the body of `retainedFrames` in `Frames/Main.lean`,
plus one import and one new theorem. Every published statement keeps its literal text, and every proof
compiles unchanged, because no proof depends on the definitional value of `retainedFrames`. The rebuild
of the 64 modules re-checks this. Nothing breaks.

What it does **not** do on its own: it does not make B as surveyed provable. B must be restated with
the chart-frame twist (§4). That is a user/referee decision to take before B1 starts, ideally before the
redefinition, so that any extra clause can go into the same rebuild. None is foreseen.

### 10. Files, builds, logs, resume

* `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean` (128 lines): strict build
  exit 0 (`b0a_interfaces1.log`, empty).
* `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/InterfacesAudit.lean` (26 lines): strict
  build exit 0 (`b0a_audit1.log`, empty).
* Scratch checks (`leanq.py check`), both exit 0:
  - `scratch/B0aPackages.lean`: `b0a_scratch1.log` (missing `open Matrix`), `b0a_scratch2.log`,
    `b0a_scratch3.log`, `b0a_scratch4.log` (final);
  - `scratch/B0aChartFrame.lean`: `b0a_chartframe1.log`.
* **Resume point:** the next step is the user/referee decision on the twisted B, then packages
  N1, N2, N3a and N5a in parallel (statements in `scratch/B0aPackages.lean`).

### 11. Follow-up (6 Dec, coordinator's requests): packages promoted, N6 assembled

All strict builds below were run with `leanq.py build … --agent b0a --memory-mb 8192` and exited 0 with
empty logs. None of these modules imports `Frames.Main`.

| Module | Lines | Content | Log |
|---|---|---|---|
| `Frames/NeckContinuity/Packages.lean` | 232 | the nine package statements (N1–N5a); the texts are byte-identical to `scratch/B0aPackages.lean` (checked by script); only the namespace changed, from `…NeckContinuity.Scratch` to `…NeckContinuity`, and each docstring gained a "consumed by" line; it imports only `NeckContinuity.Interfaces` and `Frames.Transport.Main` | `b0a_packages1.log` |
| `Frames/NeckContinuity/Assembly.lean` | 74 | **proved** `existsNeckContinuousRetainedFrames_of_packages (hN2 : ExistsSplicedFormulaFamily G φ) (hN3 : OriginalConstructionContinuous G φ) (hN4 : SplicedMatricesContinuous G φ) (hN5 : SplicedJetsContinuous G φ) : ExistsNeckContinuousRetainedFrames G φ`; the retained record is built here (see below) | `b0a_assembly1.log` |
| `Frames/NeckContinuity/Retained.lean` | 80 | `retainedFramesOf G φ hEx hw u v := Classical.choose (hEx hw u v)` (same binders as `retainedFrames`), `retainedFramesOf_neckContinuous` (its specification), `retainedFramesOf_remainderEstimate` (a record-field consumer, unchanged) | `b0a_retained1.log` |
| `Frames/NeckContinuity/AssemblyAudit.lean` | 78 | enforced three-axiom guards for the four declarations above; `example`s: N2–N5 ⟹ the frozen existence statement, and the planned theorem `retainedFrames_neckContinuous`, proved by the specification lemma for a simulated `retainedFramesSim` with the same binders | `b0a_assemblyaudit1.log` |

**How N6 builds the retained record.** All inputs below are already proved:

* `exists_stageAxes`;
* `fixedStripFrames` (twice: once for `u`, once for `v`);
* `uniformPreglueNeckControl`;
* the family of N2, started at `max N₃ N₅`;
* `PreglueFrameFamily.exists_retained` with `Sections.retainedFramedCoefficientSections`, then
  `choose`, as in `nonempty_retainedFrames_of_packages`.

The clauses then come from N3 (`map`, applied to `W.start`, `W.map`, `W.construction`), N4 (`matrix`,
`leftAlign`, `rightAlign`) and N5 (`jet`). **Nothing is left for N6.**

* **Remaining work:** the four package theorems N2–N5. N1 is consumed only inside N3, and N3a and N5a
  only inside N3 and N5.
* **Closing:** `existsNeckContinuousRetainedFrames G φ := existsNeckContinuousRetainedFrames_of_packages G φ
  N2 N3 N4 N5`.
* **The later change in `Frames/Main.lean`:**
  - body `retainedFramesOf G φ (NeckContinuity.existsNeckContinuousRetainedFrames G φ) hw u v`;
  - new theorem `retainedFrames_neckContinuous := retainedFramesOf_neckContinuous G φ _ hw u v`;
  - one import (the module that proves `existsNeckContinuousRetainedFrames`; it must import
    `Assembly.lean` and `Retained.lean` and must not import `Frames.Main`).

**No statement changed versus the scratch.** A naming note for whoever writes the closing: the
existence theorem is meant to be `existsNeckContinuousRetainedFrames`, the instance of the frozen Prop.
§7 calls the same object `exists_retainedFrames_neckContinuous`; either name works.

`Frames/NeckContinuity/Unique.lean` and `Spliced.lean` (N1 and N2) belong to the proof agents. I did
not touch them.
