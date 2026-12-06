# Statement & Full-Contract Referee Report (`cylindrical-test-curves--stationary-regularity & --cross-regularity`)

Tracked copy of the independent referee report cited by the blueprint records for `cylindrical-test-curves--stationary-regularity & --cross-regularity`.

---

Source: `research/agents/cyl_aligned_regularity/referee/REPORT.md`

## Independent Full-Contract and Same-Witness Referee Audit: `CylindricalRegularity/Aligned`

### Verdicts

| Blueprint Action | Verdict | Recommendation |
|---|---|---|
| `cylindrical-test-curves--stationary-regularity` | **PASS WITH MINOR NOTES** | Ready to record `Formalized` (`status: "proved"`). Zero blocking defects; zero Lean changes required. |
| `cylindrical-test-curves--cross-regularity` | **PASS WITH MINOR NOTES** | Ready to record `Formalized` (`status: "proved"`). Zero blocking defects; zero Lean changes required. |

Both verdicts reflect a complete mathematical, contract, quantifier-order, same-witness, consumer-fit, non-vacuity, axiom, and receipt audit. The minor notes below concern documentation wording (`Audit.lean:16-18`) and downstream cap-assembly bookkeeping only; neither weakens any theorem or blocks closure of either action.

---

### Scope & Method

Files audited (all additive; zero tracked Lean modules edited):
- `JainFirst/Unconditional/CylindricalRegularity/Aligned/Interfaces.lean` (`sha256: aec5780d15451f83a55b5305abaafd19cca441bcaf14174ed9c0e1fb4a7c71ab`)
- `JainFirst/Unconditional/CylindricalRegularity/Aligned/Stationary.lean` (`sha256: cf904c67cc41ec73ddb5d1364d0ff256b6b9494ae19ffc1f3fcfdd22f5f75612`)
- `JainFirst/Unconditional/CylindricalRegularity/Aligned/Cross.lean` (`sha256: 1c8521313411f73c5d5a67995cbb48b8cdd6ef07a89fa3995572a695fac8cf00`)
- `JainFirst/Unconditional/CylindricalRegularity/Aligned/Main.lean` (`sha256: 414009868bdfd07c40444bc4531d096c1e87c6cfde8e125a679d7f2b70c640e6`)
- `JainFirst/Unconditional/CylindricalRegularity/Aligned/Audit.lean` (`sha256: 4ffb49d6e2ad6f444d3d6c00ce5bce26dece453ae1726fc5d4336161c1bf2c8c`)

Cross-checked against:
- Committed `blueprint/milestones.json` entries (verified identical to `origin/main` at `19b9519` and `806a131` for these nodes) for `cylindrical-test-curves--stationary-regularity`, `--cross-regularity`, `--all-strip-regularity`, `--all-strip-fredholm`, `--aligned-reference-cylinder`, `--end-family-weight-cap`, `--diagonal-regularity`, `--diagonal-split-transfer`, `--end-data-regularity`, `--selection-conjugacy`, `--admissible-perturbations`, `--member-chords-finite`, `--member-frozen-neighbourhoods`, `--member-chord-protection`, `--actual-brane-attachment`, `--label-transversality`.
- Earlier referee report `blueprint/evidence/cylindrical-cross-regularity-referee.md` (crref, 5 Dec 2026), which had properly kept both actions Open pending construction of `F(p, s)` and `(p, b)`-uniform closure.
- Upstream/sibling/downstream Lean modules: `CylindricalAlignedMembers/{Construction,Chords,Frozen,Protection,Readback,FredholmStatements,FredholmSections,Fredholm}.lean`, `CylindricalRegularity/{Interfaces,Assembly,Main,StationaryMain,Stationary/Family,Cross/Main,Cross/JointSection,Cross/Classification,Conjugacy/Main,Diagonal/Interfaces,Diagonal/Main}.lean`, `CylindricalEndData/{Interfaces,Selection/Audit}.lean`, `Pairwise/{NativeCylindricalRetainedDiagonalTransfer,NativeCylindricalJointCapAssembly,NativeCylindricalAlignedEndGeometry,NativeCylindricalAlignedChords,MixedStageCobordismRelativeFamilyUniformSections,MixedStageCobordismRelativeUniformSections,MixedStageCobordismRelativeUniformSignedIndex,MixedStageCobordismRelativeNativeRoundProfile}.lean`.
- Independent read-only in-memory Lean typecheck (`lake env lean --stdin -DwarningAsError=true`, exit 0, zero files written) testing 7-way joint import, axioms on all 9 `Interfaces.lean` statement `def`/`abbrev`s, zero-glue consumption of `JointWindowWeight`, full end-to-end same-witness non-vacuity from `exists_manuscriptHeight_smallCollar_endFamilies`, and improper-stage outgoing selection.

---

### Checklist Audit

#### 1. Statement & Quantifier Fidelity (`cylindrical-test-curves--stationary-regularity`)

**Committed contract (`blueprint/milestones.json`):**
> One cap `β > 0`, fixed before the end tuple `p*`, the selections and the parameters, such that for every weight `0 < δ < β`, every parameter `p` of the end family (in particular `p*`), every member selection in a window `(r, η)` with `δ < η` and every Hilbert parameter `b`, every stationary strip of `F(p, s)(b)` is `CrossBlock.LevelRegular` for the selection at `δ`, for the outgoing profile at every stage and the incoming profile at the proper stages (`edge ∉ s`).

**Audit findings — PASS:**
- **Exact quantifier order (`Interfaces.lean:166-193`, `Stationary.lean:275-277`):**
  `retainedStationaryRegularity : RetainedStationaryRegularity hQ W` has exact type
  `∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → RetainedStationaryRegularAt hQ W δ`,
  where `RetainedStationaryRegularAt hQ W δ` quantifies universally over:
  - every `p : HilbertParameters` (in particular `p*`),
  - every stage `s : Finset E` (outgoing profile `(WB).outgoingProfile`, `contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)`) and every proper stage `s : Finset E` with `edge ∉ s` (incoming profile `(WB).incomingProfile`, `contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)`),
  - every `b : HilbertParameters` (every parameter, not merely a residual set),
  - every `(r, η)` and every single-member selection `sel : RetainedMemberSelection hQ W ... p s b r η` with `δ < η` (which is strictly stronger than quantifying only over family selections `RetainedMemberSelections`, and directly induces the family-selection / residual-filter view `retainedStationaryRegularAt_residual` at `Stationary.lean:281-306`),
  - every stationary strip `u : Strip (retainedData hQ W p s b) input output` (`¬ u.Nonstationary`, definitionally equal to `StripClass.stationary.mem u`),
  concluding `RetainedLevelRegular hQ W ... p s b sel δ u`, which is an `abbrev` for `CrossBlock.LevelRegular RD (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s) (lowerEmbedding_range ...) (upperEmbedding_range ...) sel δ u` (`Interfaces.lean:126-134`).
- **One cap fixed before `δ, p*, sel, b` (`Stationary.lean:231-251`):**
  `retainedStationaryActualRegularity` takes `β₁ := Finset.univ.inf' ... βo` over all `s : Finset E` and `β₂ := Finset.univ.inf' ... βi` over all `t : {s : Finset E // edge ∉ s}` (nonempty via `⟨∅, Finset.notMem_empty edge⟩`), and sets `β := min β₁ β₂ > 0`. Thus `β` depends solely on the fixed retained tuple `(G, φ, edge, hRef, upper, hUpper, hR, a, U, Q, hQ, W, hU)` and precedes `δ`, `p*`, `sel`, and `b`.
- **Discharge of `Stationary.exists_stationaryRegular_cap` (`Stationary.lean:100-225`):**
  Both `retained_outgoing_stationary_actual_cap` (`:100-159`) and `retained_incoming_stationary_actual_cap` (`:166-225`) invoke `Stationary.exists_stationaryRegular_cap` (`Stationary/Family.lean:83-103`) on the literal two-parameter family
  `fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2`
  over the literal seed baseline `A₀ s = actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im)` and the common closed frozen set `K = frozenSet hQ W s` (`Frozen.lean:57-67`). Every hypothesis is genuinely discharged with zero extra assumptions and zero reselected witnesses:
  - Symplectic form & compatibility: `NativeCylindricalAdmissible.form_isSymplectic RD`, `stripData_freezeSmooth_compatible (A₀ s) 0`.
  - Literal Lagrangian embeddings & ranges: `lowerEmbedding(_isLagrangian, _range)`, `upperEmbedding(_isLagrangian, _range)`.
  - Isometric ambient inclusion derivative: `norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion RD`.
  - Zero Hamiltonian for all `(p, b)`: `retainedData_hamiltonian_zero hQ W s k.1 k.2`.
  - Finite baseline chord carrier (same retained height, read from `hQ 0 i`, no height selector): `selectedHeight_outgoing_finite` / `selectedHeight_incoming_finite` with `retained_seed_chords_finite hQ`.
  - Transversality at all carrier intersections: `retained_outgoing_tangent_isCompl` / `retained_incoming_tangent_isCompl` with `retained_seed_endpoints hQ`.
  - Complete chord cover of every member `(p, b)`: `(seedChordEquiv hRef upper hUpper (retainedFamily hQ W k.1 s) k.2 _ _).symm g` (preserves chord curve definitionally: `seedChordEquiv_val` is `rfl`).
  - Closed frozen set, chord protection, and agreement off `K`: `frozenSet_isClosed`, `outgoingChord_not_mem_frozenSet` / `incomingChord_not_mem_frozenSet` (using `hU : EndCollar`), and `retainedData_frozen_seed`.
  Chart conjugacy (`Conjugacy.levelRegular_of_actualStripStateRegular`, `Stationary.lean:255-264`) transfers `ActualStripStateRegular` to `CrossBlock.LevelRegular` at the exact same `δ`, strip, embeddings, and selection.
- **No hidden hypotheses / all inputs proved:** The signature `(hQ : EndMembers ...) (W) (hU : EndCollar ...)` matches `CylindricalAlignedMembers/Fredholm.lean` and `NativeCylindricalRetainedDiagonalTransfer.lean` verbatim (and works for arbitrary compatible `Jref, upper`, strictly more general than the manuscript boundary structures). All 8 committed `needs` of `cylindrical-test-curves--stationary-regularity` are already `proved` in `blueprint/milestones.json`.

---

#### 2. Statement & Quantifier Fidelity (`cylindrical-test-curves--cross-regularity`)

**Committed contract (`blueprint/milestones.json`):**
> For the retained admissible families `F(p*, s)` over the selected end paths and the retained weight `δ`: for every member selection fixed before the parameter in a window `(r, η)` with `δ < η`, residually many parameters `b` make every cross strip of `F(p*, s)(b)` — a strip whose two chords lie over different planar points — `CrossBlock.LevelRegular` for that selection at `δ`, for the outgoing profile at every stage and the incoming profile at the proper stages (`edge ∉ s`).

**Audit findings — PASS:**
- **Physical-section projection (`Interfaces.lean:64-78`):**
  `physicalSections_of_uniformStripFamily` directly projects any `U : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η` to `MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u h₀ h₁ r η` with:
  - `frame := U.frame` (identical frame),
  - `endReadouts := U.profile_rate ▸ U.profile.readout` (identical end readout jets at the same rate `r`),
  - `matrixBound := exists_cobordismFixedBoundary_boundedMatrixDerivative U.frame.matrix U.frame.matrix_smooth U.profile.rate_pos.le U.profile.matrix` (derived strictly from `U.frame` and `U.profile`, no external hypothesis),
  - `tube := U.tube` (identical compact tube),
  - `weighted δ hδ hδη` projected directly from `U.weighted δ hδ hδη` at the exact same window `(r, η)`.
  Zero re-selection, zero hidden assumptions.
- **Outgoing cross regularity (`Cross.lean:90-137`):**
  `retained_outgoing_samePlanarEnd` invokes `NativeCylindricalAlignedEnds.outgoing_constant_projection (retainedFamily hQ W p s) b _ _ u (chordFinish, chordStart)` and `u.atInput chordStart` to prove `SamePlanarEnd u`, whence `retained_outgoing_no_cross : ¬ StripClass.cross.mem u`. Thus `retained_outgoing_cross_actual` and `retained_outgoing_cross_levelRegular` hold for every `b` (hence residually via `Filter.Eventually.of_forall`), every `p`, every `s`, every `δ`, and every `sel`, with no collar or window hypothesis.
- **Incoming cross regularity (`Cross.lean:143-232`):**
  - `retained_incoming_cross_actual_of_window` (`:143-175`) establishes zero baseline Hamiltonian (`memberData_zero` + `retainedData_hamiltonian_zero ... p 0`) and finite baseline incoming chords (`memberData_zero` + `retainedData_incoming_chords_finite ... p 0 he`) on the literal member baseline `memberCylinder hQ WB p s` of `retainedFamily hQ W p s`. It then applies `Cross.residual_cross_of_atlas` (`Cross/Main.lean:96-115`) to the literal `retainedFamily hQ W p s`, literal embeddings `lowerEmbedding` / `upperEmbedding`, and atlas `fun k _ _ u ↦ ⟨physicalSections_of_uniformStripFamily u (Classical.choice (hW p k u))⟩`.
  - **Selection independence of the residual set:** Because `retained_incoming_cross_actual_of_window` and `retainedCrossActualAt_of_jointWindows` (`Cross.lean:252-260`) produce `RetainedCrossActualAt hQ W δ p` BEFORE any `sel` is introduced, and `retainedCrossRegularAt_of_actual` (`Cross.lean:236-246`) upgrades it via `filter_upwards [hAct.2 s he]` and `Conjugacy.levelRegular_of_actualStripStateRegular`, the residual set of `b` is strictly independent of `sel` (and covers every `sel` in any window `(r', η')` with `δ < η'`, without even requiring `0 < r'` or `η' ≤ r'`).
  - **Convenience selection-only form (`Cross.lean:202-232`):** `retained_incoming_cross_levelRegular_of_selection` soundly derives incoming cross regularity directly from `sel` itself whenever `0 < r`, `η ≤ r`, `0 < δ < η` (no separate `JointCountWindow` or `EndCollar` needed; note here the residual set depends on `sel`, which is fine because it is an auxiliary lemma and NOT used by either closing theorem).
- **Exact-weight and uniform-cap closing forms (`Cross.lean:269-299`) & zero second shrinking of `δ`:**
  - `retainedCrossRegularAt_of_jointWindows` (`:269-276`): takes `{δ : ℝ} (hδ : 0 < δ)` and `hWin : ∀ s : Finset E, edge ∉ s → ∃ r > 0, ∃ η > 0, δ < η ∧ η ≤ r ∧ JointCountWindow hQ W ... s r η`, and concludes `∀ p : HilbertParameters, RetainedCrossRegularAt hQ W δ p`.
    - `hWin` is **definitionally identical** to `(hcap δ hδ hδβ).2` from `CylindricalAlignedMembers.joint_count_cap` (`FredholmStatements.lean:112-114`, `Fredholm.lean:109`) AND **definitionally identical** to `hJW.2` of `JointWindowWeight` in `NativeCylindricalJointCapAssembly.lean:66-68` (verified in our live read-only Lean check: `retainedCrossRegularAt_of_jointWindows hQ W hδ hJW.2 p` typechecks with zero glue).
    - **No second shrinking of `δ`:** `δ` is fixed before `p*`, `sel`, and `b`, and consumed at the exact weight already certified by `all-strip-fredholm` / `end-family-weight-cap`, with no extra cap and no `EndCollar` premise.
  - `retainedCrossRegularity` (`:294-299`): takes `hU : EndCollar ...` solely to invoke `joint_count_cap hQ W hU`, obtaining `RetainedCrossRegularity hQ W` with the exact same cap `β > 0` of `joint_count_cap` preceding `δ`, `p*`, `sel`, and `b`.
  - All 7 committed `needs` of `cylindrical-test-curves--cross-regularity` are already `proved` in `blueprint/milestones.json`.

---

#### 3. Same-Witness Identity & Downstream Consumer Fit (`cylindrical-test-curves--all-strip-regularity`)

**Audit findings — PASS:**
- **Exact definitional/witness identity:** Across `Interfaces.lean`, `Stationary.lean`, `Cross.lean`, `Main.lean`, `CylindricalAlignedMembers/FredholmStatements.lean`, and `NativeCylindricalRetainedDiagonalTransfer.lean`:
  - Same families `retainedFamily hQ W p s` and members `retainedData hQ W p s b`;
  - Same `NativeCylindricalRetainedDiagonal.retainedEndFamily_data : (retainedEndFamily hQ W p s).data b = retainedData hQ W p s b := rfl`;
  - Same literal embeddings `lowerEmbedding G φ edge (P (∅, false)) hprofile`, `upperEmbedding edge hR s`, ranges `lowerEmbedding_range` / `upperEmbedding_range`, and smooth atlas instances `cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))` / `cylindricalTraceSmoothAtlas_isManifold ...` (explicitly named in every `Aligned` module, avoiding the M6 collision);
  - Same regularity predicates `CrossBlock.LevelRegular` and `CrossBlock.AllStripsRegular`.
- **`Main.lean` consumer assembly (`Main.lean:70-199`):**
  - `retained_stationary_and_cross_cap` (`:70-79`): cleanly combines `retainedStationaryRegularity` and `retainedCrossRegularity` by `min βS βX > 0` before `δ`, `p*`, `sel`, `b`.
  - `retained_allStripsRegular_of_diagonal` (`:87-148`): partitions every strip via `StripClass.mem_partition u` (`Assembly.lean:61`), feeds cross from `hCross`, stationary from `hStat`, and diagonal from `hDiagOut`/`hDiagIn` upgraded via `Conjugacy.levelRegular_of_actualStripStateRegular`.
  - `exists_retained_regular_member_of_diagonal` (`:155-199`): intersects the outgoing and incoming residual sets at a proper stage `edge ∉ s` and extracts a single `b : HilbertParameters` via `(dense_of_mem_residual ...).nonempty`.
- **Compiled end-to-end compatibility & non-vacuity check (independently verified by referee):**
  In a read-only in-memory Lean check (`lake env lean --stdin -DwarningAsError=true`, exit 0), we wired together in one module with zero glue:
  1. `exists_manuscriptHeight_smallCollar_endFamilies` (`CylindricalEndData.Boundary.Main`),
  2. `escapeNeighbourhood`, `endTupleWeightCap`, `exists_endTupleRegular_mem_ball` (`CylindricalEndData.Selection.Main`),
  3. `joint_count_cap`, `joint_familySelection_of_window` (`CylindricalAlignedMembers.Fredholm`),
  4. `retainedDiagonalTransfer` (`NativeCylindricalRetainedDiagonalTransfer`),
  5. `retainedStationaryRegularity`, `retainedCrossRegularAt_of_jointWindows`, `retained_allStripsRegular_of_diagonal`, `exists_retained_regular_member_of_diagonal` (`CylindricalRegularity.Aligned.Main`),
  obtaining concrete witnesses `(a, U, Q, hQ, δ, p*, selOut, selIn, b*)` satisfying `CrossBlock.AllStripsRegular` simultaneously for both profiles at any proper stage `edge ∉ s`, AND confirming outgoing-only `CrossBlock.AllStripsRegular` at any stage `s` (including improper stages `edge ∈ s`).
  This establishes BOTH **non-vacuity** (no contradictory hypotheses) AND **exact definitional witness compatibility** with `NativeCylindricalRetainedDiagonalTransfer` (`hDiag.1 s' trivial b' u hu` and `hDiag.2 s' hs' b' u hu` typecheck directly with zero transports!).
- **Honest status of `cylindrical-test-curves--all-strip-regularity`:** Properly left `open`. (Upstream note: `cylindrical-test-curves--end-data-regularity` and `cylindrical-test-curves--diagonal-split-transfer` are already `proved` in `blueprint/milestones.json`, while `cylindrical-test-curves--end-family-weight-cap`, `cylindrical-test-curves--diagonal-regularity`, and `cylindrical-test-curves--all-strip-regularity` remain `open`. `Main.lean:14-16` accurately documents `all-strip-regularity` as still open.)

---

#### 4. Axiom, Hygiene, Joint-Import, and Receipt Verification

- **Forbidden tokens & edit hygiene:**
  - Zero occurrences of `sorry`, `admit`, `axiom` (declaration), `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` in any of the 5 files (the only grep hits for `axiom` are English prose in `Audit.lean:10,16`).
  - Zero edits to any existing Lean files (`git diff` touches only `blueprint/coordination.md`).
- **Joint-import check (`Audit.lean:3-7` + independent 7-module check):**
  - `Audit.lean` jointly imports `CylindricalRegularity.Aligned.Main`, `CylindricalRegularity.Main`, `CylindricalRegularity.StationaryMain`, `CylindricalAlignedMembers.Fredholm`, and `NativeCylindricalRetainedDiagonalTransfer` cleanly with `-DwarningAsError=true`.
  - Our independent read-only check additionally imported `CylindricalEndData.Selection.Main` and `CylindricalEndData.Boundary.Main` alongside those 5 modules with zero instance collisions.
  - All local instances in the 4 implementation files have unique explicit names (`alignedInterfaces*`, `alignedStationary*`, `alignedCross*`, `alignedMain*`).
- **Axiom coverage (`Audit.lean:23-206` + independent check):**
  - `Audit.lean` enforces `#guard_msgs (whitespace := lax)` strict standard-three axioms `[propext, Classical.choice, Quot.sound]` on **22/22** declarations:
    - `Interfaces.lean`: `physicalSections_of_uniformStripFamily` (1/1 value-producing `def`),
    - `Stationary.lean`: all 6/6 public theorems,
    - `Cross.lean`: all 12/12 public theorems,
    - `Main.lean`: all 3/3 public theorems.
  - The 9 remaining public `Prop`/`Type` statement `def`/`abbrev`s in `Interfaces.lean` (`RetainedMemberSelection`, `RetainedMemberSelections`, `RetainedLevelRegular`, `RetainedStationaryActualAt`, `RetainedStationaryRegularAt`, `RetainedStationaryRegularity`, `RetainedCrossActualAt`, `RetainedCrossRegularAt`, `RetainedCrossRegularity`) are checked transitively through the types of those 21 theorems AND were additionally checked directly via `#print axioms` in our independent Lean run: all 9 depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Current exit-0 `leanq` receipts (`research/agents/coordinator/checks/leanq-receipts.jsonl`):**
  Every one of the 5 files has a current `exit_code: 0`, `mode: "build"`, `-DwarningAsError=true`, `leanprover/lean4:v4.36.0`, `missing_dependency_artifacts: []` receipt matching exact on-disk `source_sha256`, exact on-disk `.olean`/`.olean.private`/`.olean.server` artifact hashes, and exact on-disk direct dependency `.olean` hashes:

| File | Receipt Time | `source_sha256` (prefix) | `.olean` `artifact_sha256` (prefix) | Disk & Deps |
|---|---|---|---|---|
| `Aligned/Interfaces.lean` | `2026-12-06T10:27:12+0100` | `aec5780d15451f83` | `4f2cd6130755af3b` | Match (3/3 deps) |
| `Aligned/Stationary.lean` | `2026-12-06T10:28:03+0100` | `cf904c67cc41ec73` | `d13a1d00db594da9` | Match (5/5 deps) |
| `Aligned/Cross.lean` | `2026-12-06T10:30:52+0100` | `1c8521313411f73c` | `49040041256bf83f` | Match (4/4 deps) |
| `Aligned/Main.lean` | `2026-12-06T10:31:49+0100` | `414009868bdfd07c` | `c0ff41399c40e9d9` | Match (3/3 deps) |
| `Aligned/Audit.lean` | `2026-12-06T10:32:30+0100` | `4ffb49d6e2ad6f44` | `c0d1501da57005c5` | Match (5/5 deps) |

---

### Minor Non-Blocking Notes

1. **`Audit.lean:16-18` docstring precision:** The header says "covering 100% of public declarations across `Aligned/Interfaces.lean`, `Aligned/Stationary.lean`, `Aligned/Cross.lean`, and `Aligned/Main.lean`." More precisely, it explicitly guards 100% of public theorems (21/21) plus `physicalSections_of_uniformStripFamily` (1/1), while the 9 `Prop`/`Type` statement definitions/abbreviations in `Interfaces.lean` are covered transitively (and independently confirmed standard-3). No rebuild required; blueprint evidence prose describes this coverage accurately.
2. **Downstream weight-cap coordination (`end-family-weight-cap` / `all-strip-regularity`):**
   - For `cross-regularity`, `retainedCrossRegularAt_of_jointWindows` needs NO new cap beyond the `JointWindowWeight` cap already assembled in `NativeCylindricalJointCapAssembly.exists_jointRetainedCap` (`joint_count_cap`).
   - For `stationary-regularity`, `retainedStationaryRegularity` produces its own `(p, b)`-uniform positive cap `β_stat > 0` (`min` of the family Fredholm window and physical end-weight window over `(p, b)`), preceding `δ`, `p*`, `sel`, and `b`, exactly matching the committed contract. When closing `end-family-weight-cap` and `all-strip-regularity` later, `β_stat` (along with `β_diag` from `retainedDiagonalTransfer`) should be included in the pre-`δ` minimum so that the single retained weight `δ` satisfies all three strip-class regularity packages without shrinking `δ` after `p*` is selected.
3. **`NativeCylindricalJointCapAssembly.olean` build note:** `NativeCylindricalJointCapAssembly.lean` is present on disk and its `JointWindowWeight` signature matches `retainedCrossRegularAt_of_jointWindows` literally (verified by exact-copy typecheck); `Aligned/*.lean` does not import it and does not depend on it.
4. **Blueprint evidence update notes:** When recording both actions `proved` in `blueprint/milestones.json`, keep `cylindrical-test-curves--all-strip-regularity`, `--diagonal-regularity`, and `--end-family-weight-cap` `open`, keep all existing seed formalizations in `CylindricalRegularity/{Main,StationaryMain,Cross/*,Stationary/*}` preserved in evidence, and cite `retainedStationaryRegularity` (for `--stationary-regularity`) and both `retainedCrossRegularAt_of_jointWindows` and `retainedCrossRegularity` (for `--cross-regularity`) together with `Audit.lean` and this referee report.
