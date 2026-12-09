# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--all-strip-fredholm

Source: `research/agents/weight_actions/cylfredholm/referee/REPORT.md`

## Referee report (cfref, 5 Dec 2026): `cylindrical-test-curves--all-strip-fredholm`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own files are `research/agents/cyl_fredholm/referee/cfref_Check.lean` and `cfref_check.log`.

**Verdict: ACCURATE WITH WORDING.**

- Recording the action as Formalized with the narrowed statement is honest under the node policy. The dropped
  continuation/homotopy clause duplicates the conclusions of `continuation-analysis--fredholm` and
  `--parameter-fredholm`, and none of the five consumers uses it.
- This holds only with the H, M and L changes below. One of them (H2) is not wording: it adds an explicit Open node
  for an older data gap. Without it, the narrowing would leave that gap unrecorded.

### Q1. Is the Lean what the statement says, and is it non-vacuous?

Yes on both counts. All five modules have current receipts: source and artifact hashes match their last strict
build, and no dependency is stale.

- **Quantifier order.**
  - `FamilyCountWindow` (`Statements.lean:81-94`): the parameter `∀ b` (`:86`) and the strip sit inside a fixed
    `r η`.
  - `FamilyOrdinarySections` (`:100-115`): fixes `a hEnd hFinite s F`, then chooses `∃ r η`. Outgoing profile at
    every stage (`:110-112`); incoming profile only when `edge ∉ s` (`:113-115`).
  - `FamilyCountCap` (`:120-136`): `∀ Fam` (`:129`) comes before `∃ β` (`:130`).
- **What each strip gets.** The structure `MixedStageCobordismRelativeUniformStripFamily`
  (`MixedStageCobordismRelativeUniformSections.lean:84-101`, certificate at `:68-79`):
  - frame, round profile and tube;
  - zero-weight reference section with its derivative, Fredholm;
  - at every weight `0 ≤ δ < η`, a weighted section with the same symbol, Fredholm, index equal to the reference,
    and the physical slice for nonstationary strips.
  - This is exactly the consumers' selection type: `MixedStageCobordismRelativeUniformSignedIndex.lean:64-72` and
    `CrossBlock/Interface.lean:72-73, 91-117, 144-146`.
- **How it is proved.**
  - `FamilyStripFamilies.lean:101` calls `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`
    (`CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`). The reference is shown Fredholm at `:122-125`;
    the certificates come from `cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections` at `:129-137`.
  - The family wrapper `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` is never applied, only
    imported. The edits' evidence says it is applied (see M3).
  - Attachment, `FamilySections.lean:80-194`:
    - frozen set `closure (freeRegion RD W)` at `:130-131`, via `Family.frozen`
      (`NativeCylindricalAdmissibleFamily.lean:102`);
    - chord protection at `:112-120` (`NativeCylindricalAdmissibleReadback.lean:145/160`);
    - chord cover via `F.chordEquiv` at `:129` (`Readback.lean:39`);
    - finiteness via `selectedHeight_*_finite` at `:100-101` and `:159-161`.
- **Closing theorems** (`Main.lean`):

| Theorem | Lines |
|---|---|
| `familyOrdinarySections` | 70-73 |
| `familyCountCap` | 77-99 |
| `familyJointCountSpectralWeight` (picks δ := min δ₀ β / 2 at `:112`) | 104-120 |
| `familyJointCountSpectralSelection` | 161-190 |
| `exists_retained_family_windows` | 223-237 |

- **Non-vacuity.**
  - Actual families exist: `exists_selectedHeight_all_finite` plus `exists_actualFamily`
    (`NativeCylindricalAdmissibleFamily.lean:195`).
  - At `b = 0` a family window gives the earlier baseline window `ordinaryCountWindow` (`familyCountWindow_zero`,
    `Main.lean:195-218`; definition at `CylindricalGraphFredholmWeight.lean:68`).
  - The Lean is generic in the test window `W`, so it also covers `bufferedWindow W`. That is the window used by
    `universal_surjective_of_fredholm` (`NativeCylindricalAdmissibleUniversal.lean:46, 92-99`; premise `hFred`).
- **My check, `cfref_Check.lean`: strict `leanq check` passed** (exit 0, no output; receipt 2026-12-05T16:10:47,
  sha256 34955529…5d50). It contains:
  - 10 enforced three-axiom guards: 7 on the authors' theorems, 3 on mine.
  - `check_partA_outgoing_expanded` and `check_partA_incoming_expanded`: Part A written out by hand, without the
    `FamilyCountWindow` abbreviation, and proved by `familyOrdinarySections`. This confirms the quantifier order.
  - **Consequence with content, `check_joint_weight_crossBlock`.** On the actual retained data (selected height,
    actual families):
    - one δ is fixed before every parameter `b`;
    - each stage gets a window with δ < η that does not depend on `b`;
    - every member `(Fam s).data b` gets a CrossBlock selection;
    - every strip of that member gets an actual weighted section at that same δ, centred at the strip, Fredholm,
      with index equal to `CrossBlock.levelIndex`.
  - `check_zero_member_is_baseline`: `F.data 0 = actualSharedData`.
- **Not compiled:** a link to `universal_surjective_of_fredholm`. Its olean is not built, and building it would
  write outside my folder. The types match on reading.

### Q2. Scoping (main question)

**What the five consumers take.** All of them use ordinary strips only:

- `--all-strip-regularity`: `hFred` for strips of members F(b), at a weight fixed before b*.
- The three cross-block actions: the carrier-wide selection and one δ on the same selected datum A.
- `--endpoint-compactness`: autonomous endpoint fibres; its own assumptions exclude the central s-dependent
  component.

**The moving-boundary and homotopy strips really are covered elsewhere.**

- `continuation-analysis--fredholm` covers "every actual solution for K_b". K_b comes from `continuation-data`,
  whose item (3) is exactly the moving-boundary cylindrical comparison in both directions. Its consumers include
  `cylindrical-comparison--actual-index-attachment`.
- `--parameter-fredholm` covers H_τ,c from `continuation-analysis--parameter-data`. Its consumers include
  `continuation-homotopies--parameter-compactification`.
- So the clause is a duplicate conclusion. Pruning it is what the node policy requires; it does not silently drop
  a Fredholm obligation.
- Compact end strips stay with `strip-fredholm` (proved) and the end-block nodes.

**Data gap (the survey's concern is correct).**

- `continuation-data` item (3) is built over the baseline. `CylindricalContinuationFamily.family` sits over
  `ContinuationData.ofStripData (actualSharedData …)` with both collars equal to `actualSharedData`
  (`origin/main:JainFirst/Unconditional/ContinuationData/Interfaces.lean:167-181`). The weight lane's
  `ContinuationFamilyEndpointsFixed` (`ContinuationWeight/Interfaces.lean:242-283`) does the same.
- The count, regularity and cross-block actions use the selected member F(b*). Unless b* = 0, the comparison does
  not join the counted complexes.
- This gap predates this action and is not a Fredholm obligation. But the committed broad statement was the only
  active text that implicitly covered it.
- After narrowing, no active node states it, and the proposed sentence "the comparison and homotopy strips are
  continuation-analysis--fredholm / --parameter-fredholm" overstates what is covered. Hence H1 and H2.

**Weight.**

- The cap form (`familyCountCap`) is honest: β depends only on the fixed families and the retained height.
- `familyJointCountSpectralWeight` is a separate selector (δ = min δ₀ β / 2) that ignores the continuation cap. It
  must not appear in the statement or be read as the retained weight (M1).
- One retained weight shared with the continuation lane is **not** established here:
  - That lane's `ContinuationCommonWeightCap` (`ContinuationWeight/Interfaces.lean:285`) uses the baseline
    `ordinaryCountWindow` (`:176-203`), not the family windows.
  - No node selects the single δ below all caps before b* is chosen (M5).

### Q3. Arrows

- **`cylindrical-test-curves--admissible-perturbations` → action:** required. The statement quantifies over its
  families, and the proof uses `Family.frozen`, `data_zero` and `exists_actualFamily`. No cycle.
- **Add (L1):**
  - `cylindrical-test-curves--perturbation-end-readback`: it supplies `chordEquiv` and
    `outgoing/incoming_chord_protected`, used at `FamilySections.lean:112-131, 172-191`.
  - `cylindrical-test-curves--whole-cylindrical-chords-finite`: it supplies `selectedHeight_*_finite`, from its
    file `NativeCylindricalGraphSelectedHeight.lean`.
  - Both were already missing before this change. No cycle (checked).
- **Remove (L2): `strip-fredholm` → action.**
  - `strip-fredholm` is not in the import closure of `Main.lean` (checked), and the narrowed statement has no
    compact-end strip.
  - `strip-fredholm` keeps two other consumers. Four of the five consumers still reach it by another path; the
    fifth (relative-chain-energy-index) is cylindrical-only.
- **Consumers:** nothing to remove. Add `action → continuation-analysis--common-weight` only if that node is
  designated the single-δ selector (M5); no cycle.

### Required changes

- **H1.** Replace "The moving-boundary comparison and homotopy strips are the actions
  continuation-analysis--fredholm and continuation-analysis--parameter-fredholm" everywhere it appears (CHANGE,
  REPORT, LANE_ROW, note, assumptions) with:
  > The Fredholm property of the moving-boundary comparison strips of the continuation-data families and of the
  > homotopy strips is continuation-analysis--fredholm and continuation-analysis--parameter-fredholm; those
  > comparison families join the baseline actualSharedData, and joining the selected member is the new Open action
  > cylindrical-test-curves--selected-comparison-endpoints.
- **H2.** Add, in the same change, the new Open node specified at the end of this report.
- **M1.** Drop "and one weight can be chosen jointly with the compact spectral realizations" from the statement.
- **M2.** Change the title (text below).
- **M3.** Fix the evidence and the `checks` row, which name the wrong theorem.
  - Replace the FAMILY `checks` row with:
    - file `JainFirst/Pairwise/CobordismFixedBoundaryFamilyUniformWeightFredholm.lean`
    - theorem `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`
    - hypotheses text: "A strip-data family with zero Hamiltonian, a finite chord enumeration with tangent
      complements and chord cover, a closed set K avoiding the chord points, and the complex structure frozen off
      K."
  - Add to `files_add`:
    - `JainFirst/Pairwise/CobordismFixedBoundaryFamilyUniformWeightFredholm.lean`
    - `JainFirst/Pairwise/CobordismFixedBoundaryUniformWeightSlice.lean`
    - `JainFirst/Pairwise/NativeCylindricalAdmissibleReadback.lean`
    - `JainFirst/Pairwise/NativeCylindricalGraphSelectedHeight.lean`
- **M4.** Remove "zero Hamiltonian in the straightened frame" from the assumptions. Ordinary strips have zero
  Hamiltonian outright; "straightened" belongs to the moving-boundary problem.
- **M5 (coordinator, outside this record).** Name one node that selects the single retained cylindrical δ below
  this cap, the compact spectral cap and the continuation cap, before `--all-strip-regularity` picks b*. The
  continuation lane's cap must use the family windows, not the baseline `ordinaryCountWindow`.
- **L1, L2:** the arrow changes in Q3.
- **L3:** the REFEREE path in the edits module pointed at a placeholder; it must hold this report.

### Exact replacement texts

**title:** Uniform Fredholm windows for the ordinary strips of the admissible cylindrical family

**statement:** For the selected height a (with its compact endpoint nondegeneracy and finite compact chord
carriers), every stage s and every admissible cylindrical family F of
cylindrical-test-curves--admissible-perturbations around the retained actualSharedData at (s, a), there is one
analytic window (r, η), 0 < η ≤ r, chosen after F and before the Hilbert parameter b and the strip, such that every
strip of every member F(b) in the complete outgoing carrier — and, at the proper stages (edge ∉ s), in the complete
incoming carrier — has its native frame, tube and zero-weight reference section with Fredholm derivative and, at
every weight 0 ≤ δ < η, a native weighted section with the same symbol, a Fredholm derivative of the reference index
and, for nonstationary strips, the physical translation slice. For families fixed at all stages there is a cap
β > 0 such that every δ ∈ (0, β) lies in all these windows.

**assumptions:** The families F(s) are fixed for all stages before any weight; the window depends only on F, s and
the profile, for every test window W (in particular bufferedWindow W). The strips are the ordinary strips of the
members F(b): fixed lower boundary on the test-curve graph times P′, fixed upper boundary V, zero Hamiltonian, full
carriers including cross-incoming and end-fibre strips; they are the strips used by
cylindrical-test-curves--all-strip-regularity, the three cross-block actions and the autonomous cylindrical end
pieces of continuation-analysis--endpoint-compactness, which use one selection fixed from this window. This action
does not select the weight: the single retained weight of the cylindrical datum is chosen once, after the families,
below the minimum of this cap, the compact spectral cap of cylindrical-test-curves--common-spectral-weight and the
cap of continuation-analysis--common-weight. Not part of this action: the Fredholm property of the moving-boundary
strips of the cylindrical comparison families of continuation-data (item 3), which is
continuation-analysis--fredholm, and of the homotopy strips of continuation-analysis--parameter-data, which is
continuation-analysis--parameter-fredholm. Those comparison families are built over the baseline
actualSharedData = F(0); joining the selected member is cylindrical-test-curves--selected-comparison-endpoints.

**evidence (append):** Update, 5 Dec: familyOrdinarySections and familyCountCap
(JainFirst/Unconditional/CylindricalFredholm/Main.lean) prove the statement with no hypothesis beyond the retained
height data. The analytic input is exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm applied to
F.data with frozen set the closure of the free region; the zero-weight reference and the index and slice
certificates are restored in exists_mixedStageCobordismRelativeFamilyUniformStripFamilies
(FamilyStripFamilies.lean). Chord cover and protection: Family.chordEquiv,
ActualFamily.outgoing/incoming_chord_protected; carrier finiteness: selectedHeight_outgoing/incoming_finite. At
parameter zero a family window gives the baseline ordinaryCountWindow (familyCountWindow_zero); on the retained
height and actual families the windows exist (exists_retained_family_windows). familyJointCountSpectralWeight
shows compatibility of the cap with the compact spectral realizations; it is not the retained weight. Strict local
builds with receipts, an enforced three-axiom audit and an independent statement referee with its own compiled
check: blueprint/evidence/cylindrical-family-fredholm-referee.md.

**needs:**

- `cylindrical-test-curves--actual-brane-attachment`
- `cylindrical-test-curves--common-spectral-weight`
- `cylindrical-test-curves--admissible-perturbations`
- `cylindrical-test-curves--perturbation-end-readback`
- `cylindrical-test-curves--whole-cylindrical-chords-finite`
- (drop `strip-fredholm`)

**status:** proved.

### New Open node (H2)

- **id:** `cylindrical-test-curves--selected-comparison-endpoints`
- **title:** Join the selected cylindrical datum by the comparison families
- **statement:** For the selected regular member A* = F(b*) of the admissible cylindrical family, construct at
  every stage and in both directions an admissible moving-boundary continuation family with exact negative and
  positive collars equal to A*, whose lower boundary moves between the two test-curve graphs with joint C^∞ moving
  profile matching cylindricalTestComplexShear, unchanged planar split and lower/end-fibre complex structures,
  uniform confinement to the window (W.C + 3) (W.H + 1), a nonempty free-region visit, linear curvature bounds and
  dense localized Hamiltonian directions.
- **assumptions:** Same height, window, families F(s), retained weight and selected b* as
  cylindrical-test-curves--all-strip-regularity and the cross-block actions; never substitute the baseline
  actualSharedData = F(0) for A* unless b* = 0. continuation-data item (3) constructs these families only over the
  baseline (ContinuationData/Interfaces.lean, CylindricalContinuationFamily); its generic construction
  exists_admissibleContinuationFamily applies over any base. The chord end operators of A* equal the baseline ones
  (chord paths avoid the closure of the free region), so the continuation weight cap may be computed before b*;
  that identification must be proved where it is used.
- **inputs:** `continuation-data`, `cylindrical-test-curves--all-strip-regularity`
- **consumers:**
  - `continuation-analysis--sections`
  - `continuation-regularity`
  - `continuation-analysis--parameter-data`
  - `cylindrical-comparison--identify-triangular-complex`
  - `cylindrical-comparison--identify-end-complexes`
- **Acyclicity:** checked on origin/main; no cycle.

Nothing outside `research/agents/cyl_fredholm/referee/` was changed, apart from the receipt row that `leanq` appends
itself. No git writes, no `lake build`, and one Lean process at a time through the queue.


---

## Survey: cylindrical-test-curves--all-strip-fredholm

Source: `research/agents/weight_actions/cylfredholm/plan/PLAN.md`

## Survey plan — `cylindrical-test-curves--all-strip-fredholm` (agent `cfs`, 5 Dec 2026)

Read-only survey at HEAD = origin/main = `8921ce5`. No proofs. Compiled statement file:
`JainFirst/Unconditional/CylindricalFredholm/Statements.lean` (175 lines, `Prop` definitions only, no theorem,
no `sorry`/`axiom`; strict `leanq.py build` passed 15:43 CET). It defines `FamilyCountWindow`,
`FamilyOrdinarySections` (Part A), `FamilyCountCap` and `FamilyJointCountSpectralWeight` (Part A'), and
`FamilySelection` (the CrossBlock consumer shape on `F.data b`). Its compilation confirms that members
`F.data b` of `ActualFamily` fit `MixedStageCobordismRelativeUniformStripFamily` and the CrossBlock selection
type directly.

### 0. Collision check (first)

* **No lane claims this action.** The top of `git show origin/main:blueprint/coordination.md` and the
  "Current work claims" table have no row for `cylindrical-test-curves--all-strip-fredholm` or for the
  `CylindricalGraphFredholm*` / `NativeCylindricalAdmissible*` / `MixedStageCobordismRelativeFamily*`
  sources. The Codex analytic-attachment lane that wrote `CylindricalGraphFredholm*` is marked complete
  ("No further source lane claimed"); the Codex admissible-cylinder lane is marked complete.
  No untracked file in the checkout touches these objects.
* **Adjacent active lane (Antigravity, continuation-analysis).** Claims `continuation-analysis--common-weight`
  and `--end-jets`; writing `JainFirst/Unconditional/ContinuationWeight/` and `ContinuationEndJets/` right now
  (files modified 14:57–15:31 CET). It imports `CylindricalGraphFredholmWeight` and puts the *baseline*
  `ordinaryCountWindow` into its weight cap (`CylindricalEdgePairAdmissible`,
  `ContinuationWeight/Interfaces.lean`), and it prepares end-jet consumer bridges for
  `continuation-analysis--sections` / `--fredholm` (`ContinuationEndJets/ConsumerFit.lean`). It states
  "no continuation Fredholm proof". Risks: (i) the single retained weight `δ` (Part A' below must be merged
  with their cap, not chosen independently); (ii) Part B below is the same mathematics as
  `continuation-analysis--fredholm` / `--parameter-fredholm`, whose inputs they are building.
* Other untracked trees (`ProperStage*`, `Native*` at top level, `Pairwise/NativeSelectedStage*`) are
  unrelated (proper-stage / selected-stage lanes).

### 1. The action and the manuscript

Statement: "Every actual strip required by the selected cylindrical count and continuation/homotopy argument
has the needed native Fredholm realization." Inputs (all proved): `--actual-brane-attachment`,
`--common-spectral-weight`, `strip-fredholm`. Manuscript: `prop:cone`, §3.1 of
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` (lines 1185–1350). The strips used there are

1. **Ordinary (fixed-boundary) strips** of the regular cylindrical datum for each of the two test curves
   (lower boundary `γ_i × P'`, upper `V`): the strip modules, their `D` and the index-two cross-block
   compactification. In Lean: strips of a member `F.data b` of the retained admissible family
   `NativeCylindricalAdmissible.ActualFamily W edge hRef upper hUpper s a` (proved action
   `--admissible-perturbations`), for the outgoing profile (all stages `s`) and the incoming profile
   (proper stages `edge ∉ s`), full carriers including cross-incoming and end-fibre strips.
2. **Moving-boundary continuation strips** of the comparison of the two graphs, both directions, and the
   **one-parameter homotopy** `ρ_T`, straightened by `Φ_{-(1-t)ρ(s)}` with `dΦ` conjugating the
   linearizations. In Lean these are the families of `continuation-data` item (3)
   (`ContinuationData.CylindricalContinuationFamily`, over the *baseline* `actualSharedData`) and the
   homotopies of `continuation-analysis--parameter-data`.

### 2. What is proved today (per kind of strip)

| Strips | Covered by proved Lean | Window order |
| --- | --- | --- |
| Every strip of the **baseline** `actualSharedData` (= `F.data 0`), outgoing profile, every stage | `CylindricalGraphFredholm.outgoing_uniform_sections` (`CylindricalGraphFredholm.lean:73`) | `r, η` before the strip |
| Same, incoming profile, proper stages | `CylindricalGraphFredholm.incoming_uniform_sections` (`:112`) | same |
| One weight for baseline windows + compact gaps | `exists_joint_count_spectral_weight` (`CylindricalGraphFredholmWeight.lean:86`) | initial selection |
| Every strip of **every member** `F.data b`, `b ≠ 0` | **not packaged**. The generic family theorem exists: `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` (`MixedStageCobordismRelativeFamilyUniformSections.lean:79`, from `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`, `CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`), with `r, η` before the parameter and the strip; all its premises have proved suppliers (§3) | — |
| Single fixed member `F.data b` (window after `b`) | derivable from `exists_mixedStageCobordismRelativeUniformLabelSections` / `exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc` + suppliers | after `b` (insufficient, see §3) |
| Compact end strips (diagonal blocks) | `strip-fredholm` (proved input) and the end-count homeomorphisms `NativeCylindricalAdmissibleEndCounts` | — |
| Moving-boundary comparison strips, homotopy strips | **nothing**. No native section/derivative for a moving-boundary strip on the planar×sphere target; `HamiltonianImageContinuationWeightedSection.spatialSection_realized_of_continuationCoefficients` needs a tube/background/coefficient identities that are not constructed here; no `dΦ` conjugation; `StripEuclideanMovingBoundaryFrameIndex` assumes Fredholmness | — |

#### Per consumer

| Consumer | What it needs from this action | Covered? |
| --- | --- | --- |
| `--all-strip-regularity` | For every member `F.data b` and every strip of both profiles: a native section with Fredholm linearization (premise `hFred` of `ActualFamily.universal_surjective_of_fredholm`, `NativeCylindricalAdmissibleUniversal.lean:92`), at a weight `δ` fixed **before** the regular `b*` is chosen | Part A + A' (provable); not today |
| `cross-block-bubbles--relative-chain-energy-index` | On the selected `A = F.data b*`: a `MixedStageCobordismRelativeUniformFamilySelection … A r η` (`CrossBlock/Interface.lean`, `levelIndex`, `LevelRegular`) with the retained `δ < η` | Part A + A' (provable) |
| `cross-block-equation--rigid-finiteness` | same selection and `δ` | Part A + A' |
| `cross-block-equation--index-two-boundary` | same selection and `δ` | Part A + A' |
| `continuation-analysis--endpoint-compactness` | Sections of the autonomous endpoint strips. The cylindrical continuation endpoints in `continuation-data` are the **baseline** `actualSharedData` with the two profiles — already covered by the proved baseline theorems; if the endpoints must be the selected member `F.data b*`, Part A covers them | baseline: yes; member: Part A |

**No consumer of this action uses the moving-boundary/homotopy strips.** Those are used by
`continuation-maps--fixed-index-energy`, `continuation-homotopies--parameter-compactification` etc., which
already depend on `continuation-analysis--fredholm` ("At every actual solution for K_b … Fredholm") and
`continuation-analysis--parameter-fredholm`, whose `K_b` include exactly the cylindrical moving-boundary
families (continuation-data item (3)) and the homotopies. The continuation/homotopy clause of this action is
therefore the same conclusion as those two Open actions (duplicate in the active graph; a coordinator /
statement-referee decision, not changed here).

### 3. Split

#### Part A — provable in one session (exact statements compiled in `Statements.lean`)

`FamilyOrdinarySections G φ edge hRef upper hUpper hR W` :

> ∀ a hEnd hFinite s (F : ActualFamily W edge hRef upper hUpper s a),
> (∃ r>0, ∃ η>0, η ≤ r ∧ FamilyCountWindow … (outgoing profile) s F r η) ∧
> (edge ∉ s → ∃ r>0, ∃ η>0, η ≤ r ∧ FamilyCountWindow … (incoming profile) s F r η)

where `FamilyCountWindow … s F r η` := for every `b : HilbertParameters` and every strip `u` of `F.data b`
between any chords of `(L₀ a profile, L₁ s)`: `Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η)`
(the same structure as the proved baseline `ordinaryCountWindow`, i.e. the CrossBlock selection type).

Hypotheses and their sources (all proved):

| Premise of the family theorem | Supplier |
| --- | --- |
| `hRange₀/₁`, `hL₀/₁` | `lowerEmbedding_range`, `upperEmbedding_range`, `lowerEmbedding_isLagrangian`, `upperEmbedding_isLagrangian` (node `--actual-brane-attachment`) |
| baseline `A` and `hJ₀` | `A := actualSharedData … s a` (= `F.data 0`, `Family.data_zero`); `stripData_freezeSmooth_compatible A 0` |
| `hZero` | `ActualFamily.hamiltonian_zero` (`NativeCylindricalAdmissibleReadback.lean:114`, node `--admissible-perturbations`) |
| `C`, `[Finite C]` | `C := HamiltonianChord (actualSharedData …) (L₀ a profile) (L₁ s)`; `selectedHeight_outgoing_finite` / `selectedHeight_incoming_finite` (`NativeCylindricalGraphSelectedHeight.lean:118`, from `hFinite`; node `--whole-cylindrical-chords-finite`/`--compact-end-chords-finite`) |
| `p`, `q`, `hx` | choose `p c ∈ j₀⁻¹(c.val chordStart)`, `q c ∈ j₁⁻¹(c.val chordStart)` via the two range equalities and zero-H constancy `Native.Gluing.chord_constant_of_zeroHamiltonian` |
| `hTrans` | `retained_outgoing_tangent_isCompl` / `retained_incoming_tangent_isCompl` (`CylindricalGraphFredholmTransversality.lean:243/264`, from `hEnd`; node `--common-spectral-weight` evidence / `--end-nondegeneracy`) |
| `hCover` | `e := F.chordEquiv b L₀ L₁ g`, `chordEquiv_val` (`Readback:39/52`) |
| `K`, `hK` | `K := closure (freeRegion RD W)`, `isClosed_closure` |
| `hEnd` (family theorem) | `ActualFamily.outgoing_chord_protected` / `incoming_chord_protected` (`Readback:145/160`) applied to `(F.chordEquiv 0 …).symm c`, plus zero-H constancy |
| `hFrozen` | `Family.frozen b q (Or.inr _)` (`NativeCylindricalAdmissibleFamily.lean`), `subset_closure` |

Packages (new modules under `JainFirst/Unconditional/CylindricalFredholm/`):

1. `FamilyStripFamilies.lean` (~70 lines): the generic family analogue of
   `exists_mixedStageCobordismRelativeUniformLabelSections` producing `MixedStageCobordismRelativeUniformStripFamily`
   (reference, profile, certificates, physical slice) with `r, η` before `k`: the single-datum proof
   (`MixedStageCobordismRelativeUniformSections.lean:103–156`) with the analytic theorem replaced by
   `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (same 6-component output) and the
   generic `cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections`. Needed because the existing
   family wrapper drops the reference/certificate fields the CrossBlock selection type requires.
2. `FamilySections.lean` (~150 lines): the cylindrical attachment for both profiles → `FamilyOrdinarySections`.
   Working template of the same attachment pattern (closure of a free region, `subset_closure`, chord
   cover): `MixedStageNativeIncomingGraphClearJointAtlas.lean:135` (another native family).
3. `FamilyWeight.lean` (~80 lines): `FamilyCountCap` (min of finitely many `η`) and
   `FamilyJointCountSpectralWeight` (mirror of `exists_joint_count_spectral_weight`), plus the
   `FamilySelection` corollary (choice).
4. `Audit.lean` (~50 lines).

Total ≈ 350 lines, 4 modules. Base artifacts to build first (`build_missing.py`): 6 modules
(`CobordismFixedBoundaryFamily{CommonEndEnergy,CommonEndJets,FiniteEndRate,FramedEndWeights,UniformWeightFredholm}`,
`MixedStageCobordismRelativeFamilyUniformSections`); the 10 admissible-family modules were built by this survey.

**Why the window must precede `b` (not just fixed-member sections).** The retained `δ` is chosen at the
initial selection, before `all-strip-regularity` selects `b*`. A window obtained after `b*` need not contain
`δ`. The family theorem's `η` depends only on `F` (end operators are frozen), so Part A' can be merged into
the initial weight. **Ordering risk:** the families `Fam s` must be chosen *before* the weight; and the weight
must be the *same* one retained by `--common-spectral-weight` (`exists_joint_count_spectral_weight` already
strengthens that initial selection the same way) and by the Antigravity `continuation-analysis--common-weight`
cap (which currently uses only the baseline windows). Prefer the cap form `FamilyCountCap` and have one
coordinator-owned final `δ := min(caps)/2`.

#### Part B — remaining open (nothing provable now)

Statement (manuscript): for both comparison directions and the whole homotopy family `ρ_T`, every
moving-boundary continuation strip of the selected cylindrical continuation data has a native weighted section
whose derivative is Fredholm at the retained `δ`. Lean objects: `ContinuationData.CylindricalContinuationFamily`
(both `forward`) and the homotopies of `continuation-analysis--parameter-data` (not constructed).

Exact obstruction (unchanged from `blueprint/evidence/admissible-cylindrical-fredholm-frontier.md`, re-checked):
1. No native nonlinear section for a moving-boundary strip on the planar×sphere cylinder: the inputs of
   `spatialSection_realized_of_continuationCoefficients` (spatial tube, bounded finite-feature background, exact
   coefficient identities) are constructed only for the compact trine/equator pair
   (`HamiltonianImageContinuationTrineNativeSection`), not for these noncompact branes. This is
   `continuation-analysis--sections` (Open, unclaimed).
2. No attachment of the straightening `Φ_{-(1-t)ρ(s)}` (`PlanarGraphContinuation.lean` has only the planar
   shear and collar areas), no limiting boundary-plane identification, no `dΦ` conjugation of the weighted
   linearizations.
3. The end weight and end jets for these families are `continuation-analysis--common-weight` / `--end-jets`
   (Open; active Antigravity lane).
4. The homotopy family itself (`continuation-analysis--parameter-data`) is not constructed.

Part B coincides with `continuation-analysis--fredholm` (restricted to the cylindrical `K_b`) and
`continuation-analysis--parameter-fredholm`; none of the five consumers of this action uses it.

### 4. Verdict

**A provable part exists** (Part A + A', ≈350 lines in 4 modules, one session, no new analysis: pure
attachment of proved suppliers to the existing family Fredholm theorem). The action **cannot be closed
completely now**: Part B has no native section/derivative and depends on Open actions
(`continuation-analysis--sections`, `--common-weight`, `--end-jets`, `--parameter-data`).
Recommendation for the coordinator/statement referee: split this action into
(A) "Fredholm sections for every strip of every member of the retained admissible cylindrical family, both
profiles, window before the parameter" + (A') the family cap in the initial weight, and leave the moving
boundary/homotopy clause to `continuation-analysis--fredholm` / `--parameter-fredholm` (currently a duplicate
conclusion). Do not start Part A' without agreeing the single-`δ` order with the Antigravity weight lane.

### 5. Design observations

* `continuation-data` builds the cylindrical comparison families over the **baseline** `actualSharedData`
  (`CylindricalContinuationFamily.family : AdmissibleContinuationFamily (ContinuationData.ofStripData (actualSharedData …))`),
  while the cylindrical count/regularity use a selected member `F.data b*` of the admissible family. Unless
  `b* = 0` (baseline regular), the comparison does not join the counted data; the frontier memo notes this
  identification is a separate open attachment. Worth a referee look before Part B work.
* The existing family wrapper `MixedStageCobordismFamilyPhysicalSections` drops the zero-weight reference and
  the index certificate; the CrossBlock interface needs `MixedStageCobordismRelativeUniformStripFamily`, hence
  package 1 above.
