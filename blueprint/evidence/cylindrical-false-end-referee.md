# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--false-end-residual-regularity

Source: `research/agents/weight_actions/cylenddata/referee3/REPORT.md`

## Referee report (feref, 5 Dec 2026): `cylindrical-test-curves--false-end-residual-regularity`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own file is `research/agents/cyl_end_data/false_end/referee/feref_Check.lean`.

**Verdict: ACCURATE WITH WORDING.** The Lean proves the regularity statement as written, at every stage including
∅ and the full stage. Before recording, two record changes are required (H1, H2 below). Without them the proposed
arrow reversal makes the cap action depend on the regularity statement, when what it actually needs is the cap.

### Check module

- Strict leanq check: exit 0 with no output. It imports `FalseEnd.Main`, `Boundary.Main` and `Escape.Main`
  together, with no instance clash.
- Seven enforced three-axiom guards: `falseEndResidualRegularity`, `falseEndWeightCap`, `activeJointCentersExist`,
  `activeResidualRegular`, `escapeNeighbourhood`, and the check's own `chain` and `consequence`.
- **`chain`** (the ∀-chain), with `Jref = J₀` and `upper = manuscriptUpper hR edge`: for every height `a` with
  `hEnd` and `hFinite`, the neighbourhood N from `escapeNeighbourhood` and a cap ε > 0 chosen before any collar or
  family (from `falseEndWeightCap a (fun s ↦ hEnd (s,false))`); then for every `U ⊆ N` with `EndCollar`, every
  `Q : EndFamily` over U and every δ ∈ (0, ε): `FalseEndWeight Q δ` and `∀ᶠ p in residual Λ, ∀ s, FalseEndRegular Q
  p s δ`. The visits hypothesis is literally `(hEsc U hUN hU Q p (s,false)).2`; the proof goes through
  `falseEndRegular_allStages` (Assembly.lean:106), with no glue lemma.
- **`consequence`**: δ = ε/2 has the weight property; some parameter p exists (the residual set is dense in ℓ²); at
  that p, for s = ∅ and s = univ explicitly, every nonstationary strip `u` of `Q.data p (s,false)` between end
  chords has a chart that is `SectionRealized` with the literal `graphBranes G φ vertex` and
  `nativeTraceEndStageBrane … (s,false)`, with a core point b with `c.map b = u.map`, `c.sectionMap b = 0` and
  `fderiv` onto (`ActualStripStateRegular` unfolded).
- Receipts: all 15 sources under `FalseEnd/` have a successful `build` receipt that matches the current source
  sha256.

### Q1. Is the Lean what the statement says, and is it non-vacuous? Yes.

- **The regularity predicate.** `FalseEndRegular` (Interfaces.lean:368–372) quantifies over all
  `x y : EndChord … (Q.data p (s,false)) (s,false)` and every nonstationary `u`, and concludes
  `ActualStripStateRegular B₀ (nativeTraceEndStageBrane … (s,false)) δ u` with B₀ = `graphBranes G φ vertex`.
  `falseBrane` (Adapter.lean:122) shows by `rfl` that this end brane equals `nativeStageBrane s`. This is exactly
  the conclusion shape of `EndDataRegular` (CylindricalRegularity/Interfaces.lean:326–332).
- **The action.** `FalseEndResidualRegularity` (Interfaces.lean:380–389) fixes the data in the order a → U → Q → δ;
  then for every s (no guard), a residual set of p. Proved with no hypothesis at Main.lean:36. The hypothesis `hEnd`
  covers only the false part, which makes the theorem stronger.
- **`FalseEndWeight` is satisfiable and independent of regularity.** It is defined at Interfaces.lean:359–362 and
  contains only `HeightChordPairAdmissible` and `MixedStageCompatibleCoreFredholmAt`; neither involves
  surjectivity. `falseEndWeightCap` (Reduction.lean:34, via Assembly.lean:94–103 and `datumWeightCap` at
  Adapter.lean:204) gives ε depending on the height alone, uniform over every `EndCollar` U, every Q and every p.
- **The visits and collar hypotheses** are exactly what `escapeNeighbourhood` supplies: `EndCollar` is the binder of
  `CollarEscapes` (Escape/Interfaces.lean:111–115), the visits are its second conjunct at the index (s,false). The
  action does not require `U ⊆ N` (a weaker hypothesis, harmless).
- **The re-typing is faithful.** The only use of `coverage` was at Universal/AtVisit.lean:168, where the cutoff is
  already known to be nonzero (:160); the copy uses `fam.active_support (q w) hχ'` (Centres/AtVisit.lean:198).
  Package I derives `active_support` from `Q.cutoff_support` through `subset_tsupport` (Adapter.lean:159). The rest
  of the diff is renaming.
- **The removed `HeightStage` guard.** The copies never use `OrdinaryStageFamily`, so the protected base branch at ∅
  and the zero Hamiltonian at the full stage never arise. The family is `p ↦ Q.data p (s,false)`; at every stage it
  has the height Hamiltonian (`sameHamiltonian`, Interfaces.lean:95) and the J₀ Cayley chart with zero base
  coefficient. Every stage-dependent input holds at all stages: `FrozenCollars`
  (StagePerturbation/Interfaces.lean:134–136); `GenericHeightAxes` (OrdinaryStage/Interfaces.lean:95–97, from
  `falseEndGenericAxes`, Assembly.lean:63); `RequiredVisits` at any s; `genericHeightAxes_finite` at s
  (Residual/Stratum.lean:173). `WeightedReadout` (StageRegularity/Interfaces.lean:375) is stated for arbitrary maps
  at any stage. The original guard only filtered stages of the class (original Stratum.lean:166). The check
  instantiates ∅ and univ explicitly.
- **No selected member of `mixed-regularity` is used** (no `mixedRegularity`, `residualRegularMember`,
  `perturbedMember`, `changeInterior`, `sorry` or `native_decide` in code).

### Q2. Status

Formalized is honest for the regularity statement "for every weight with the false-end weight property": all its
objects exist in Lean; the hypothesis is a defined property, proved satisfiable below a cap that depends only on
the height; the hypothesis does not restate the conclusion. The arrow from the Open `end-family-weight-cap` can go:
the statement no longer mentions a retained weight. The reversal is right in direction, because the cap action must
take its cap ≤ ε(a). But what the cap action consumes is `falseEndWeightCap`, not the regularity theorem. The
proposed record bundled two independent conclusions (node policy: split independent conclusions).

### Q3. Inputs after the change

All five are used: `end-perturbations` (`EndFamily`, `EndCollar`, `EndChord`); `fixed-boundary-structures`
(`manuscriptUpper`, J₀); `end-escape-collar` (`EndVisits`, `CollarEscapes`); `false-end-round-seeds`
(`falseSeedRound`, `falseBaseCoefficientZero` (Adapter.lean:148), `falseEndGenericAxes`); `mixed-regularity` — an
honest but coarse arrow: the reused theorems sit in files that only `mixed-regularity` lists (`frameConjugacy`,
`weightedReadout`, `exists_mixedStageCompatibleCore_certifiedJetBackground`,
`isFredholm_spatialLinearization_of_fredholmAt`, Joint/Section, Joint/Partials, Residual/Carrier); its sub-inputs
are transitive through it. No arrow from `end-nondegeneracy` is needed, since the statement holds for every height.
Under H1, the new cap node needs `mixed-regularity--selected-weight` directly: every lemma of `datumWeightCap` is in
that node's files.

### Q4. Required changes

**H1 — split the cap into its own node.** New node `cylindrical-test-curves--false-end-weight-cap`, status proved,
title "Cap the weights of the false ends".

- statement: "With the manuscript boundary structures: for every height a with nondegenerate chord endpoints at the
  false end indices there is ε(a) > 0, depending on the height alone, such that every δ ∈ (0, ε(a)) has the
  false-end weight property for every closed collar U of the chord starts of all end indices and every end family Q
  over U: for every parameter p, every stage s (∅ and the full stage included) and every chord pair of
  Q(p)(s, false), δ is admissible (realized end gap, invertible end models, member-uniform C¹ end decay above δ)
  and every strip of the pair has the realized Fredholm section of the compatible-core theorem at δ."
- assumptions: "Manuscript boundary structures (lines 740–766). The members Q(p)(s, false) keep the height
  Hamiltonian of the round datum and are round near every chord graph (frozen collars), so the uniform caps of the
  round height datum apply; ε(a) does not depend on U, Q or p. No regularity is used or asserted."
- evidence: "falseEndWeightCap (FalseEnd/Reduction.lean:34) proves FalseEndWeightCap (Interfaces.lean:394) with no
  hypothesis, via falseEndWeightCap_of_packages (Assembly.lean:94) from datumWeightCap (Adapter.lean:204: min of
  exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts, …_uniform_endModels,
  exists_reference_spectralCap, …_memberUniform_C1), falseFamilies, falseCollars, activeEndsRound (Adapter.lean).
  FalseEndWeight: Interfaces.lean:359. Strict builds with receipts; enforced axiom guards; statement referee feref."
- needs: fixed-boundary-structures, end-perturbations, false-end-round-seeds, mixed-regularity--selected-weight.
  Consumer: end-family-weight-cap.

Change the cap arrow to the new node. Remove `falseEndWeightCap` from this action's THEOREMS and checks.

**H2 — `end-family-weight-cap` statement.** Append: "and not above the cap ε(a) of
cylindrical-test-curves--false-end-weight-cap, so that the retained weight has the false-end weight property for the
retained end family."

**M1 — this action's statement:** "With the manuscript boundary structures: for every height a with nondegenerate
chord endpoints at the false end indices, every closed collar U of the chord starts of all end indices, every end
family Q over U whose members at the false indices have the visits of the escape collar, and every weight δ with the
false-end weight property: for every stage s (including ∅ and the full stage), residually many parameters p make
every nonstationary strip of the end equation Q(p) at the index (s, false), between the vertex brane and the end
brane of (s, false) (the stage brane), regular at δ in a realized chart."

**M2 — this action's assumptions.** Replace the sentence on the retained weight with: "the false-end weight property
is the admissibility of δ for every chord pair of every Q(p)(s, false) and the Fredholm compatible-core section at δ
of each of their strips; it holds below the cap of cylindrical-test-curves--false-end-weight-cap, and the retained
weight is taken there by cylindrical-test-curves--end-family-weight-cap." Add: "One residual set for all stages:
falseEndRegular_allStages (Assembly.lean:106)."

**M3 — this action's evidence.** Add line references (Main.lean:36, Interfaces.lean:380, Assembly.lean:56,
Centres/JointCenters.lean:137, Residual/Stratum.lean:205, Adapter.lean:144); name the reused sources
(frameConjugacy, weightedReadout, the joint section, the certified jet background, Fredholm by conjugacy); drop the
cap sentence (it moves to H1); note: "the only use of coverage (StageRegularity/Universal/AtVisit.lean:168) is
replaced by active_support at the nonzero cutoff (Centres/AtVisit.lean:198)".

**L1 — referee path:** the REFEREE file must hold this report. **L2 — stale Lean docstrings (optional):**
Reduction.lean:19–20, Interfaces.lean:12–16, FalseEnd/Audit.lean:9–10 still describe C′/R′ as remaining.

### Is the statement too weak for the consumer `end-data-regularity`?

Not as such: the weight (a fixed δ), the order of the data (a → U → Q → δ), the branes and chords (the literal
ones, identical to `EndDataRegular`), the stages (every stage, with one residual set via
`falseEndRegular_allStages`) and the hypotheses (each supplied in exact shape by proved nodes, plus the cap through
H1 and H2) line up. The remaining gap is only the weight: that gap is H2, an obligation of the Open cap action.

### Optional checks not done

Not every line of `Centres/Section.lean`, `AmbientAction.lean` and `DatumJets.lean` was reviewed by diff (trusted
through compilation and the guards); no instance of the true indices was tested.


---

## Survey: cylindrical-test-curves--false-end-residual-regularity

Source: `research/agents/weight_actions/cylenddata/false-end-survey-PLAN.md`

## Plan: `cylindrical-test-curves--false-end-residual-regularity` (survey/architect `fer`, 5 Dec 2026)

Route: consults 021 and 022, way 2 (`blueprint/evidence/cylindrical-end-regularity-decision.md`). Nothing here designs
another route, weakens the record statement, or reuses the selected member of `mixed-regularity` /
`residualRegularMember`: the selection is made anew inside the literal family `p ↦ Q.data p (s, false)`.

### 0. Verdict

**A provable part exists and is compiled; the action is not closed.** Compiled with strict builds (no `sorry`, no
axiom; 26 enforced Std3 guards): the statements, the checked assembly, eight of the ten packages (I, FC, FV, AR, W',
E', X, T), the false part of the weight cap (`falseEndWeightCap`, no hypothesis), and the reduction
`falseEndResidualRegularity_of_centres_residual : C' → R' → FalseEndResidualRegularity`. What remains is exactly two
packages, C' (`ActiveJointCentersExist`) and R' (`ActiveResidualRegular`): the proofs of `jointCentersExist` and
`residualRegular` of `mixed-regularity` re-typed from `HeightStagePerturbation` to `ActiveHeightFamily` (the same
fields with the global `coverage` replaced by support inclusion at active points), with the `HeightStage` guard
dropped. They are mechanical copies (~650 lines; one line of mathematics changes, `Universal/AtVisit.lean:168`), not
new mathematics, but they are not done. The only other non-proved input is the retained weight `δ` itself: the action
takes `FalseEndWeight Q δ` (the shape `end-family-weight-cap` must supply); its false part is now a proved cap from the
height alone, so the Open cap node only has to take `min` with `falseEndWeightCap`.

### 1. Collision check (first)

No other lane works on these objects. `blueprint/coordination.md`, row "Claude cylindrical regularity and end data"
(this lane), claims `false-end-residual-regularity`; `CylindricalEndData/FalseEnd/` did not exist; the sibling agents
of the lane are read-only (`ret` audit, `beref` referee). `StageRegularity/`, `StagePerturbation/` unchanged since
4 Dec; no untracked file in them.

### 2. The exact statement (`FalseEnd/Interfaces.lean`)

Objects: `G φ edge`, `hR : 0 < R`, `[Fact (R < 1/8)]`; manuscript structures `Jref = J₀`
(`productStructure_compatible`), `upper = manuscriptUpper hR edge` (`Boundary/Structures.lean:84`);
`P a i = originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i`.

```lean
def FalseEndWeight (a) (U) (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ) : Prop :=          -- Interfaces.lean:359
  0 < δ ∧ ∀ (p : Λ) (s : Finset E) (i o : mixedStageChord G (Q.data p (s, false)) s),
    HeightChordPairAdmissible G φ (Q.data p (s, false)) s i o δ ∧
      ∀ u : Strip (Q.data p (s, false)) i o, MixedStageCompatibleCoreFredholmAt G φ a u δ

def FalseEndRegular (a) (U) (Q) (p : Λ) (s : Finset E) (δ : ℝ) : Prop :=               -- :368
  ∀ (x y : EndChord G edge hR (Q.data p (s, false)) (s, false)) (u : Strip (Q.data p (s, false)) x y),
    u.Nonstationary →
    ActualStripStateRegular (graphBranes G φ .vertex) (nativeTraceEndStageBrane hR _ edge (s, false)) δ u

def FalseEndResidualRegularity : Prop :=                                                 -- :380
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E, NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel s) (P a (s, false))
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR _ edge (s, false)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ Q : EndFamily hJ₀ Up hUp a U,
      (∀ p s, EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (s, false)) (s, false)) →
      ∀ δ, FalseEndWeight G φ edge hR a U Q δ →
        ∀ s : Finset E, ∀ᶠ p in residual Λ, FalseEndRegular G φ edge hR a U Q p s δ
```

Also: `FalseEndWeightCap` (`:394`, one cap from the height alone, for every collar and family), and the retained form
`RetainedFalseEndRegularity` (`:405`: at the height, escape neighbourhood, collar and family of
`retainedEscapeCollar`, a cap for the retained `Q`, and for every `δ` with `FalseEndWeight` and every stage the
residual regularity). `falseEndRegular_allStages` (Assembly) gives one residual set for all stages.

Choices, answered:

* **Weight.** `FalseEndWeight` is the `StageWeight` shape (`SelectedWeight/Interfaces.lean:149`) for the end members at
  the false indices, every stage. Of it the proof uses `0 < δ`, the Fredholm part (package C') and the C¹ end decay of
  `HeightChordAdmissible` part 3 (package E'); the spectral and end-model parts come for free from the same cap.
  `falseEndWeightCap` (proved) shows it holds for every `δ ∈ (0, ε(a))`, `ε(a)` = min of the four caps of
  `heightWeightCap_exists` (all stage-uniform and member-free). **For `end-family-weight-cap`:** take `min` with this
  `ε(a)`; then the retained `δ` satisfies `FalseEndWeight` for the retained `Q`.
* **Stages.** All `s : Finset E`, including `∅` and `Finset.univ`.
* **Branes.** `nativeTraceEndStageBrane … (s, false)` **is** `nativeStageBrane s` (`falseBrane`, `by rfl`;
  `nativeTraceEndStageParam … (s, false) = nativeStageParam s`); the chords differ only in the spelling of the upper
  set, `range (nativeStageParam s)` vs `edgeStage s` (`falseRange`, `range_nativeStageParam`), handled by `subst`
  transports (`Adapter.lean:64–92`).
* **Conclusion.** `ActualStripStateRegular` (the `EndDataRegular` shape, `CylindricalRegularity/Interfaces.lean:326`),
  residual in `p`, per stage.

#### Hypothesis tracing (only proved nodes)

| binder | supplied by |
| --- | --- |
| `a`, `_hEnd` (false part) | `retainedEscapeCollar` (`Escape/Main.lean:46`, node `end-escape-collar`) / `exists_manuscriptHeight_smallCollar_endFamilies` (`Boundary/Main.lean:113`, node `fixed-boundary-structures`), both from the one invocation of `exists_nativeCylindricalEnds_aligned_references` (node `transverse-test-image--common-height-family`). Both nodes: proved in Lean today, referee running; committed blueprint still says Open. |
| `U`, `EndCollar` | `retainedEscapeCollar` (collar inside the escape neighbourhood, `smallCollars`) |
| `Q : EndFamily …` | `retainedEscapeCollar` via `endPerturbations` (`CylindricalEndData/Main.lean:45`, node `end-perturbations`, proved). `EndMembers` is not needed. |
| `EndVisits` at false indices | `retainedEscapeCollar`, last conjunct (`.2`), or `escapeNeighbourhood` for every family |
| `δ`, `FalseEndWeight` | **Open node `end-family-weight-cap`** (retained `δ`), in exactly this shape; its false part is proved: `falseEndWeightCap` (`Reduction.lean:34`). |
| `GenericHeightAxes G φ a` | not a binder: `falseEndGenericAxes` (`Boundary/FalseSeed.lean:141`) from `_hEnd` |
| zero base coefficient, round false seed | not binders: `falseBaseCoefficientZero`, `falseSeedRound` (`Boundary/FalseSeed.lean:101, 117`) |

`retainedFalseEndRegularity_of` (`Assembly.lean:120`) checks the tracing: from the action and the cap it builds
`RetainedFalseEndRegularity` out of `retainedEscapeCollar` alone.

### 3. The adapter, package by package

`mixed-regularity` concludes `Surjective (selectedSection …).linearization` for members of `OrdinaryStageFamily`
through `mixedRegularity_of_packages` (`StageRegularity/Assembly.lean:78`): admissible region → `perturbedMember` →
`stageWeight_fredholmAt`, `selectedEndJetsAction` → `jointCentersExist` (C) → `residualRegular` (R) →
`surjective_of_mixedStripRegular` (FrameConjugacy). For the false ends nothing of the class is used (no
`perturbedMember`, no `StageWeight`, no `selectedSection`, no `OrdinaryStageFamily`).

**Why not an instance of `HeightStagePerturbation`.** Its field `coverage : Icc 0 1 ×ˢ range ι ⊆ interior support`
(`StagePerturbation/Interfaces.lean:80`) is global; the end family's support is a per-index field and enters the
data through `nativeRelativeHilbertCoefficient … support cutoff` (`smoothAmbientHilbertMap K` is the weighted synthesis
of the seminorms of `K`, `SmoothAmbientHilbertParameters.lean:28`), so no other support gives the same members, and
`EndFamily.cutoff_support : tsupport cutoff ⊆ interior support` does not give `coverage`. Hence the generalization
`ActiveHeightFamily` (`Interfaces.lean:81`): same fields, `coverage` replaced by
`active_support : cutoff (t, ι x) ≠ 0 → (t, ι x) ∈ interior support`. Grep of every field use in `StageRegularity/`:
`coverage` is used **once**, `Universal/AtVisit.lean:168`, at a visit where the cutoff is already known to be nonzero
(line 160); there `active_support` replaces it. (Every `HeightStagePerturbation` is an `ActiveHeightFamily`:
cutoff ≠ 0 ⟹ free target ⟹ `t ∈ (0,1)` ⟹ `coverage`.)

Typed objects and how each is supplied for `fam_s := (p ↦ Q.data p (s, false))`:

| typed to | where | false-end replacement |
| --- | --- | --- |
| `fam : HeightStagePerturbation a U` | J (`Joint/Section.lean:284`), U (`Universal/AtVisit.lean:75`, `AmbientAction.lean:80–154`, `JointOnto.lean:57`), C (`Centers/JointCenters.lean:183`), R (`Residual/Stratum.lean:59, 148`), `FixedSlice.lean:41`, `MixedJointCenter`/`MixedStripRegular`/`RegularAt` (`Interfaces.lean:183, 230, 256`) | `ActiveHeightFamily` (package I proves `fam_s` is one: `falseFamilies`) and copies `ActiveJointCenter`, `ActiveStripRegular`, `StageRegularAt` (`Interfaces.lean:140, 183, 209`) |
| `coverage` | `AtVisit.lean:168` only | `active_support` from `EndFamily.cutoff_active` + `cutoff_support` (`subset_tsupport`) |
| `J₀`-centred coefficient, no base | `AmbientAction.lean:126–131` (`fam.coefficient`) | `EndFamily.coefficient` with `baseCoefficient (s,false) = 0` (`falseBaseCoefficientZero`), `compatibleCayleyFormula` unfolded (`falseFamilies`) |
| `cutoff_support ↔ chordFlowFreeTarget (mixedStageRoundData a) U` | AtVisit:160, ConsumerFit:111 | `cutoff_active ↔ endFreeRegion a U` and `endFreeRegion a U = chordFlowFreeTarget (mixedStageRoundData a) U` (`falseFreeRegion`) |
| `zero_round`, `frozen` | Family.lean, ConsumerFit:101 | `EndFamily.frozen` + seed `= J₀` (`originalHeightData_false_tangentEndomorphism`) |
| `FrozenCollars G a U` | J, U, C | `falseCollars` (package FC) from `EndCollar` at the false indices |
| `RequiredVisits G a U A s` | C | `falseVisits` (package FV) from `EndVisits` |
| `HeightStage G s` | only guards in C, R (and the class) | dropped: every stage. No proof uses `s ≠ ∅` or `¬(univ ∧ FinalDisjoint)`; all Pairwise inputs are stage-uniform (`exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`, `…_memberUniform_C1`, `…_uniform_endModels`, `exists_reference_spectralCap`, `mixedStageCompatibleCore_nondegenerate`, `genericHeightAxes_nondegenerate/finite` all quantify over every stage) |
| `edgeStage s`, `nativeStageBrane s` | everywhere | unchanged; `falseRange`, `falseBrane` connect them to the end chords/brane (package T) |
| Fredholm at δ (`stageWeight_fredholmAt`) | C | `FalseEndWeight`'s Fredholm part (member-free cap: `datumWeightCap`) |
| end jets above δ (`selectedEndJetsAction`, member-typed) | R | `datumEndJets` (package E', copy for a datum) |
| round chord ends (`fam.ends_round`, Family.lean:142) | C, E', W' | `activeEndsRound` (package AR) |

**At `s = ∅`.** The class's protected base branch (vertex product of the local datum) is not involved: we never form
an `OrdinaryStageFamily`. `(∅, false)` carries the height datum (seed `mixedStageRoundData a`), its chords end on
`edgeStage ∅`, finite and nondegenerate by `GenericHeightAxes` (which contains stage `∅`), so the analytic proof is
literally the same.
**At the full stage.** `isEmpty_chords_final` (zero Hamiltonian when the final supports are disjoint) is not used and
does not apply: `(univ, false)` has the height Hamiltonian and possibly chords; it is treated like every stage.

**Conclusion → realized chart (package X, proved).** A regular witness `ActiveStripRegular` contains a joint centre
whose tube chart at the reference parameter is realized (`section_realized`); `withRelativeSection_realized`
(`NativeInterface/V2/StripSectionChartRelative.lean:42`) re-sections it at `p` with the same map/frame/core, and its
derivative at the coordinate is that of the spatial section of `p` (`ActiveJointCenter.fderiv_fixedSpatial`, copy of
`FixedSlice.lean:41`), onto by `derivative_onto`. So `ActualStripStateRegular B₀ (nativeStageBrane s) δ u` follows
directly — **no chart transfer and no frame conjugacy** (unlike `CylindricalRegularity/Conjugacy/` or
`StageRegularity/Frame/`, which compare with `selectedSection` or with `CrossBlock` selections). Package T then
rewrites to the end chords and the end brane.

### 4. Packages

| pkg | statement (`Interfaces.lean`) | status | lines | start lemmas | risk |
| --- | --- | --- | --- | --- | --- |
| I | `FalseFamilies` `:422` | **proved** `falseFamilies` (Adapter:144) | 35 | `falseBaseCoefficientZero`, `falseSeedRound` | — |
| FC | `FalseCollars` `:429` | **proved** (Adapter:133) | 5 | `chordStarts_transport` | — |
| FV | `FalseVisits` `:434` | **proved** (Adapter:139) | 5 | `visits_transport`, `falseFreeRegion` | — |
| T | `FalseChordTransport` `:441` | **proved** (Adapter:127) | 5 | `falseBrane`, `falseRange` | — |
| AR | `ActiveEndsRound` `:319` | **proved** (Adapter:181) | 25 | copy of `HeightStagePerturbation.ends_round` | — |
| W' | `DatumWeightCap` `:335` | **proved** (Adapter:204) | 30 | copy of `heightWeightCap_exists` (`SelectedWeight/Main.lean:62`) | — |
| E' | `DatumEndJets` `:326` | **proved** (DatumJets:136) | 120 | copies of `stageWeight_endDecay` (`SelectedWeight/ConsumerFit.lean:83`), `strip_tail_allOrders`, `pairEndJets_of_heightStage` (`SelectedEndJets/Main.lean:85, 157`) | — |
| X | `ActiveRegularRealized` `:311` | **proved** (Realized:87) | 70 | `withRelativeSection_realized`; copy of `fderiv_fixedSpatial` | — |
| J' | `ActiveJointSectionExists` `:218` | open (part of C') | ~45 | reuse **as is** `exists_mixedStage_relativeJointSection_of_jetBackground` (`Joint/Section.lean:72`, generic in the family) and `exists_heightStagePerturbation_frozenOpenChords` (`StagePerturbation/ConsumerFit.lean:82`, takes only `FrozenCollars`); copy `jointSectionExists` (Section:284), `chordEquiv` (ConsumerFit:62), `eq_of_mem_frozen` (:101) | low |
| U' | `ActiveUniversalAtVisit` `:258` | open (part of C') | ~380 | copy `AmbientAction.lean:80–252` (4 decls), `exists_heightStagePerturbation_cutoffWindow` (ConsumerFit:111), `surjective_mixedStageJoint_partials` (AtVisit:75), replacing line 168 by `fam.active_support _ hχ'`; engines reused: `surjective_stripWeightedUniversal_of_hilbertWindow`, `fderiv_nativeRelativeHilbert_family`, `surjective_nativeCompatibleAmbientAction` | low (mechanical; heartbeats 9–11.5M as in the originals) |
| C' | `ActiveJointCentersExist` `:287` | **open** | ~80 (+J', U') | copy `jointSection_fredholm_onto_of_universalAtVisit` (JointOnto:57) and `jointCentersExist_of` (JointCenters:183); reuse as is `exists_mixedStageCompatibleCore_certifiedJetBackground` (:90), `isFredholm_spatialLinearization_of_fredholmAt` (:150), `frameConjugacy` | low |
| R' | `ActiveResidualRegular` `:298` | **open** | ~150 | copy `residual_mixedStage_regularChordStratum` (Stratum:59) and the per-stage part of `residualRegular_of_weightedReadout` (:148); reuse as is `weightedReadout`, `exists_mixedStagePhysicalWeightedCarrier`, `exists_nativeRelative_badParameterNeighborhood`, `residual_nativeRelative_good_of_local`, `genericHeightAxes_finite`, `contDiffOn_mixedStageChordAmbient` | low |

Parallelism: U' (largest) ∥ R' (needs only the structure `ActiveJointCenter`, already compiled) ∥ J'+JointOnto. C'
after J', U'. Then `Main.lean`: `falseEndResidualRegularity := falseEndResidualRegularity_of_centres_residual … hC hR`
and `retainedFalseEndRegularity`, plus audit. Estimate ~650 new lines, almost all verbatim copies under
`CylindricalEndData/FalseEnd/` (no base module edited). Alternative (cheaper, not allowed by the lane rules): refactor
`StageRegularity` to `ActiveHeightFamily` and derive the `HeightStagePerturbation` forms by the forgetful map — this
edits Formalized files; only the coordinator could decide it.

### 5. What stays open (explicit obligations)

1. `ActiveJointCentersExist G φ` (C') — with J', U' and the JointOnto copy.
2. `ActiveResidualRegular G φ` (R').
3. The retained `δ` with `FalseEndWeight` for the retained `Q`: owned by `end-family-weight-cap` (Open); it has to
   take `min` with `falseEndWeightCap` (proved) before selecting `δ`.
4. Blueprint (coordinator): the inputs `fixed-boundary-structures` and `end-escape-collar` are Open in the committed
   blueprint (proved in Lean, referee running); `mixed-regularity` as an input means its analytic packages, re-typed.
   `EndMembers` is not needed by the action.

### 6. Collision risks

* `JainFirst/Unconditional/CylindricalEndData/FalseEnd/` is new; namespace
  `JainFirst.Unconditional.CylindricalEndData.FalseEnd`. Copied declarations have new names (`Active…`, `datum…`,
  `false…`); no clash with `StageRegularity` or `StagePerturbation`.
* `EndDataRegular` (`CylindricalRegularity/Interfaces.lean:326`) will be re-typed to `Q.data p` by the owner of
  `end-data-regularity`; `FalseEndRegular` is already in that shape (same branes, same chord type) for the false
  indices of `endIndex`.
* The image-end action (`image-end-residual-regularity`) will need an analogue of `ActiveHeightFamily` with a base
  coefficient and a non-round upper brane; it should not reuse `ActiveHeightFamily` (round `J₀` chart, stage brane).

### 7. Files and strict results (all `leanq build`, warnings as errors)

| file | lines | result |
| --- | --- | --- |
| `FalseEnd/Interfaces.lean` | 450 | passed (`fer_build_interfaces.log`) |
| `FalseEnd/Adapter.lean` (I, FC, FV, T, AR, W') | 231 | passed (`fer_build_adapter.log`) |
| `FalseEnd/Realized.lean` (X) | 110 | passed (`fer_build_realized.log`) |
| `FalseEnd/DatumJets.lean` (E') | 160 | passed (`fer_build_datumjets.log`) |
| `FalseEnd/Assembly.lean` | 139 | passed (`fer_build_assembly.log`) |
| `FalseEnd/Reduction.lean` (`falseEndWeightCap`, reduction to C', R') | 51 | passed (`fer_build_reduction.log`) |
| `FalseEnd/Audit.lean` | 116 | passed (`fer_build_audit.log`); 26 enforced `[propext, Classical.choice, Quot.sound]` guards, 11 examples |
