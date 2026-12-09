# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


## Editorial correction from the subsequent integration review — 5 December 2026

This note is separate from the original referee report. Three summary occurrences of `empty` below have been
corrected to `nonempty` to match `NativeSelectedStripProfile.essential` in
`JainFirst/Floer/NativeStripSelectedProfiles.lean`:
`concentration.Nonempty ∨ strip.Nonstationary`.
Thus a concentration-free profile must be nonstationary; a stationary profile with concentration is permitted.
The Lean source and the `OrderedLevels` audit already state the correct disjunction. This editorial correction
changes no Lean declaration, mathematical action, verification boundary or accepted referee verdict. Apart from
these three words and this labelled note, the tracked report is unchanged.

---

## Referee: ordered-levels

Source: `research/agents/weight_actions/ordered/referee/REPORT.md`

## Statement referee report: `ordered-levels` ("Order required ordinary principal levels")

Referee agent `olref` (independent of the authors), 5 Dec 2026. The referee's own write of this file was refused by
the harness; the coordinator transcribed the report from the referee's final message without changing its content.
The section "Applied by the coordinator" at the end is the coordinator's and not part of the referee's report.

The check module and its log are on disk: `research/agents/ordered_levels/referee/olref_Check.lean`,
`research/agents/ordered_levels/referee/olref_check.log`.

Inputs read: the Lean modules `JainFirst/Unconditional/OrderedLevels/` (six modules); the record change
`research/agents/weight_actions/edits_ordered.py`, as it stood on disk at about 11:05 (that version includes the
later right-inverse edit); the committed records from `origin/main` (e90b519; the ordered-levels, input and consumer
records there are byte-identical to fee18ed).

### Verdict: ACCURATE WITH WORDING (conditional on H1 and H2)

- **The Lean is sound.** It proves what it claims with no hypothesis beyond the binders. It is not vacuous, and its
  exhaustion clause gives real meaning to "every required level". The proof structure is sound.
- **The proposed record text must change before publishing.** It contradicts itself in two places (H1, H2 below).
  The other changes are M or L.

### The referee's compiled check

- **Build:** `olref_Check.lean`, strict `leanq check` (warnings as errors). Result: **EXIT 0**. Receipt time
  2026-12-05T11:07:46; source sha256 `7f02910899ff12fabb471bc70f8d2eeac9eca3e2626ba349969cad6a78545176`; no missing
  dependency artifacts. Every theorem below is guarded by `#guard_msgs` to `[propext, Classical.choice, Quot.sound]`.

1. **Axiom guards** for the closing theorems `orderedPrincipalLevels`, `orderedSelectedProfiles`,
   `memberOrderedLevels`; the two packages `stageNondegenerate`, `profileNoConcentration`; and the base theorems the
   proof calls: `GraphCoefficients.exists_actualStage_selected_strip_profiles`,
   `Floer.V4.exists_nativeStrip_selected_profiles`, `OrdinaryStage.chordFiniteness`,
   `EquationPassage.principalEquationPassage`, `nativeSelectedStage_fixedIndex_uniform_energy_bound`,
   `OrdinaryStageBase.vertexProduct_baseStage_nondegeneratePair`.
2. **The weight is satisfiable for every member.** `olref_weight_exists`: every member P has some δ with
   `StageWeight G φ P δ` (from `P.axes_generic` via `heightWeightCap_exists` and `stageWeight_of_cap`).
   `olref_action_for_every_member`: the action instantiated with that weight, for every member and every k.
3. **The instance does not matter.** `olref_action_fresh_instance` and `olref_energy_fresh_instance`: the action and
   `degree-energy-bound`, written out with a fresh `Fact ((1:ℝ≥0∞) ≤ 4)` instance, are proved by the library
   theorems.
4. **No level is missing at unit scale.** `olref_persistent_window_near_centre` and `_frequently`: from
   `LevelsExhaust`, any sequence of radius-2 windows with mass ≥ η > 0 (eventually, or infinitely often) stays within
   a fixed distance of a listed centre. This holds for any η > 0, not only η ≥ χ, and it forces `0 < N`.
5. **Exhaustion has the shape `no-neck` needs.** `olref_exhaust_growing_necks`: `LevelsExhaust` gives distances
   ρₙ → ∞ such that, for every η, eventually every radius-2 window at distance ≥ ρₙ from all centres has mass < η.
   This is exactly the `hMass` window of `no-neck` (`HamiltonianStripNoNeck.lean:72–74`). The window is
   `longitudinalWindow s 2` (`NativeStripSeparatedWindows.lean:32,37`).
6. **The action alone does not pin Z.** `olref_orderedLevelsAlong_insert`, with `olref_principalLimit_mono` and
   `olref_noConcentrationOff_mono`: in the form without profiles, any point of the closed strip can be added to any
   `Z i`. So in `OrderedPrincipalLevels` the `Z i` are only finite supersets of the concentration points. Only the
   export pins them.
7. **What the export adds.** `olref_export_content`, from `orderedSelectedProfiles`: each `v i` is, on all of ℂ, the
   complex map of an actual `Strip (P.data s) x' y'` with chords of P(s); that strip has an integrable density whose
   integral is its energy; `v i` is smooth on the whole closed strip, `Z i` included, and satisfies both boundary
   conditions at every real abscissa; either `Z i` is nonempty or that strip is nonstationary; every point of `Z i`
   eventually carries mass ≥ χ on the translated footprint of every ball around it.

### Q1. Is the Lean what the statement says, and is it non-vacuous?

**Shapes.** `levelWindow` (Interfaces.lean:77–78) is `(u n).longitudinalShift (c n)`. This is literally the window
of `PrincipalEquationPassage` (EquationPassage/Interfaces.lean:120–128). `LevelsOrdered` (:82–84), `LevelsExhaust`
(:89–91), `LevelCarries` (:95–96), `NoConcentrationOff` (:100–101), `PrincipalLevel` (:106–108),
`OrderedLevelsAlong` (:114–117), `OrderedPrincipalLevels` (:138–145), `OrderedSelectedProfiles` (:151–160) and
`MemberOrderedLevels` (:166–174) all match their docstrings.

**Quantifier order.** `∀ P δ hw k, ∃ χ>0, ∃ B, ∀ s (s≠∅) x y u, index → ∃ N σ c Z v` (:139–145). χ and B are
chosen before the stage, the chords and the sequence. This is correct.

**The index hypothesis is the genuine one.** It is verbatim the hypothesis of
`nativeSelectedStage_fixedIndex_uniform_energy_bound` (NativeSelectedStageEnergyBound.lean:76–82), with the same
`selectedSection G φ P hw hs` and the same `hw`. The instance is irrelevant (check 3). So the sequences are the
required fixed-index sequences of `degree-energy-bound`.

**StageWeight is satisfiable** for every member (check 2).

**What equation-convergence and the consumers need is delivered.** `NoConcentrationOff` gives `WindowEnergySmall`
at every δ > 0. That includes the δ `principalEquationPassage` returns for P, which is chosen from P alone.
`PrincipalLimit` is stated for the translated windows `levelWindow (u∘σ) (c i)`.

**Exhaustion is meaningful.** Without it, N = 0 would satisfy everything (`not_levelsExhaust_empty`,
Audit.lean:48–54). With it, every persistent unit window, of any mass η > 0, is within bounded distance of a listed
centre (check 4). Energy at bounded distance R from a centre (the "scale between 2 and R") lies in a compact window
of that level's coordinates, because the centres separate. That energy is governed by the level's limit off Z and,
in the export, by `compact_mass` and `concentration_mass`. What exhaustion correctly does not exclude is neck energy:
many small windows at growing distance. That is `energy-equality` with `no-neck`. The radius-2 window is exactly the
`no-neck` window (check 5). The other `no-neck` inputs (ordered cuts, the cut chord convergence `hstart`) are not
claimed here; they belong to `energy-equality`.

**"Full order".** `LevelsOrdered` gives the longitudinal order and the separation, which is what "its full order"
needs. The relation of this order to the chord ends (output at −∞, input at +∞; StripCore.lean:64–75) and the
matching of ends are not claimed; they belong to the consumers.

**The export limit.** `(p i).strip` (NativeStripSelectedProfiles.lean:46) is a finite-energy Floer strip with chord
ends, smooth on the closed strip (StripCore.lean:64–86). So `v i` is much more than a limit on the strip minus `Z i`
(check 7).

**Non-vacuity with content of the referee's own:** checks 2, 4, 5 and 7. The authors'
`orderedPrincipalLevels_constant_pos` is also correct.

### Q2. Is the proof sound in structure?

**Nondegenerate.lean.** The case split (:91–99) is that of `chordFiniteness`.

- **Base stage:** `rw [P.base]`, then `vertexProduct_baseStage_nondegeneratePair` (:56–60). The lemma is at
  OrdinaryStageBaseEndNondegenerate.lean:134, commit ff9cec9, with a strict receipt from agent `ols`.
- **Height stages:** `mixedStageCompatibleCore_nondegenerate` with `genericHeightAxes_nondegenerate` (:64–67).
- **Full stage with disjoint final supports (:71–86): genuinely vacuous.** Zero Hamiltonian and `eq_id_of_zero` make
  the time-one flow the identity. A solution would then lie in `vertexConstraint ∩ edgeConstraint E`. `FinalDisjoint`
  (OrdinaryStage/Interfaces.lean:80–81) says that set is empty. That stage also has no chords.
- **The nondegeneracy shape is the one the extraction takes** (NativeGraphSelectedBreakWeights.lean:71–72). The match
  is by unfolding through `import all …V2.Application` (Assembly.lean:6), and it typechecks (Assembly.lean:64–65).

**NoConcentration.lean.** `exists_closedBall_strip_setIntegral_lt` (:41–64): antitone discs,
`tendsto_setIntegral_of_antitone`, and an intersection that is a null point. Correct. The limit density is integrable
(`Strip.finiteEnergy` via `integrable_complexDensity`). `nativeSelectedStripProfile_noConcentrationOff` (:78–101): a
ball around z misses the finite Z; a compact closed disc of radius r < ρ lies in the strip minus Z; `compact_mass`
makes the mass eventually < δ; `longitudinalShift_mass` and monotonicity of nonnegative integrals finish. r depends
on z and the eventuality is in the sequence index. That is exactly the quantifier shape of `WindowEnergySmall`
(EquationPassage/Interfaces.lean:57–59). Correct.

**Assembly.lean.** δ_P comes from `principalEquationPassage` (:63). The extraction is applied at every stage with
`stageNondegenerate` and `chordFiniteness` (:64–65). χ is the minimum over the finitely many stages (:66–68).
`lowerCost` (:48–55) is sound: only `window_mass` and `concentration_mass` mention χ, and both are monotone in it.
The budget is `N·χ ≤ N·χ_s ≤ B` (:74). B is the `degree-energy-bound` bound at (P, hw, k), chosen before the stage
(:88). `PrincipalLimit` is part (a) of `principalEquationPassage`, applied to the profile's `convergence` field with
Z = the concentration set and `WindowEnergySmall δ_P` supplied by package P2 (:79–80). The action is the literal
projection of the export (:94–101).

**Builds.** The six modules have strict receipts whose source and artifact hashes (.olean, .private, .server) match
the current files (hashes recomputed). `NativeGraphSelectedBreakWeights.lean` and `NativeStripSelectedProfiles.lean`
have no leanq receipt at all. They were built by lake on 3 Dec; their sources are unmodified and their oleans are
newer than the sources. This means those base modules were never checked with warnings as errors. It does not affect
soundness: the axiom guards show no `sorryAx` and no extra axiom anywhere in the dependency closure (check 1).
"Strict builds" may be claimed for the six modules only. Wording in M3.

### Q3. Is recording the action as proved honest? Scope

**Delivered.** Everything the committed evidence assigns to this action is delivered for P(s), s ≠ ∅: the centres; a
finite Z (a Finset in the closed strip); no concentration outside Z at the threshold of P (in fact at every
threshold); one common subsequence; the order of the levels; in addition, the principal limit of each level and
exhaustion.

**Scope.** The Lean covers every k, which includes index one and index two. The fixed-index form is for s ≠ ∅ only.
That is right: the base stage has no retained index (record of `degree-energy-bound`), and base counts go through the
product route. The trine datum S is `ordered-levels--selected-family`. Nothing the consumers need from this node for
P(s) is missing.

**H1: the proposed assumptions contradict the proposed statement and the proved theorems.** The statement says "Z_i
and v_i are the concentration set and the limit of one retained selected profile". `orderedSelectedProfiles` is in
THEOREMS and asserts a whole `NativeSelectedStripProfile` (NativeStripSelectedProfiles.lean:39–67), with all its
fields. Yet the assumptions say "Not part of this action: the chord ends …, finite energy of the limits, removal of
singularities …, nonstationarity" and "this action asserts nothing about them beyond the four clauses above". That is
false. For the same witnesses the export gives: a finite-energy filled strip with two chords whose complex map is
`v_i` on the whole closed strip (the analytic removal of singularities of the level limit across Z_i, its finite
energy and its chord ends); essentiality (nonstationarity of every level with Z_i = ∅); concentration masses ≥ χ at
every point of Z_i; compact-mass convergence. The export does not give: matching of the chords, the bubbles
themselves, nonstationarity of a level with Z_i ≠ ∅, neck energy, classes, or native unary configurations.

**H2: a second, arbitrary-energy conclusion with an unproved "same level cost".** The statement's last sentence,
"The same extraction, with the same level cost, holds at every stage … bounded energy", is `MemberOrderedLevels`.
That is an arbitrary-energy claim. It contradicts "no arbitrary-energy … claim" in both the proposed and the
committed assumptions. It is a second conclusion bundled into one node, against AGENTS.md ("one self-contained
statement"). "With the same level cost" is stated by no Lean theorem: `MemberOrderedLevels` and
`OrderedSelectedProfiles` each have their own `∃ χ`.

**Base-stage product nondegeneracy.** The compiled proof uses it (`stageNondegenerate_base`). The required form does
not need it mathematically; it is used only because one χ is taken over all stages. It is proved (ff9cec9,
axiom-clean, strict receipt) but no node owns it. The open record `mixed-regularity--base-stage` still says "Not
provable from the proved inputs today: it needs product nondegeneracy, …". No arrow should come from that open node:
it would wrongly make this action conditional. Instead, cite the file here (M2) and correct that record (M5).

### Q4. Arrows and the other edits

**Arrows.** `ordinary-stage-data--chord-finiteness` → `ordered-levels`: right. `chordFiniteness` is used directly at
Assembly.lean:65, and it is already an ancestor. `ordinary-stage-data`, `mixed-regularity--selected-weight` and
`mixed-regularity--selected-physical-section` are already ancestors. The weight and the section enter only through
the statement binders and are passed unchanged to `degree-energy-bound`. They are carried by it, as its `witnesses`
field records. `ordinary-stage-data` is used directly in Nondegenerate.lean (the member fields and
`genericHeightAxes_nondegenerate`, OrdinaryStage/Selection.lean:94). A direct arrow is optional (L2).

`strip-compactness--index-one-sequential-compactness`: add the arrow `ordered-levels` → it (M4). Exact reason: its
own evidence lists "Extraction" and "concentration exclusion … every level has Z = ∅" as its steps. The theorem it
cites, `nativeStageSelectedProfile_smooth_complex_convergence` (Floer/NativeStripC0SmoothStageProfiles.lean:52),
takes `p : NativeSelectedStripProfile sympS inclS u c χ`. That is literally
`GraphCoefficients.ActualStageSelectedProfile`, the type `orderedSelectedProfiles` supplies for k = 1 on the same
subsequence and centres. Today the dependence is only transitive, through `energy-equality` and
`class-stabilization`.

**Consumer notes.** The common levels note: accurate. `energy-equality`: accurate; it should also mention the
unit-scale exhaustion (L4). `class-stabilization`: accurate. `ordinary-low-dimensional-compactification`:
**inaccurate.** "The clauses listed above as owned by this action stay owned by it" is wrong for the centres, the
sets Z and the absence of concentration, which are now supplied for P(s), and for the analytic removal of
singularities of the level limit, its finite energy, its chord ends and essentiality: the profile supplies these for
the same witnesses through its fields `strip`, `input`, `output`, `essential`, `concentration_mass` and
`compact_mass` (NativeStripSelectedProfiles.lean:44–67). That record's list of unmet obligations should be corrected
**by this change**, through its note (M1). Otherwise two nodes own the same conclusions for the same witnesses. The
native-geometry identification, bubbles, matching, accounting and building clauses stay with the compactification.

**The right-inverse edit** (`uniform-right-inverse--proper-stage`) is outside this action and was not refereed. Its
plan is placed inside `blueprint/evidence/ordered-levels-referee.md`, labelled "not refereed" (L5).

### Q5. Required changes

#### H1 — statement and assumptions of `ordered-levels`

Replace the statement by:

"For every member P of the class of ordinary-stage-data, every δ with StageWeight(P, δ) and every integer k there
are a level cost χ > 0 and a bound B, chosen before the stage, the chords and the sequence, such that for every stage
s ≠ ∅, every pair of chords x, y of P(s) and every sequence of actual strips of P(s) from x to y whose retained
selectedSection chart derivatives at zero (the retained completed physical sections of degree-energy-bound) all have
Fredholm index k (index one and index two are the required cases) there are one strictly increasing subsequence and
finitely many levels, N of them with N·χ ≤ B, in full order: centre sequences c₁, …, c_N along the subsequence with
c_j − c_i → ∞ for i < j, eventually strictly increasing in the level index, such that (1) each level eventually
carries original energy at least χ in a fixed window around its centre; (2) each level has a finite set Z_i of the
closed strip off which the strips translated by its centres have no energy concentration, at every positive
threshold; (3) the translated strips converge on the closed strip minus Z_i to a limit v_i in the sense of
equation-convergence (locally uniformly, smooth up to both boundary lines, the Floer equation of P(s), both boundary
conditions, all jets); (4) the levels exhaust the sequence at unit scale: for every η > 0 there is R such that
eventually every window of radius 2 at distance at least R from all centres has original energy below η; and (5) for
each level, Z_i and v_i are the concentration set and the complex map of the filled strip of one selected profile of
the general extraction (GraphCoefficients.ActualStageSelectedProfile) of the same subsequence and centres: that
filled strip is an actual finite-energy strip of P(s) between two chords of P(s), defined on the whole closed strip;
Z_i is nonempty or that strip is nonstationary; every point of Z_i eventually carries original energy at least χ on the
translated footprint of every disc around it; and on every compact subset of the closed strip minus Z_i the original
energy of the translated strips converges to that of the filled strip."

Replace the assumptions by:

"Finite graph G with incidence enumeration φ; any member P of the class and any δ with StageWeight(P, δ). The
retained sections and their index are those of degree-energy-bound (family ordinary-stage-data, weight
mixed-regularity--selected-weight, section mixed-regularity--selected-physical-section); δ enters the proof only
through that energy bound. Stages s ≠ ∅ only, where the retained sections exist; the base stage has no retained
index. Only the required fixed-index sequences of P(s) are treated; no arbitrary-energy or recursive bubble-building
claim; the trine datum S is ordered-levels--selected-family. Not part of this action: the matching of the chords of
adjacent levels with each other and of the extreme levels with x and y; the bubbles at the points of Z_i (only their
energy ≥ χ is given); nonstationarity of a level whose Z_i is nonempty; the neck energy and the energy identity
(energy-equality, with no-neck); classes (class-stabilization); the identification of each level as a unary
configuration of a native geometry and the other clauses of the compactification."

If the coordinator prefers to keep the node at clauses (1)–(4) only, then clause (5) and every mention of retained
profiles must leave the statement; the consumer notes must not tell consumers to use profiles "of ordered-levels";
`orderedSelectedProfiles` must be described as a by-product. The current hybrid is not acceptable.

#### H2 — same record

- Delete the sentence "The same extraction, with the same level cost, holds at every stage, the base stage included,
  for every sequence of strips with fixed ends and bounded energy." (already absent from the H1 text).
- In the evidence, replace "memberOrderedLevels (same file) is the bounded-energy form at every stage." by "The proof
  goes through memberOrderedLevels (same file; not part of this statement): for every member one level cost χ > 0
  such that every sequence of strips with fixed ends and energy at most B, at every stage, the base stage included,
  has ordered principal levels with selected profiles and N·χ ≤ B."
- In the note, replace "; the bounded-energy form holds at every stage." by "; the proof also gives the
  bounded-energy form at every stage (memberOrderedLevels)."

#### M1 — `ordinary-low-dimensional-compactification` note

Replace the text after the common levels note by:

"For P(s), s ≠ ∅, this supplies the centres, the sets Z and the absence of concentration at every positive threshold
(so at the δ of equation-convergence), one subsequence and the order, and for the same witnesses the selected profile
p_i of each level: v_i is on the whole closed strip the complex map of an actual finite-energy strip of P(s) between
two chords of P(s) (the analytic removal of singularities of the level limit across Z_i, its finite energy and its
chords), Z_i is nonempty or that strip is nonstationary, and every point of Z_i carries energy at least χ. Use these
profiles and no re-extracted limit. Still owned here: the trine datum S (profiles from
ordered-levels--selected-family) and the base stage (no retained index; memberOrderedLevels gives the levels of any
bounded-energy sequence there); the matching of the chords of adjacent levels and with the ends of the sequence; the
bubbles at Z_i with their gauges and map clauses; nonstationarity of a level with Z_i ≠ ∅; energy and class
accounting; the identification of each level as the level map of a unary configuration of a native geometry
(pairData = P(s), stage branes) with C⁰ convergence of the level maps; and the node-collapse, domain, landing, side,
end, energy and class clauses and the validity of the building."

#### M2 — files, checks and evidence of `ordered-levels`

- Add to the files: `JainFirst/Floer/NativeStripSelectedProfiles.lean`,
  `JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean`.
- Add to the checks: (`JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean`,
  `vertexProduct_baseStage_nondegeneratePair`, "The selected local height datum with 0 < ε < π (fields of the
  member).").
- In the evidence, replace "base stage from the vertex product" by "base stage from the vertex product
  (vertexProduct_baseStage_nondegeneratePair, JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean, compiled
  with no node; used only because one level cost is taken over all stages)".

#### M3 — verification wording

Replace the verification text, and the evidence sentence "The general extraction modules were built by lake and have
no strict receipt; the axiom guards cover the whole closure.", by:

"Strict local Lean builds (leanq, warnings as errors) with receipts whose source and artifact hashes match, for the
six modules under JainFirst/Unconditional/OrderedLevels; enforced three-axiom guards in Audit.lean, Assembly.lean,
Nondegenerate.lean and NoConcentration.lean. The base modules of the general extraction
(NativeGraphSelectedBreakWeights, NativeStripSelectedProfiles and their imports) were compiled by lake and have no
strict receipt, so they were not checked with warnings as errors; the axiom guards show that no sorry and no axiom
beyond propext, Classical.choice and Quot.sound occurs in the dependency closure of the guarded theorems."

#### M4 — `strip-compactness--index-one-sequential-compactness`

Add the input `ordered-levels` and append:

"Update, 5 Dec (ordered levels): the extraction is ordered-levels (orderedSelectedProfiles with k = 1,
JainFirst/Unconditional/OrderedLevels/Main.lean): one subsequence, ordered centres and for each level a selected
profile of type GraphCoefficients.ActualStageSelectedProfile, the input type of
nativeStageSelectedProfile_smooth_complex_convergence (NativeStripC0SmoothStageProfiles.lean); concentration
exclusion (every Z_i = ∅), complete-end control and convergence in the original quotient topology remain with this
action."

#### M5 — `mixed-regularity--base-stage` (the target text occurs exactly once)

Replace "Not provable from the proved inputs today: it needs product nondegeneracy, a product end gap above δ" by:

"Not provable from the proved inputs today: product nondegeneracy at ∅ is compiled
(vertexProduct_baseStage_nondegeneratePair, JainFirst/Pairwise/OrdinaryStageBaseEndNondegenerate.lean; used by
ordered-levels through stageNondegenerate_base), but it needs a product end gap above δ"

#### Minor (L)

- **L1 — Interfaces.lean docstring (:37–40).** It is accurate for `OrderedPrincipalLevels`, but "owned by the
  consumers" is misleading for what the export supplies. At the next rebuild (this forces rebuilding all six modules;
  not needed before publishing) replace it by: "**Not stated by `OrderedPrincipalLevels`**: the export below
  supplies, for the same witnesses, the filled limit strip with its chords (removal of singularities of the level
  limit across `Z`, its finite energy), essentiality and the concentration masses. Owned by the consumers: the
  matching of the chords, the bubbles at `Z`, nonstationarity of a level with `Z ≠ ∅`, the neck energy and the energy
  identity (`energy-equality`, with `no-neck`), classes (`class-stabilization`), the unary configurations and all
  other building clauses (`ordinary-low-dimensional-compactification`)." Also stale:
  `OrdinaryStage/Interfaces.lean:237` ("does not exist yet") and `SelectedWeight/Interfaces.lean:182–183`.
- **L2.** An optional direct arrow `ordinary-stage-data` → `ordered-levels`.
- **L3.** In the evidence, replace "proved for every selected strip profile, so it also serves the trine profiles" by
  "stated for every Floer.V4.NativeSelectedStripProfile, the type of the trine profiles too (not instantiated for
  them here)".
- **L4.** Append to the `energy-equality` note: "The levels exhaust the sequence at unit scale: far from all centres
  every radius-2 window, the window of the hMass hypothesis of no-neck, has uniformly small energy."
- **L5.** Track the `uniform-right-inverse--proper-stage` architect plan in its own evidence copy file, not inside
  `ordered-levels-referee.md`, and adjust the lane row's "plan in `evidence/ordered-levels-referee.md`" to match.
- **L6.** `continuation-analysis--common-weight` also lists product nondegeneracy at ∅ as unmet. Correct it together
  with M5 if convenient.

---

### Applied by the coordinator (not part of the referee's report)

- H1 (the full statement with clause (5), and the assumptions), H2, M1, M2, M3, M4, M5, L3, L4: applied with the
  referee's wording in the record change.
- L1: the docstring of `OrderedLevels/Interfaces.lean` is corrected and the six modules are rebuilt strictly. The
  stale comments in `OrdinaryStage/Interfaces.lean` and `SelectedWeight/Interfaces.lean` are not touched (a
  documentation edit there forces a rebuild of every later module of the lane); the records carry the correction.
- L5: the right-inverse architect plan is tracked in its own file,
  `blueprint/evidence/uniform-right-inverse-retained-plan.md`.
- L2, L6: not done (optional).


---

## Survey: ordered-levels

Source: `research/agents/weight_actions/ordered/plan/PLAN.md`

## PLAN — blueprint action `ordered-levels` ("Order required ordinary principal levels")

Survey agent `ols`, 5 Dec 2026, against `origin/main` 653b645. Statement files:
`JainFirst/Unconditional/OrderedLevels/Interfaces.lean` (named Props, no proofs) and
`JainFirst/Unconditional/OrderedLevels/Assembly.lean` (compiled implication). Both pass `leanq.py build`
(strict); `Assembly.lean` carries four enforced three-axiom guards. Probes (check only, no artifact):
`ols_check.lean` (axioms of all base theorems used: pass), `ols_check2.lean` (base case of P1: pass).

### 0. Verdict

**Closable completely**, by one agent in one session (or two in parallel, then a short main/audit); about
200–350 new lines remain (P1 30–80, P2 100–150, P4 60–100). The whole analytic content of the standard level extraction (bubbling analysis with finite
concentration sets and removal of singularities, the energy gap of nonstationary strips, maximal separated
windows, the diagonal subsequence and the ordering of the centres) already exists, axiom-clean, as a general
theorem for an arbitrary strip datum on the literal graph-stage pair:

`JainFirst.Pairwise.GraphCoefficients.exists_actualStage_selected_strip_profiles`
(`JainFirst/Pairwise/NativeGraphSelectedBreakWeights.lean:70`), hypotheses only native nondegeneracy of the pair
(`NondegeneratePair … (chordFlow P 0)`) and `Finite` chords.

What is missing is glue: nondegeneracy of every stage of every member (P1), the passage from the profile's
compact-mass convergence to `WindowEnergySmall` at every threshold (P2), and the assembly with
`equation-convergence` and `degree-energy-bound` (P3, **done**: compiled in `Assembly.lean` as
`orderedPrincipalLevels_of_parts : StageNondegenerate G φ a F aL → ProfileNoConcentration G →
OrderedPrincipalLevels G φ a F aL`). No new analysis is needed and the route is the manuscript's
("bounded-energy compactness", `s2_flows_bridgeless_graphs.tex` 822–833, 1239–1247, 2833–2840, citing Oh93/Oh95).

### 1. What the action must deliver (records + consumers)

Record (`ordered-levels`): for each required principal level of the same `P` and stage: the centres; a finite
set `Z`; no energy concentration of the translated strips at the threshold of `P` outside `Z`; one common
subsequence for all levels; the order of the levels. "Every principal level required" needs an exhaustion
clause: without it `N = 0` satisfies everything.

* **Sequences.** `P : OrdinaryStageFamily G φ a F aL`, `δ` with `StageWeight G φ P δ` (the hypothesis shape of
  `degree-energy-bound`; supplied by the proved `mixed-regularity--selected-weight`), `k : ℤ`, a stage `s ≠ ∅`,
  chords `x y : mixedStageChord G (P.data s) s`, and `u : ℕ → Strip (P.data s) x y` with
  `(fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k` for all `m`. Index one and two are
  the required cases; the statement is made for every `k` (same proof). The base stage has no retained index
  (record of `degree-energy-bound`), so the action is for `s ≠ ∅`; the general form `MemberOrderedLevels` covers
  every stage for every bounded-energy sequence.
* **Principal level** (convergence interface `NativeInterface/V2/Boundary.lean`): a strip component at a unary
  main vertex, read through the level gauges, i.e. through the translations `(u m).longitudinalShift (c m)`
  (`levelWindow`), exactly the windows of `equation-convergence`. Its limit is `EquationPassage.PrincipalLimit`
  on `complexStrip \ Z`.
* **Full order**: `c j - c i → ∞` for `i < j` and eventually `StrictMono (fun i ↦ c i n)` (`LevelsOrdered`).
* **One simultaneous subsequence**: one `σ` for all levels, centres indexed along it.
* **Every level**: `LevelsExhaust` — far from all centres every window (`longitudinalWindowMass r 2`) has
  uniformly small mass; and each level is nonempty (`LevelCarries χ`, a fixed window of mass ≥ χ), with χ and a
  bound `B ≥ N χ` chosen before the stage, chords and sequence.
* **Threshold**: `NoConcentrationOff` gives `WindowEnergySmall δ` at *every* `δ > 0` (stronger than the record's
  "threshold of P"; the consumers take the δ of `principalEquationPassage`).
* **Not part of it** (records of the consumers): chord ends and matching, finite energy, removal of singularities
  and bubbles at `Z`, nonstationarity (compactification); neck energy / energy identity (`energy-equality` with
  `no-neck`); classes (`class-stabilization`).

Consumers: `energy-equality` (open, no Lean interface), `class-stabilization` (open, no interface),
`ordinary-low-dimensional-compactification` (open; its record says it takes from this action "the centres, the
sets Z and the absence of concentration at the threshold of equation-convergence, with the same δ").

### 2. The exact Lean statement (compiled Props, `Interfaces.lean`)

```lean
-- General (any strip datum A on L₀, L₁):
def levelWindow (u : ℕ → Strip A x y) (c : ℕ → ℝ) : ℕ → Strip A x y := fun n ↦ (u n).longitudinalShift (c n)
def LevelsOrdered {N} (c : Fin N → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧ ∀ᶠ n in atTop, StrictMono fun i ↦ c i n
def LevelsExhaust (u) {N} (c : Fin N → ℕ → ℝ) : Prop :=
  ∀ η > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ r, (∀ i, R ≤ |r - c i n|) → (u n).longitudinalWindowMass r 2 < η
def LevelCarries (χ) (u) (c : ℕ → ℝ) : Prop := ∃ R > 0, ∀ᶠ n in atTop, χ ≤ (u n).longitudinalWindowMass (c n) R
def NoConcentrationOff (w) (Z : Finset ℂ) : Prop := ↑Z ⊆ complexStrip ∧ ∀ δ > 0, WindowEnergySmall δ w Z
def PrincipalLevel A L₀ L₁ χ u c Z v : Prop :=
  LevelCarries χ u c ∧ NoConcentrationOff (levelWindow u c) Z ∧ PrincipalLimit A L₀ L₁ (levelWindow u c) Z v
def OrderedLevelsAlong A L₀ L₁ χ u σ {N} c Z v : Prop :=
  StrictMono σ ∧ LevelsOrdered c ∧ (∀ i, PrincipalLevel A L₀ L₁ χ (u ∘ σ) (c i) (Z i) (v i)) ∧ LevelsExhaust (u ∘ σ) c

-- Action `ordered-levels`:
def OrderedPrincipalLevels : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (k : ℤ),
    ∃ χ > 0, ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (Z : Fin N → Finset ℂ) (v : Fin N → ℂ → Dart E → UnitSphere),
        (N : ℝ) * χ ≤ B ∧ OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c Z v
```

Plus `OrderedSelectedProfiles` (same, with `p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ`,
`Z i = (p i).concentration`, `v i = (p i).strip.complexMap`: the consumer export, keeping the same selected
witnesses), `MemberOrderedLevels` (every stage including `∅`, every bounded-energy sequence) and the package Prop
`ProfileNoConcentration` (P2).

Hypothesis sources: `P` — the class of `ordinary-stage-data` (proved); `hw : StageWeight G φ P δ` — the hypothesis
shape of `degree-energy-bound` (`NativeSelectedStageEnergyBound.lean:69`), produced by
`mixed-regularity--selected-weight` (`SelectedWeightOrder`); the index hypothesis is the defining property of the
required fixed-index sequences (the fibre of `degree-energy-bound`). Nothing generic is assumed.

### 3. Map of the standard argument onto the code base

| Step | Status | Where |
|---|---|---|
| Energy bound of the required sequences | proved node | `nativeSelectedStage_fixedIndex_uniform_energy_bound` (`Pairwise/NativeSelectedStageEnergyBound.lean:69`) |
| Small-energy estimate → gradient bounds off `Z`, finite concentration set with quantum, removal of singularities, limit is a `Strip` | general lemma applies | `exists_hamiltonianStrip_concentration_subseq` (`HamiltonianStripConcentration.lean:46`), `exists_hamiltonianStrip_principal_level` (`NativeStripPrincipalLevel.lean:55`) |
| Positive energy of every nonstationary strip | general lemma applies (needs ND + finite chords) | `exists_hamiltonianStrip_analytic_energyGap` (`NativeStripAnalyticEnergyGap.lean:250`) |
| Persistent window ⇒ level with uniform cost χ | general lemma | `exists_nativeStrip_profile_of_positive_window` (`Floer/NativeStripPersistentProfile.lean:46`) |
| Finitely many levels (maximal separated windows, `N χ ≤ A`), exhaustion | general lemma | `exists_maximal_longitudinalWindows` (`NativeStripSeparatedWindows.lean:112`) |
| Diagonal common subsequence | general lemma (private) | `exists_shared_finite_subsequence`, `NativeSelectedStripProfile.subsequence` (`Floer/NativeStripSelectedProfiles.lean`) |
| Order of the centres | general lemma | `exists_ordered_separated_longitudinal_centers` (`NativeStripOrderedWindows.lean:20`) |
| All of the above on the literal stage pair, any datum | general lemma | `exists_actualStage_selected_strip_profiles` (`Pairwise/NativeGraphSelectedBreakWeights.lean:70`) |
| ND of `P.data s`, height stages | one-line transfer | `mixedStageCompatibleCore_nondegenerate` + `genericHeightAxes_nondegenerate` (used so in `OrdinaryStagePreglue.lean:82`) |
| ND of `P.data ∅` (base) | lemma exists, artifact not built | `vertexProduct_baseStage_nondegeneratePair` (`Pairwise/OrdinaryStageBaseEndNondegenerate.lean:134`) |
| ND / emptiness of the final disjoint stage | lemma exists | `isEmpty_chords_final`; ND via `HamiltonianFlow.eq_id_of_zero` (vacuous transversality) |
| Finite chords | proved node | `OrdinaryStage.chordFiniteness` |
| `WindowEnergySmall` off `Z` at every δ | **missing** (P2) | from `compact_mass` + integrability of the limit density |
| Equation, smoothness, jets of each level | proved node | `principalEquationPassage` (a), applied to the profile's `convergence` |
| Analogues | history | `Native/BlockC2Limit.lean` (fixed block), trine `exists_prescribedHeight_selected_strip_profiles` (node `ordered-levels--selected-family`), cross-block `Confined` copies |

**Hardest missing piece:** P2, the window lemma (measure theory: shrinking closed balls, `tendsto_setIntegral_of_antitone`, `Strip.longitudinalShift_mass`, monotonicity of nonnegative set integrals). About 100–150 lines; no analysis.

### 4. Packages

| Pkg | Statement (Prop, `Interfaces.lean` / existing) | Inputs | Size | Parallel |
|---|---|---|---|---|
| P1 | `OrdinaryStage.StageNondegenerate G φ a F aL` (existing Prop, `OrdinaryStage/Interfaces.lean:238`) | base (**compiled in probe 2**): `rw [P.base]; exact vertexProduct_baseStage_nondegeneratePair G φ (F.data aL) ε (F.height aL) P.local_pos P.local_lt_pi`; height: `mixedStageCompatibleCore_nondegenerate G φ a (P.height s hs) s (genericHeightAxes_nondegenerate G φ P.axes_generic s)`; final disjoint: `graphLagrangianObligation`, `nativeStageParam_isLagrangianEmbedding`, `hamiltonianFlow_chordFlow`, `HamiltonianFlow.eq_id_of_zero` with `P.final_zero`, `edgeStage_univ`, disjointness | 30–80 lines | yes (with P2) |
| P2 | `ProfileNoConcentration G` (better: prove the general lemma for every `Floer.V4.NativeSelectedStripProfile` and specialize; the general form also serves the trine profiles of `ordered-levels--selected-family`) | profile fields `concentration_subset`, `compact_mass`; `Strip.integrable_complexDensity`, `complexDensity_nonneg`, `Strip.longitudinalShift_mass`, `isClosed_complexStrip` | 100–150 lines | yes (with P1) |
| P3 | `memberOrderedLevels_of_parts`, `orderedSelectedProfiles_of_member`, `orderedPrincipalLevels_of_parts` | P1, P2 (as hypotheses), `exists_actualStage_selected_strip_profiles`, `chordFiniteness`, `principalEquationPassage`, `nativeSelectedStage_fixedIndex_uniform_energy_bound` | **done**, compiled (`Assembly.lean`, 127 lines) | — |
| P4 | `Main.lean`: `orderedPrincipalLevels : OrderedPrincipalLevels G φ a F aL` and `orderedSelectedProfiles`, `memberOrderedLevels` with no hypothesis; `Audit.lean`: three-axiom guard per public theorem, hypothesis-free `example`s | P1–P3 | 60–100 lines | last |

Templates: `JainFirst/Unconditional/EquationPassage/{Main,Audit}.lean`; for P1 the case split of
`OrdinaryStage.chordFiniteness` (`ChordFiniteness.lean:100`); for P2 the mass manipulations in
`Floer/NativeStripPersistentProfile.lean` (lines 90–140).

Build order (one Lean process at a time): P1 and P2 (any order; the base-stage module artifact is now built),
then `Main.lean`, `Audit.lean`. P4 should add the non-vacuity example a referee will ask for: for a nonstationary
constant sequence the empty level family violates `LevelsExhaust` (positive window mass), so `N ≥ 1`.

Suggested file names: `OrderedLevels/StageNondegenerate.lean` (P1), `OrderedLevels/Window.lean` (P2, with the
general `Floer.V4.NativeSelectedStripProfile` lemma first and `profileNoConcentration` as its instance),
`OrderedLevels/Main.lean`, `OrderedLevels/Audit.lean`. One agent can do P1+P2+P4 in one session; with two agents,
P1 ‖ P2, then P4.

### 5. Risks

1. **Base artifacts built outside leanq.** The profile stack (`NativeGraphSelectedBreakWeights` and its imports)
   was built by lake on 3 Dec; its own audit module has no artifact. Probe 1 checks the three-axiom result of
   `exists_actualStage_selected_strip_profiles` directly (pass). If a dependency source changes later, the final
   audit should re-check.
2. **Base-stage ND** — resolved: `OrdinaryStageBaseEndNondegenerate` built (build_missing, its inline guards
   pass) and probe 2 compiles the base case of P1. Fallback no longer needed.
3. **Definitional match of the two ND shapes** (`(graphBranes G φ .vertex).model`/`.embedding` vs
   `Iᵥ`/`vertexBraneParam`, `(nativeStageBrane s).model` vs `nativeStageModel s`): fails without
   `import all JainFirst.NativeInterface.V2.Application` (`graphBranes` is not exposed; probe 1); with it the match
   is `rfl` (as `graphBranes_vertex_record`, `Pairwise/NativeGraphClosedArea.lean:47`). `Assembly.lean` has the import.
4. **Instances.** Any file that states the retained index needs `Fact ((1 : ℝ≥0∞) ≤ 4)`; `Interfaces.lean` uses
   `attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst` (the constant of the
   energy-bound statement, so the index terms coincide) and `synthInstance.maxSize 512`.
5. **Witness retention.** The consumers (energy identity, bubbles, chord ends) need further fields of the same
   selected profiles; they must consume `OrderedSelectedProfiles` (or the theorem behind it), not re-extract.
6. **Scope.** Only `s ≠ ∅` in index form; any consumer needing base-stage fixed-index sequences has no energy
   bound there (record of `degree-energy-bound`).

### 6. Observations on the records and base modules

* The ownership split in the records is out of date with respect to the code base. The general extraction already
  produces, for every level on the same subsequence, a filled limit `Strip P input' output'` (removal of
  singularities at `Z` and the chord ends included), essentiality (`Z.Nonempty ∨ strip.Nonstationary`),
  concentration masses `≥ χ` at the points of `Z`, compact-mass convergence and straightened convergence. The
  records of `ordinary-low-dimensional-compactification` still list "removal of singularities at Z", "the chord
  ends" and "nonstationarity" as unmet obligations of that action; they are supplied, for the same witnesses, by
  `OrderedSelectedProfiles` (and two-level / finite bubble-free neck, energy and class conservation exist in
  `Floer/NativeStripSelected{Cuts,Necks,Break,Conservation}.lean`, `NativeStripFiniteSelectedConservation.lean`,
  `Pairwise/NativeGraphFiniteSelectedBreakWeights.lean`). No active node cites these general modules.
* `ordered-levels` lists `files: Boundary.lean, BlockC2Limit.lean`; the real supporting modules are those of
  section 3. Its `needs` omit stage nondegeneracy, which no node owns: `OrdinaryStage.StageNondegenerate` is an
  open named Prop without an owner. Its docstring (`OrdinaryStage/Interfaces.lean:236`) and
  `SelectedWeight/Interfaces.lean:181` say the base-stage product nondegeneracy "does not exist yet"; it exists
  (`vertexProduct_baseStage_nondegeneratePair`, commit ff9cec9), unbuilt.
* `strip-compactness--index-one-sequential-compactness` ("every energy-bounded index-one sequence for the same P has
  an original-topology convergent subsequence") needs `energy-equality` and `class-stabilization` but not
  `ordered-levels`, although it consumes exactly this extraction; it should list `ordered-levels`.
* The `equation-convergence` referee note L2 (two unrelated δ's) is moot here: `NoConcentrationOff` is stated for
  every δ > 0.
* `equation-convergence` and this action cover `P(s)` only; the compactification's assumptions include the local
  trine datum `S`, whose extraction is `ordered-levels--selected-family` (trine profiles) with no
  `WindowEnergySmall`/`PrincipalLimit` counterpart. Proving P2 for general `NativeSelectedStripProfile` gives
  the no-concentration half for `S` as well.
