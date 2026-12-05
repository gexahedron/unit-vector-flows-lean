# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: re-typing of the cylinder over the end family and member-end-gaps

Source: `research/agents/weight_actions/cylretyping/referee/REPORT.md`

## Referee `rtref` (5 Dec 2026): re-typing draft of consult 023 and `member-end-gaps`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own file is `research/agents/cyl_end_data/retyping/referee/rtref_Check.lean`.

**Verdict: ACCURATE WITH CHANGES.** Three changes are H, five are M and several are L. `member-end-gaps` can be
recorded **Formalized** now, but only in its ∀-form (exact record in the last section).

### Dry run and Lean check

**Dry run** (worktree at origin/main `843aa4c`, one commit after `e00c543`, which does not touch the blueprint).
Engine: 574 → 577 actions; 1253 → 1276 arrows (39 added, 16 removed). Statuses: Formalized 471 → 462, Open 93 →
105, Conditional 10. `build.py --freeze` and `build.py` both passed. No Formalized action has a non-Formalized
input. The arrow diff is identical to the drafter's `dryrun.log`. `atomic/history/cylindrical-retyping-before.json`
keeps the 29 old records and the pruned record.

**Check module** `rtref_Check.lean` (sha256 `c33c16b0…`): strict `leanq check --agent rtref` exited 0 with no
messages in 18.2 s. Ten enforced guards, each `[propext, Classical.choice, Quot.sound]`: the five public theorems
of `Gaps/Main.lean`, `retained_outgoing_tangent_isCompl` and `retained_incoming_tangent_isCompl`, and three check
theorems. Consequences with content: `rtref_joint_selector_transfers` (same witness: the weight and gaps of
`exists_joint_count_spectral_weight`, obtained once together with the baseline count windows, are realized by every
chord of every member of every end family over every collar); `rtref_member_smaller_weight` (every 0 < δ ≤ δ₀ is
admissible at every member chord); `rtref_member_chord_is_flow` (the member's realization is its own chord flow).
The Gaps receipts are current; builds strict; no sorry, axiom or native_decide.

### Q1. Faithfulness of the eight reopened actions and the constructor

**Statements.** End readback: matches `at_end_neighborhood` and `at_original_end`
(`NativeCylindricalAdmissibleReadback.lean:175`, `:217`), with the conclusion separated correctly. Lower readback:
matches `at_moving_lower` and `moving_lower_intertwines` (`:239`, `:254`). Joint Fredholm action
(`all-strip-fredholm`): the window comes after the families and before (p, b) and the strip, and there is no cap
inside; both correct. Window, complex structure, Hamiltonian, constant boundary interval, constant projection:
match audit §5 and keep one conclusion each. The seed statement and proof are kept and scoped. Constructor: meets
every requirement of the decision (the literal final frames of `Q.data p (endIndex edge s k)` in selected-edge
coordinates; one lower structure independent of both p and the index; prescribed upper slices; A(0, s) equal to
`actualSharedData`; one family F(p, s) for each baseline; no height selector).

**Inputs that are not the real prerequisites** (M3 and M1): the seed `hamiltonian_zero` (`:114`) uses only
`sameHamiltonian`; the seed `exterior_J` (`:121`) uses only `Family.exterior_readback` and `shared_projection_J`;
neither uses either readback. The generic diagonal theorems (`NativeCylindricalDiagonalActual.lean:130,149,161,191,265`)
take only the zero Hamiltonian and the exterior equation; they do not use the window rectangle. The seed Fredholm
windows (`FamilySections.lean:101–190`) use baseline finiteness, the zero Hamiltonian, chord cover, chord
protection and the transversality `retained_*_tangent_isCompl ... hEnd`; no spectral gap and no end readback.

### Q2. Cascade and arrows

**Removals confirmed:** `cylindrical-window--end-bounds`
(`NativeCylindricalAdmissibleWindowGeometry.lean:172–194` is generic in any datum with zero Hamiltonian; the file
imports only `TestConfiguration` and `NativeFloerConfinement`); `cylindrical-window--boundary-tails` (`:93`, `:103`
involve no strip datum); `actual-brane-attachment` (`lowerBrane` and `upperBrane`,
`CylindricalGraphBraneAttachment.lean:60–140`, take an arbitrary height datum).
`continuation-analysis--common-weight` correctly keeps the seed `whole-cylindrical-chords-finite`
(`CylindricalAllEnds.lean:183–290` applies `outgoingChords_finite` and `incomingChords_finite` to
`actualSharedData`).

**The 39 added and 16 removed arrows** are correct except:

- `whole-cylindrical-chords-finite → all-strip-fredholm` must **stay**: the joint engine
  (`CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`) needs one finite set of chord points covering every
  member, and that is the finiteness of the baseline A(0, s).
- `member-chords-finite → all-strip-fredholm` and `member-end-gaps → all-strip-fredholm` are not used.
- `member-end-gaps → stationary-regularity` is not used (no `EndSpectralRealization` anywhere in
  `CylindricalRegularity/`; its cap uses physical endpoint weights).
- `member-frozen-neighbourhoods → end-family-weight-cap` is not used (L1).
- `member-frozen-neighbourhoods → selected-comparison-endpoints` and
  `member-chord-protection → selected-comparison-endpoints`: the construction does not use them (L2).
- `end-perturbations → member-frozen-neighbourhoods` and `perturbation-end-readback → member-frozen-neighbourhoods`
  are not needed once K(s) is defined (H1).

**Scope sentences.** No other Formalized action about the seed is left without a scope sentence, except
`continuation-analysis--common-weight` and `--end-jets`, whose statements about K_b inherit the scope of
`continuation-data` (optional L6).

### Q3. The eleven ambiguities

1. Unbundling: the Hamiltonian goes to `cylindrical-window--hamiltonian` (yes); chord protection as its own action
   (yes, with the H1 fix); the end order as a proof step of the constant boundary interval (yes); the emptiness of
   the forbidden incoming carrier **needs its own action** — it is the zero block of the triangular order
   (manuscript `s2_flows_bridgeless_graphs.tex:1195–1210`), consumed by
   `cylindrical-comparison--identify-triangular-complex` (M4).
2. Constructor: accepted (no zero-Hamiltonian conjunct, "A(0, s) is the seed" kept, inputs from audit §6(a) plus
   `fixed-boundary-structures` and `end-escape-collar`).
3. Frozen neighbourhoods and chord protection: keep two actions only if K(s) is a defined set (H1).
4. `member-end-gaps` consumers: only `end-family-weight-cap`; not an input of the joint Fredholm action or of
   `stationary-regularity`; no direct arrow to `end-data-regularity` (the gaps reach it through the cap).
5. Cap moved out of the joint Fredholm statement: correct.
6. Transversality of the labels: needs its own Formalized action (H2).
7. The id `member-chords-finite`: accepted.
8. Inputs kept although unused: remove `admissible-perturbations → end-bounds` and
   `admissible-perturbations → boundary-tails` (L3); keep the inputs of `admissible-perturbations` and
   `literal-product-split` in this change, because their statements keep a seed clause (L5).
9. Seed finiteness citing a file of the pruned action: acceptable (the file defines `actualSharedData`).
10. Arrows added to `selected-comparison-endpoints`: keep the two readback arrows; move the frozen-set and
    chord-protection arrows (L2).
11. `endpoint-caps` moved to `member-chords-finite`: accept (its endpoints are A*_s).

### Q4. `member-end-gaps`

`MemberEndGaps` (`Gaps/Interfaces.lean:108`) is proved and correct as an existence statement, but it obtains its
weight anew from the seed theorem, while downstream retains a different weight (the joint selector's weight, and
later δ < δ₀). So the action's statement must be the ∀-form `MemberGapTransfer` (`Interfaces.lean:86`, proved by
`memberGapTransfer`, `Main.lean:118`); it is stronger and needs no end hypotheses. The proof is sound:
`EndSpectralRealization` (`Strips.lean:145–164`) reads the datum only through its chord flow and through its
tangent endomorphism at (t, g(t)), t ∈ [0, 1]; `member_tangentEndomorphism_eq_seed` (`Main.lean:94`) shows
chordFlow t 0 (g t) = g 0, in the interior of U by `EndCollar` (`CylindricalEndData/Interfaces.lean:148`); the
collar conjunct of `EndMembers` (`:209–211`) then applies.

### Required changes

**H1. Frozen neighbourhoods and chord protection must share one defined witness.** Replace the statement of
`member-frozen-neighbourhoods` with:

"For every stage s, let K(s) be the union of the closure of the free region of the buffered window and the set of
pairs (t, x) whose compact component x_c in selected-edge coordinates satisfies: (t, x_c) lies in the closure of
the set of (t′, y) at which, for some parameter p of the retained end family and some k ∈ {0, 1, 2}, the compact
end structure of A(p, s) at k (the final frame of Q.data p (endIndex edge s k) in selected-edge coordinates)
differs from that of A(0, s). K(s) is closed and fixed before the parameters. For every parameter p and every
Hilbert parameter b, the complex structure of the member F(p, s)(b) equals that of the seed cylinder A(0, s) at
every (t, x) outside K(s)."

- Inputs of `member-frozen-neighbourhoods`: [`aligned-reference-cylinder`]. Remove `end-perturbations` and
  `perturbation-end-readback`.
- Its route: "Family.frozen (NativeCylindricalAdmissibleFamily.lean:102); the edge-first datum is pointwise in the
  three compact end structures (NativeCylindricalEdgeFirstSplitData.lean:157, compactStructure
  NativeCylindricalSplitCompact.lean:55)."
- In `member-chord-protection`, replace "the closed set K(s) of member-frozen-neighbourhoods" with "the set K(s)
  defined in member-frozen-neighbourhoods". Its inputs stay as drafted.

**H2. New Formalized action `cylindrical-test-curves--label-transversality`.**

- Title: "The cylinder labels meet transversally at every chord point".
- Statement: "At every height a at which every end index has nondegenerate chord endpoints (in particular the
  retained height) and for every stage s, the literal lower embedding of the outgoing test profile and the upper
  embedding of s (completed trace × remaining stage) have complementary tangent images at every pair of points with
  the same image; at the proper stages (edge ∉ s) the same holds for the incoming profile."
- Assumptions: "The lower embedding is built from the common height flow only (movedLowerParam_reference_eq, :211),
  so the labels and their intersection points are the same for every A(p, s) and every member; no selector is
  invoked."
- Evidence: "retained_outgoing_tangent_isCompl, retained_incoming_tangent_isCompl
  (JainFirst/Pairwise/CylindricalGraphFredholmTransversality.lean:243, :264), via
  retained_compactEnd_tangent_isCompl (:223) and selected_crossing_tangent_isCompl (:55); previously a step of the
  seed all-strip-fredholm proof (FamilySections.lean:127, :187) and bundled in the old constructor; axiom guards in
  rtref_Check.lean."
- Inputs: `cylindrical-test-curves--end-nondegeneracy`, `--actual-brane-attachment`, `--full-incidence`. Status:
  Formalized.
- Add arrows from it to `all-strip-fredholm`, `cross-regularity` and `stationary-regularity`. In the assumptions of
  `cross-regularity` and `stationary-regularity`, replace "concerns only the labels and the chord points, which are
  the same for every member (in the seed proof of cylindrical-test-curves--all-strip-fredholm it is derived from
  the compact endpoint transversality)" with "is cylindrical-test-curves--label-transversality (the same labels for
  every member)".

**H3. Two Formalized scope sentences misidentify Q(0)** (Q(0) is the height datum, not the reference paths).

- `aligned-reference-family`: replace the appended sentence with " These reference paths define the seed of the
  end family: its member at parameter 0 is the height datum over them, Q.data 0 i = sphereHeightStripData (ref i)
  a."
- `common-lower-structure`: replace the inserted text with "— the seed end data P(a, i) = sphereHeightStripData
  (ref i) a, the members of the end family at parameter 0 —".

**M1. Inputs of the joint Fredholm action (`all-strip-fredholm`).** Do **not** remove
`whole-cylindrical-chords-finite`. Do not add `member-chords-finite` or `member-end-gaps`. Also remove
`perturbation-end-readback`. Final inputs: `actual-brane-attachment`, `admissible-perturbations`,
`aligned-reference-cylinder`, `whole-cylindrical-chords-finite`, `member-frozen-neighbourhoods`,
`member-chord-protection`, `cylindrical-window--hamiltonian`, `label-transversality`. In the assumptions, replace
"the member chord carriers of …member-chords-finite and the end gaps of …member-end-gaps" with "the finite chord
carriers of the baseline A(0, s) (whole-cylindrical-chords-finite; every member has the same chord paths,
chordEquivOfHamiltonian) and the label transversality (label-transversality); no end spectral gap enters the
windows".

**M2. Inputs of the two regularity actions.** `stationary-regularity`: do not add `member-end-gaps`; delete from
its assumptions "and the end gaps of the members (…member-end-gaps)", and delete the `member-end-gaps` clause from
its appended evidence. `cross-regularity`: add the transversality arrow (H2).

**M3. Inputs of the reopened actions.** Remove `perturbation-end-readback` and `perturbation-lower-readback` from
both `cylindrical-window--complex-structure` and `cylindrical-window--hamiltonian`.
`end-blocks--constant-boundary-interval`: remove `cylindrical-window`; add `cylindrical-window--hamiltonian` and
`cylindrical-window--complex-structure`. `end-blocks--constant-projection`: add `cylindrical-window--hamiltonian`
and `cylindrical-window--complex-structure`.

**M4. New Open action `end-blocks--triangular-order`.**

- Title: "No incoming strip in the forbidden direction".
- Statement: "For every parameter p of the retained end family, every proper stage s (edge ∉ s) and every Hilbert
  parameter b, the member F(p, s)(b) has no incoming strip whose negative end is a chord over the torus crossing
  and whose positive end is a chord over the antidiagonal crossing."
- Inputs: `cylindrical-window--hamiltonian`, `cylindrical-window--complex-structure`,
  `cylindrical-test-curves--unique-crossings`. Consumer: `cylindrical-comparison--identify-triangular-complex`.
- Evidence: "generic incoming_torus_to_antidiagonal_empty (NativeCylindricalDiagonalActual.lean:191;
  incoming_end_order :130, incoming_crossing_order NativeCylindricalTestConfiguration.lean:136); proved over the
  seed only: incoming_forbidden_empty (NativeCylindricalAdmissibleEndGeometry.lean:86); manuscript :1195–1210."
- In the assumptions of `end-blocks--constant-projection`, point the forbidden-carrier clause at this action.

**M5.** Replace the draft's Open `member-end-gaps` with the Formalized record below.

**L items.**

- L1: remove `member-frozen-neighbourhoods → end-family-weight-cap` and its evidence clause.
- L2: move the `member-frozen-neighbourhoods` and `member-chord-protection` arrows from
  `selected-comparison-endpoints` to `continuation-analysis--sections`, together with the identification sentence.
  Confirm the target with the continuation lane.
- L3: remove `admissible-perturbations` → `cylindrical-window--end-bounds` and →
  `cylindrical-window--boundary-tails`.
- L4 (wording): `actual-brane-attachment`: "Identify the boundary labels of every cylindrical datum A(p, s) (built
  from the common height flow and the trace; no end path enters) with …". In `seed()`: "not for the members
  F(p, s)(b) with p ≠ 0". `common-spectral-weight`: "not its members Q(p), p ≠ 0". Seed finiteness: "(with its
  finite compact end carriers; endpoint nondegeneracy is not used)". Title of `cylindrical-window--hamiltonian`:
  "Every cylindrical member has zero Hamiltonian". Cite `Interfaces.lean:209–211`, not `:204`.
  `stationary-regularity`: its cap should be stated uniform in p, as its own assumptions say; then add the
  frozen-set and chord-protection arrows to it.
- L5: later, drop the seed clauses and the unused inputs of `admissible-perturbations` and
  `literal-product-split`.
- L6: optional scope phrase for `continuation-analysis--common-weight`.

**Totals after H and M:** 579 actions (464 Formalized, 105 Open, 10 Conditional) and 1280 arrows.

### Record for `cylindrical-test-curves--member-end-gaps` (Formalized)

- **Title:** Realize the seed end gaps for every end member.
- **Statement:** "For every height a, every closed collar U of the end chord starts and every end family Q over U
  with the member properties of cylindrical-test-curves--end-perturbations (in particular the retained a, U, Q),
  and for every weight δ₀ and gaps on the seed end chords such that δ₀ is admissible for each gap and each gap is
  realized by EndSpectralRealization of the seed P(a, i) between the vertex brane and the end brane of i (the
  conclusion shape of cylindrical-test-curves--common-spectral-weight; in particular its retained δ₀ and gaps): for
  every parameter p, every end index i and every chord g of the member Q(p) at i, δ₀ is admissible for the seed gap
  of the chord with the same path, and that gap is realized by EndSpectralRealization of Q(p) at g with the same
  two branes."
- **Assumptions:** "The retained a, U, Q, δ₀ and gaps are obtained once and passed unchanged. Consumers apply this
  ∀-form to them and never to a re-selected weight (boundary-escape referee). No nondegeneracy, finiteness or
  regularity is assumed beyond EndCollar and EndMembers; no height selector. Member and seed chords with the same
  path correspond by chordEquivOfHamiltonian. Every 0 < δ ≤ δ₀ is admissible as well."
- **Evidence:** "memberGapTransfer : MemberGapTransfer
  (JainFirst/Unconditional/CylindricalEndData/Gaps/Main.lean:118; Interfaces.lean:86), with no hypothesis, via
  endSpectralRealization_of_hamiltonian_eq (Main.lean:56) and member_tangentEndomorphism_eq_seed (Main.lean:94;
  EndCollar, the collar conjunct of EndMembers, CylindricalEndData/Interfaces.lean:209–211). Corollaries
  memberEndGaps (Main.lean:128) and memberEndGaps_uniform (:138) obtain a weight anew and are not the source of the
  retained weight. Audit.lean: five guards; content at the manuscript structures; non-vacuity. Strict leanq builds
  with current receipts (agent meg). Referee rtref, rtref_Check.lean (strict check exit 0, ten guards,
  joint-selector same-witness check)."
- **Inputs:** `cylindrical-test-curves--common-spectral-weight`, `cylindrical-test-curves--end-perturbations`.
  **Consumer:** `cylindrical-test-curves--end-family-weight-cap`. **Status:** Formalized.
- **Files:** `Gaps/Interfaces.lean`, `Gaps/Main.lean`, `Gaps/Audit.lean`,
  `NativeCylindricalRetainedSpectralWeight.lean`, `NativeInterface/V2/Strips.lean`,
  `CylindricalEndData/Interfaces.lean`, `CylindricalEndData/FirstLemmas.lean`.
- **Theorems:** `memberGapTransfer`, `memberEndGaps`, `memberEndGaps_uniform`.


---

## Draft plan

Source: `research/agents/weight_actions/cylretyping/draft-PLAN.md`

## rtd: draft of the blueprint change for consult 023 (re-typing the cylinder over the end family)

State of origin/main used: `e00c543` (574 actions, 1253 arrows: 471 Formalized, 93 Open, 10 Conditional).
Brief: `research/agents/cyl_end_data/BRIEF_RETYPING_EDITS.md` with the addendum and the coordinator's simplified
cascade rule (5 Dec): a Formalized action with a reopened input is reopened if its proof uses that input's
conclusion, otherwise the arrow goes and one evidence sentence says what it uses; a pruned input's arrow goes.

Draft module: `edits_cylretyping.py` (this folder). Dry-run log: `dryrun.log` (this folder).

### Steps

1. Read the decision, the audit (`AUDIT.md`, `audit.json`), the engine and the examples. Done.
2. Cascade from the eight reopened actions and the pruned one on origin/main. Done:
   * Formalized consumers of the reopened actions outside the eight: `cylindrical-window--end-bounds`,
     `cylindrical-window--boundary-tails` (both take the two perturbation readbacks). Neither proof uses them
     (`NativeCylindricalAdmissibleWindowGeometry.lean:172,183,194` generic for any zero-H datum; `:93,:103`
     boundary tracks only, no datum): arrows removed, both stay Formalized.
   * Formalized consumer of the pruned `actual-ambient-extension`: `actual-brane-attachment` (`lowerBrane`
     takes an arbitrary height datum, `CylindricalGraphBraneAttachment.lean:60,67`; `upperBrane` the trace, `:101,
     :118`): arrow removed.
   * `continuation-analysis--common-weight` (Formalized) keeps the seed `whole-cylindrical-chords-finite`: its cap
     is typed to the seed baseline (`ContinuationWeight/CylindricalAllEnds.lean:184`, `exists_cylindricalEdgeEnds_cap`
     over `actualSharedData`), and its statement is about `K_b` of `continuation-data` item (3) (seed baseline).
   * No other Formalized action is reachable from a reopened or pruned action after the draft.
3. Draft the module (NEW: four Open actions; EDITS: 8 reopened, constructor, B, ten scope sentences,
   selected-comparison-endpoints, cascade, consumers moved; PRUNE: actual-ambient-extension). Done.
4. Dry run in a throwaway worktree (engine, `build.py --freeze`, `build.py`), then remove the worktree. Done:
   577 actions, 1276 arrows (39 added, 16 removed): 462 Formalized, 105 Open, 10 Conditional; both builds passed;
   no Formalized action has a non-Formalized input. Log: `dryrun.log`. Nothing applied, committed or pushed.

### Choices (listed for the referee in the final report)

* member finiteness id `cylindrical-test-curves--member-chords-finite`.
* chord protection as its own Open action `cylindrical-test-curves--member-chord-protection` about the frozen set
  K(s) of `member-frozen-neighbourhoods` (same witness), not a conjunct of that action or of the end readback.
* Joint Fredholm action: windows only; the combined cap is `end-family-weight-cap` (decision).
* The re-typed statements keep the single conclusion of each seed statement; the audit's extra conjuncts
  (Hamiltonian, chord protection, end order, forbidden carrier) are not added.
