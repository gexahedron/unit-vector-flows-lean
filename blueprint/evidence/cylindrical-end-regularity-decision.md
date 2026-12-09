# Design decision for the selection of the regular end tuple (consult 022)

Tracked copies of the decision, its request and the survey cited by the blueprint records of the Claude lane (the `research/` folder is not tracked). Sources are named above each document.


---

## Decision: consult 022, reply of GPT Astra 6

Source: `research/agents/weight_actions/cylregularity/consult-022-reply.md`

**Decision: take way 2. Fix the manuscript’s boundary structures now:**
\[
J_{\mathrm{ref}}=J_0,\qquad
\mathrm{upper}(s,\mathrm{false})=J_0,\qquad
\mathrm{upper}(s,\mathrm{true})=\Phi_*J_0,
\]
where \(\Phi\) is the **actual retained** `nativeTraceEdgeEndMap`. Generalize the cylinder to the selected end paths with these boundary values. Preserve general construction lemmas, but do not undertake arbitrary-boundary regularity as an active obligation.

This specialization is required **for the manuscript’s proof**. Its [fixed-boundary convention](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:740) identifies boundary bubbles with the regular disc moduli defining \(m_0\); the cone proof uses those potentials for its end complexes. Arbitrary compatible boundary structures would require additional disc-regularity and comparison arguments. General strip transversality alone supplies neither. Specializing therefore implements the prescribed mathematics; code reuse is a consequence.

The remaining selection follows the relative perturbation argument of [FHS, Theorem 5.1 and Remark 5.2](https://people.math.ethz.ch/~salamon/PREPRINTS/trans.pdf#page=16), with the strip-boundary adaptations proved explicitly. It also supplies the regular restricted end complexes required by [Biran–Cornea, Lemma 4.4.1](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf#page=18).

The false-end adapter is sound **at the package level**. Prove the seed equality with `mixedStageRoundData a` using `cayleyPath_self`, then derive zero base coefficient from `base_eq` and Cayley injectivity. Derive `GenericHeightAxes` from the same retained `hEnd`. Adapt each literal family `fun p ↦ Q.data p (s,false)`: replace global `coverage` by support inclusion at active visits, obtained from `cutoff_active` and `cutoff_support`.

Reuse `jointCentersExist`, `residualRegular` and their analytic dependencies. **Do not reuse the selected member of `mixed-regularity` or `residualRegularMember`.** Select anew inside this `Q`, at this common height and retained weight. A finite intersection of per-index residual sets gives one common \(p^*\); joint density in a product of independently variable end data is unnecessary.

Extend the analytic stage statements to **every stage**, including `∅`. Do not redefine `OrdinaryStageFamily`’s protected base branch: its local-product datum is different. Also include the full stage: its ordinary zero-Hamiltonian “no chords” argument does not apply to the cylindrical height equation.

For image ends, prove regularity directly for
`nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s)`.
The seed remains time dependent near its chords. Establish its frozen-end decay, weighted Fredholm charts, universal surjectivity and residual selection. The uniform requirement is a parameter-independent admissible decay rate; constants and chart windows may depend on the strip. Transporting only the upper brane cannot reduce this to the existing stage theorem, because transporting the pair also moves the vertex brane.

For the blueprint, use prefix `cylindrical-test-curves--` throughout:

- **`end-perturbations`: retain the compiled `EndPerturbations` as the closing statement.** For every retained `a`, its `hEnd`, `hFinite`, and every `U` satisfying `EndCollar`, construct one `Q : EndFamily … a U` satisfying `EndMembers`. Use its manuscript-specialized instance; retain the stronger generic theorem. Mandatory freezing is outside interior time and on the moving collar, with `Q.data 0` equal to the seed. Do not add a positive-width frozen time band. Interpret density per index. Construction for arbitrary collars—including `univ`—does not assert regularity. This node can close on accepted installation evidence independently of the analytic work.

- **`end-data-regularity`: replace the seed-based predicate by `EndDataRegular Q p δ`.** It must assert `ActualStripStateRegular` for every nonstationary strip at each used index. Precisely, the used indices are the image of `endIndex`: all false indices and true indices containing `edge`. Keeping the larger tuple is harmless; regularizing unused true indices is unnecessary. First fix a common collar inside a proved escape neighbourhood, then construct and retain `Q` and `F`. For every such `Q` with `EndMembers`, prove
  \[
  0<\delta<\beta\ \Longrightarrow\
  \forall^{\mathrm{res}}p,\ \mathrm{EndDataRegular}(Q,p,\delta),
  \]
  where \(\beta\) is supplied before selection by `end-family-weight-cap`. Put every required decay, Fredholm, spectral, planar and continuation bound into that cap. Select \(p^*\) at the retained \(\delta\); do not infer regularity over a weight interval for that witness.

- **`aligned-reference-cylinder`: construct `F(p,s)` from the literal final-frame data of `Q.data p (endIndex edge s k)`.** Its lower slice is the height-flow pushforward of \(J_0\), independent of both `p` and the end index; its upper boundary is prescribed. Prove this using `finalFrame_freezeSmooth_zero_eq`, not merely equality between indices at one parameter. Remove the current bundle of counts, finiteness and Fredholm conclusions from this constructor node. Retype their separate actions to the same constructed families, retaining honest statuses.

- **Add atomic actions** for prescribed-boundary compatibility, a collar ensuring escape, false-end residual regularity and image-end residual regularity. The compatibility action proves compatibility of the explicitly defined upper family for the actual \(\Phi\); it introduces no new choice of structure. The two residual actions feed the single tuple-selection action. Do not hide the image obligation in a “remaining” clause. Specialize the assumptions of the other listed regularity nodes and preserve their identical witnesses and existing class decomposition.

The next agents should work in this order:

1. Bundle `nativeTraceEdgeEndHomeomorph` as the actual smooth diffeomorphism, proving smoothness of its explicit inverse. Start from `nativeTraceEdgeEndHomeomorphInv`, the Hamiltonian flows and `nativeTraceEdgeEndMap_mpullback`; then use `roundDiscHamiltonianPushACS` and prove compatibility. Establish false-seed equality.
2. Use the now-present `endPerturbations` and `smallCollars`. Prove common escape using `exists_chordFlow_endDarbouxChart` and the manuscript’s local-exactness argument, then obtain visits from `exists_chordFlowStraightened_freeRegularRegion`. Establish image-end decay and spectral transfer along `chordEquivOfHamiltonian`.
3. Build the parametric cylinder and common cap over `(p,b)`. Develop image joint sections with `SpatialStripTube.spatialRelativeSection`, universal surjectivity with `surjective_stripWeightedUniversal_of_hilbertWindow`, and residual regularity with `exists_actualStripStateRegular_badNeighborhood` and `residual_nativeRelative_good_of_local`.
4. Retain \(\delta\), select \(p^*\), then complete diagonal transfer, stationary and cross regularity before selecting \(b_s^*\).

Do not replace retained families, change heights, shrink retained weights without proof, infer derivative surjectivity from carrier homeomorphisms, or identify generic selections with parameter zero.

Read-only review completed; no edits or builds.


---

## Request of consult 022

Source: `research/agents/weight_actions/cylregularity/consult-022-request.md`

## Consult 022 (5 Dec 2026, 18:00 CET): decide how the regular end tuple is selected (follow-up of consult 021)

You are consulted to DECIDE a design question of a Lean 4 formalization (Floer-theoretic proof of Jain's first
unit-vector-flow conjecture). The project owner delegated design decisions of this kind to you (consult 021 was the
first). You have read-only access to the repository in the working directory. Do not edit anything; do not build.
Give one decision with reasons, not a menu.

Standing rule of the project owner (binding): formalize the route of the manuscript and of the published
literature it cites; never choose a shortcut that adds mathematical uncertainty in order to reuse existing code.
Rework of existing Lean is acceptable when the manuscript route requires it. Blueprint node policy: `AGENTS.md`,
section "Blueprint nodes and pruning".

### Read

1. Your decision of consult 021 and what was recorded from it: `blueprint/evidence/cylindrical-regularity-decision.md`
   and the blueprint records with prefix `cylindrical-test-curves--` (`end-perturbations`, `aligned-reference-cylinder`,
   `end-family-weight-cap`, `end-data-regularity`, `diagonal-split-transfer`, `selection-conjugacy`,
   `cross-regularity`, `stationary-regularity`, `diagonal-regularity`, `all-strip-regularity`) in
   `blueprint/milestones.json`.
2. Today's survey of `end-perturbations`: `research/agents/cyl_end_data/survey/PLAN.md` (all of it; the decision
   asked of you is its section 5) with the compiled statements
   `JainFirst/Unconditional/CylindricalEndData/{Interfaces,FirstLemmas,Assembly}.lean` (`EndFamily`, `EndMembers`,
   `EndPerturbations`; the construction is proved in a draft and is being installed).
3. Manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`: lines 740–766 ("Fixed boundary
   structures": round product structure on products of triangle Lagrangians, equators and antidiagonals; `φ_*J_L`
   on a Hamiltonian image; `J_{s,0} = J_P`, `J_{s,1} = J_Q`; interior-time perturbations), 1154–1356 (`prop:cone`),
   2643–2758 (regularity).
4. The existing regularity machinery: `JainFirst/Unconditional/StageRegularity/` (`Interfaces.lean`, `Main/`;
   proved for the class `OrdinaryStageFamily`: round `J₀` at both boundary times, stage branes, stages `s ≠ ∅`), the
   manifold-generic lemmas the survey lists as reusable, and the end objects
   (`JainFirst/Pairwise/NativeCylindricalEndReferenceData.lean`, `NativeCylindricalOriginalEndSplitData.lean`,
   `NativeCylindricalEndsSimultaneousImage.lean`: the outgoing-image brane `nativeTraceEdgeEndMap ∘ nativeStageParam`).

### The question

The cylindrical Lean interfaces carry ARBITRARY compatible structures `Jref` (common lower slice) and
`upper : Finset E × Bool → J` (upper slice of each end). The manuscript fixes the boundary structures: round on the
vertex brane and on stage branes, `Φ_*J₀` on the Hamiltonian image. For the action
`cylindrical-test-curves--end-data-regularity` (select the regular end tuple `p*` in the family `Q(p)`), the survey
found two ways:

1. **General port**: prove the Sard–Smale selection for the end family with arbitrary `Jref`, `upper`, for all end
   indices at once, by porting the packages of `StageRegularity` (compatible core, joint centres, universal
   surjectivity, transversality, windows, residual) to base-coefficient families whose seed is frozen but not round
   near the chords, with an arbitrary compact Lagrangian upper brane. Estimate 3,000–5,000 lines; main risk:
   member-uniform end decay without round ends.
2. **Manuscript structures**: specialize the cylinder to the manuscript's fixed boundary structures
   (`Jref = J₀`, `upper (s, false) = J₀`, `upper (s, true) = Φ_*J₀`). Then the seeds of the false ends are the round
   height data, and the false indices can use the proved packages of `StageRegularity` through an adapter (base
   coefficient 0, `coverage` replaced by `cutoff_support`, `HeightStage` extended to `s = ∅`; 600–1,200 lines); the
   outgoing-image ends `(insert edge s, true)` still need the general treatment restricted to those pairs
   (1,500–3,000 lines: the upper brane is not a stage brane, the time-1 structure is not round, `Φ` moves the vertex
   brane). This changes the objects of the cylindrical interfaces (currently arbitrary `hRef`/`upper`) and has to be
   settled before `aligned-reference-cylinder` generalizes them.

### Decide

1. Way 1, way 2, or another way that is the manuscript's route: which one, and why it is the manuscript's route and
   not a shortcut. Is the specialization of `Jref`/`upper` to the manuscript's fixed boundary structures REQUIRED
   anyway somewhere in the proof (disc counts `m_0`, boundary bubbles, the end complexes), so that it should be made
   now at the level of the cylinder, or should the cylinder stay general and the end regularity be proved for
   arbitrary structures? Is the adapter for the false ends sound (same witnesses: is the selected regular member of
   `mixed-regularity` allowed to be reused, or must a new selection be made inside `Q(p)` at the common height, as
   consult 021 said)? What is the honest treatment of the outgoing-image ends, and of the end at the stage `∅`?
2. The consequences for the blueprint records: exact statement/assumption changes for `end-perturbations` (is the
   compiled `EndPerturbations` the right closing statement: all collars `U`, one parameter `p` for all indices,
   freezing only at `t ∉ (0, 1)` and on the moving collar?), for `end-data-regularity` (closing statement in terms
   of `EndFamily`, with the collar fixed inside the escape radius first), for `aligned-reference-cylinder`, and
   whether a new action is needed for the choice of the fixed boundary structures or for the image ends.
3. The order of work for the next agents (which statements to prove first, with starting declarations), and what
   must not be done.

Up to 1,200 words. Lead with the decision.


---

## Survey: cylindrical-test-curves--end-perturbations

Source: `research/agents/weight_actions/cylregularity/end-survey-PLAN.md`

## Plan: `cylindrical-test-curves--end-perturbations` (survey `eps`, 5 Dec 2026)

Route: consult 021, route A (`blueprint/evidence/cylindrical-regularity-decision.md`). Nothing here designs another
route or weakens the record statement.

### 0. Verdict

**Update (installed, 5 Dec ~17:55 CET):** the action is closed in the Lean tree: `Main.lean:45`
`endPerturbations` (no hypothesis), packages F (`Construction.lean:124`), M (`Members.lean:58`), K
(`Collars.lean:48`, plus `endCollar_univ`), consumer fits `Main.lean:51,65`; all strict builds passed; audit with
26 enforced three-axiom guards. The text below is the survey as delivered.

**Closable completely now.** The statement, the two first lemmas and the assembly are compiled (strict builds) in
`JainFirst/Unconditional/CylindricalEndData/`. Both construction packages (F: the family; M: the member properties)
are proved in a draft, `research/agents/cyl_end_data/survey/drafts/EndFamilyDraft.lean` (199 lines, `leanq check`
strict, exit 0), whose closing theorem `endPerturbations : EndPerturbations G φ edge hRef upper hUpper hR`
depends only on `[propext, Classical.choice, Quot.sound]`. The draft is outside the Lean tree only because this
survey was limited to statement/assembly/first-lemma files; installing it (split into `Construction.lean`,
`Members.lean`, `Main.lean` + audit) is mechanical. No hypothesis of the closing theorem is generic: it has none
besides the objects; the action's own binders `hEnd`, `hFinite` are discharged by a proved node (§2).

### 1. Collision check (done first)

* Remote `origin/main` has two commits after the local `36cbc9a` (`c0a26e8`, `20b1bc9`, 16:15–16:18 UTC): files
  `JainFirst/Analysis/{RegularRepresentedQuotient,SmoothShiftObservationGlobal}.lean`,
  `JainFirst/Pairwise/NativeSelectedStage{RegularQuotient,CrossMoments}.lean`: no overlap.
* `blueprint/coordination.md`: the row "Claude cylindrical regularity" (this lane) claims "the first lemmas of
  `cylindrical-test-curves--end-perturbations`"; no other lane claims the end family, `CylindricalEndData` or the
  final-frame lower alignment. Old Codex rows ("outgoing end-data lane", "cylindrical lane", 3 Dec) concern the
  Lagrangian/spectral packets and split data, which are only read here.
* Untracked files: nothing under `CylindricalEndData`. Concurrent: `CylindricalRegularity/{Cross,Conjugacy}`
  (agents `crx`/`scj`), read only.

### 2. The exact statements (compiled, `Interfaces.lean`)

Objects (variables): `G φ edge`, `hRef : σ.Compatible Jref`, `upper`, `hUpper`, `hR : 0 < R`, `[Fact (R < 1/8)]`
— the binders of `CylindricalRegularity/Interfaces.lean:129–137`. Seed of index `i`:
`P a i = originalHeightData hRef upper hUpper a i` (`NativeCylindricalOriginalEndSplitData.lean:205`).

* `EndChord A i` (`:143`): chords of `A` from the vertex brane to `range (nativeTraceEndStageParam … edge i)`.
* `EndCollar a U` (`:148`): `IsClosed U ∧ ∀ i (g : EndChord (P a i) i), g.val chordStart ∈ interior U`.
* `endFreeRegion a U` (`:153`) `= chordFlowFreeTarget (P a (∅, false)) U` (interior times, outside the moving
  collar; the flow of every index is the same, `chordFlow_eq_of_hamiltonian`).
* `structure EndFamily hRef upper hUpper a U` (`:161`): fields `baseCoefficient i q`, `support i`, `cutoff i`,
  `radius i`, `data : HilbertParameters → Finset E × Bool → StripData σ`, `base_valid` (Cayley ball about `Jref`),
  `base_eq` (seed `= compatibleCayleyFormula Jref C₀`), `cutoff_smooth`, `cutoff_range`,
  `cutoff_active : cutoff i (t, incl x) ≠ 0 ↔ (t, x) ∈ endFreeRegion a U`, `cutoff_support`, `radius_pos`,
  `sameHamiltonian`, `jointSmooth` (per index), `coefficient` (member `= compatibleCayleyFormula Jref (C₀ +
  nativeRelativeHilbertCoefficient σ Jref incl normalize (support i) (cutoff i) (univBall 0 (radius i) p))`),
  `frozen : p = 0 ∨ q ∉ endFreeRegion → member = seed` (as tangent endomorphisms at `q`).
* `EndMembers … Q` (`:204`): for all `p i`: same Hamiltonian; `freezeSmooth 0 = Jref`; `freezeSmooth 1 = upper i`;
  chord germs (`chordFlow (P a i) q.1 0 q.2 ∈ U → member = seed at q`); `Q.data 0 i = P a i`;
  `NondegenerateChordEndpoints … (Q.data p i) (vertexBraneParam G φ) (nativeTraceEndStageParam … edge i)`;
  `Finite (EndChord (Q.data p i) i)`; for all `j`, the final-frame data of indices `i`, `j` have equal
  `freezeSmooth 0`.
* **`EndPerturbations`** (`:224`): `∀ a (hEnd : ∀ i, NondegenerateChordEndpoints … (P a i) …)
  (hFinite : ∀ i, Finite (EndChord (P a i) i)) U, EndCollar a U → ∃ Q : EndFamily a U, EndMembers … Q`.
* First lemmas: `HeightFinalFrameCommonLower` (`:93`, the consult's form verbatim), `ChordDataReferenceIndependent`
  (`:108`, flow, endpoint nondegeneracy for any parametrized branes, finiteness — for any two data with one
  Hamiltonian).

Hypothesis tracing (only proved nodes):

| binder | source |
| --- | --- |
| `hEnd`, `hFinite` at one `a` | `exists_nativeCylindricalEnds_aligned_references` (`NativeCylindricalEndsAlignedReferences.lean:50`), node `transverse-test-image--common-height-family` (proved); conjuncts = nodes `cylindrical-test-curves--end-nondegeneracy` (endpoint form) and `--compact-end-chords-finite` (proved); same `a` as `exists_selectedHeight_all_finite` (`NativeCylindricalGraphSelectedHeight.lean:138`). Compiled: `exists_height_endFamilies_of_endPerturbations` (`Assembly.lean:56`). |
| `hRef`, `upper`, `hUpper`, `R`, `edge` | fixed objects of the record ("the reference structure and the upper boundary structures"). |
| `U` with `EndCollar` | universally quantified (not a hypothesis on the data); `U = univ` and small collars exist (package K). |

Why a new structure and not an instance (decision with reasons from the consumers):

* `OrdinaryStageFamily`/`HeightStagePerturbation` (StageRegularity's input): round `J₀` at both boundary times,
  Cayley chart about the constant `J₀` with no base coefficient, the Hamiltonian of `mixedStageRoundData a`, chords of
  stage branes `edgeStage s` only. The end seeds have slices `Jref`, `upper i`, a time-dependent seed (Cayley path)
  and, for `i.2 = true`, the outgoing-image brane. Not expressible.
* `NativeCylindricalAdmissible.Family` (`NativeCylindricalAdmissibleFamily.lean:65`, Cross's input): exactly the
  right shape (base coefficient + relative Hilbert coefficient, cutoff active on a free region, frozen off it), but
  on the cobordism target `Target D`. `EndFamily` copies it field by field on the sphere product, so whatever
  manifold-generic engine Cross uses applies unchanged; the cobordism-frame engines do not (§5).
* `aligned-reference-cylinder` needs from a member only: a `StripData σ` per index with the height Hamiltonian,
  `freezeSmooth 0 = Jref`, `freezeSmooth 1 = upper i`, and equal final-frame lower slices (premise `hLower` of
  `NativeCylindricalEdgeFirst.data_at_lower`, `NativeCylindricalEdgeFirstSplitData.lean:242`, through
  `compactData_common_lower`, `NativeCylindricalOriginalEndSplitData.lean:169`). All are in `EndMembers`; fits
  `EndMembers.finalFrame_freeze_zero` and `EndMembers.finalFrame_zero` (`Assembly.lean:73, 83`; at `p = 0` the
  final-frame data are literally `originalFinalData`, so the cylinder over `Q(0)` is `actualSharedData`).
* `end-family-weight-cap` needs the spectral gaps of every member: `EndSpectralRealization`
  (`NativeInterface/V2/Strips.lean:145`) reads the structure only along chords, where every member equals the seed
  (chord germs): package S below.

"Frozen neighbourhood of the time boundary": only the slices `t ∉ (0, 1)` are frozen, as in the manuscript
(tex 757–766: fixed at the two boundary times, perturbations at interior times). A frozen open collar
`[0, τ] ∪ [1 − τ, 1]` would break the visit argument (a nonstationary strip may leave the chord collar only at
times near the boundary; `exists_chordFlowStraightened_freeRegularRegion` gives points anywhere in `(0, 1)`), and the
cylinder construction does not need it (it reads only the slice at `0`).

### 3. First lemmas (proved, `FirstLemmas.lean`, strict build passed)

* `chordFlow_eq_of_hamiltonian` (`:42`), `chordEquivOfHamiltonian` (`:49`, same paths),
  `nondegenerateChordEndpoints_iff_of_hamiltonian` (`:67`, the `chordEndpointPairs`/`chordEndpointDifference`
  argument of `NativeCylindricalEndsSimultaneousImage.lean:285–316`), `chordDataReferenceIndependent` (`:89`).
* `tangentEndomorphism_eq_of_freezeSmooth_eq`, `freezeSmooth_eq_of_tangentEndomorphism_eq` (`:96, :108`),
  `finalFrame_freezeSmooth_zero_eq` (`:120`: same Hamiltonian + same time-0 slice ⇒ same final-frame time-0 slice;
  from `nativeCylindricalFinalFrame_common_lower`, `NativeCylindricalEndReferenceData.lean:126`),
  `heightFinalFrameCommonLower` (`:131`, the consult's statement for arbitrary `refs` with `freezeSmooth 0 = Jref`).

### 4. Packages (statements in `Interfaces.lean`; assembly `endPerturbations_of_packages`, `Assembly.lean:46`)

| package | statement | status | size | start lemmas | risk |
| --- | --- | --- | --- | --- | --- |
| F `FamilyExists` (`Interfaces:237`) | every collar admits an `EndFamily` | proved in draft (`EndFamilyDraft.lean:81,126`) | ~90 lines | `exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion` (`CobordismFixedBoundaryHilbertFamilyOnFreeRegion.lean:42`) per index with base `P a i`; `isOpen_chordFlowFreeTarget` (`ChordFlowPhysicalFreeRegion.lean:63`); closure in `[0,1] × M`; sphere inclusion/normalization (`StationarySphereFrameNorm.lean:73`, `SpatialSphereNormalization.lean:78,85,90`), closed embedding by `Continuous.isClosedEmbedding`; centre rewritten by `nativeCylindricalEndReferenceData_freeze_zero` (`NativeCylindricalEndReferenceData.lean:84`); `choose` over the finite index set | none left |
| M `MembersOfFamily` (`Interfaces:243`) | every family satisfies `EndMembers` | proved in draft (`:158`) | ~45 lines | `frozen` at `t ∈ {0,1}` and on the moving collar; `…_freeze_zero/one` (`:84, :92`); first lemmas | none left |
| K `SmallCollars` (`Interfaces:255`) | every neighbourhood of the (finite) chord-start set contains a collar | open, for consumers | ~30 lines | finiteness `hFinite`; closed-ball union as in `exists_mixedStage_frozenCollars` (`StagePerturbation/Collars.lean:160`) or `IsCompact.exists_isClosed…` in a metric space | low |
| S spectral transfer (for `end-family-weight-cap`, not yet stated) | `EndSpectralRealization (Q.data p i) B₀ (nativeTraceEndStageBrane … i) (chordFlow …) g gap ↔` the same for the seed, along `chordEquivOfHamiltonian` | open | ~80 lines | chord germs of `EndMembers`; `EndSpectralRealization` (`Strips.lean:145`) reads `A.complexStructure` only on `(t, chord t)`, the chord stays the same path | low |

F and M are independent of each other (M is about an arbitrary family); K and S are independent of F/M.

### 5. Reuse analysis for `end-data-regularity`

Closing shape (consult 021): `∃ β > 0, ∀ δ ∈ (0, β), ∀ᶠ p in residual Λ, EndDataRegular(Q(p), a, δ)`, with
`EndDataRegular` re-typed from the seed `P a` (`CylindricalRegularity/Interfaces.lean:326`) to `Q.data p`.
One parameter `p` for all indices: the per-index residual sets intersect (finite index set). The collar must first be
chosen inside the escape radius (K + an escape lemma), *before* the cylinder is built over `Q(p)`.

Reusable as is (manifold-generic): `exists_actualStripStateRegular_badNeighborhood`
(`Native/StripAnalysis/RelativeNativeStateRegularity.lean:54`, conclusion `ActualStripStateRegular`, the
`EndDataRegular` shape), `exists_nativeRelative_badParameterNeighborhood`, `residual_nativeRelative_good_of_local`,
visits from escape (`exists_chordFlowStraightened_freeRegularRegion`, `ChordFlowRegularPoints.lean:93`;
`chordFlow_physical_freeRegion`, `ChordFlowPhysicalFreeRegion.lean:78`), end Darboux charts
(`exists_chordFlow_endDarbouxChart`, generic for nondegenerate pairs), `surjective_stripWeightedUniversal_of_hilbertWindow`,
`SpatialStripTube.spatialRelativeSection`.

Not reusable as is:

* The cobordism engines of `CylindricalRegularity/Cross` (`exists_cobordismFixedBoundary_hilbertUniversalSurjective_of_activeRegion`,
  `…recoveredNativeRegularity…`, `…denseRegularParameters_of_orderedEndCovers`) are typed to the ambient
  `CobordismFixedBoundaryAmbient N`, its frames/tubes and a zero Hamiltonian; the end strips live in the sphere
  product with the height Hamiltonian. Not applicable.
* StageRegularity (6141 lines) proves its packages `JointCentersExist`, `ResidualRegular`
  (`StageRegularity/Interfaces.lean:396, 409`) for **every** `a` with `GenericHeightAxes`, every collar with
  `FrozenCollars` and every `fam : HeightStagePerturbation a U`, but through the mixed-stage compatible core
  (`MixedStageCompatibleCoreMap G s`, round structure near every chord graph, member-uniform C¹ end decay
  `exists_mixedStageCompatibleCore_memberUniform_C1`), the `J₀`-centred coefficient without base term, the support
  field `coverage`, stage branes `edgeStage s` and `HeightStage s` (excludes `s = ∅`).

Two ways, decision for the coordinator:

1. **General port** (all indices, arbitrary `Jref`, `upper` as in the current Lean interfaces): port packages C, J, U,
   T, W, R (not Stationary/Main) to "base-coefficient family, seed frozen (not round) near the chords, arbitrary
   compact Lagrangian upper brane": the compatible core and its end decay must accept a time-dependent end structure
   (the end models already allow `J₀ : ℝ → ACS` in `EndSpectralRealization`), the parameter partial is the
   derivative of `compatibleCayleyFormula Jref` at `C₀ + c(p)` (an isomorphism onto the tangent of compatible
   structures, so density is kept), `coverage` is replaced by `cutoff_support` at visits. Estimate 3,000–5,000
   lines; main risk: member-uniform end decay without round ends.
2. **Manuscript specialization + general port only for image ends.** "Fixed boundary structures" (tex 740–763):
   round on triangle products/equators/antidiagonals, `φ_*J_L` on a Hamiltonian image. With `Jref = J₀`,
   `upper (s, false) = J₀`, `upper (s, true) = Φ_*J₀` (`Φ = nativeTraceEdgeEndMap`, `roundDiscHamiltonianPushACS`):
   the false seeds are `mixedStageRoundData a` (`cayleyPath_self`, TauCeti `CayleyPath.lean:360`), `GenericHeightAxes G φ a`
   follows from `hEnd` at the indices `(s, false)` by `nondegenerateChordEndpoints_iff_of_hamiltonian`, and the false
   indices can use StageRegularity's proved packages through an adapter (base coefficient `0` from `base_eq` and Cayley
   injectivity; `coverage` ↦ `cutoff_support`; extend `HeightStage` to `s = ∅`, which `endIndex` uses at the stage
   `∅`): estimate 600–1,200 lines. This changes the objects of the cylindrical interfaces (currently arbitrary
   `hRef`/`upper`) and must be decided before `aligned-reference-cylinder` generalizes them.

What is different for the outgoing-image ends `(insert edge s, true)` (both ways): the upper brane is
`nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s)` with support `nativeTraceOutgoingStage`
(`NativeCylindricalEndsSimultaneousImage.lean:129, 208`), not a stage brane, so every `mixedStageChord`/stage-brane
geometry lemma must be redone for it (Lagrangian embedding is proved: `nativeTraceEndStageParam_isLagrangianEmbedding`);
its time-1 structure `upper i` (`Φ_*J₀` in the manuscript) is not round, so the seed near the chords is a genuinely
time-dependent Cayley path and the round compatible core does not apply; `Φ` moves the vertex brane, so the pair is not
symplectomorphic to a stage pair with the same lower brane (treat directly, as the decision says). Estimate for this
part alone within way 2: 1,500–3,000 lines (the general compatible core restricted to these pairs).

### 6. Open obligations (explicit)

* Install the draft (F, M, closing theorem) with an enforced audit; then `end-perturbations` can be marked
  Formalized with the statement `EndPerturbations`.
* K (`SmallCollars`) and an **escape lemma** for the end pairs (every nonstationary strip of every datum with the seed
  Hamiltonian and the seed structure on the moving collar of `U` leaves `U`, for `U` inside a radius chosen from the
  seeds): the first step of `end-data-regularity`, needed before the collar is fixed. Template
  `exists_mixedStage_frozenCollars` (`StagePerturbation/Collars.lean:160`) uses round-end decay.
* S (spectral transfer) for `end-family-weight-cap`.
* `aligned-reference-cylinder`: generalize `originalReference … ActualFamily` to the members `Q.data p` (the fits of
  `Assembly.lean` give the premises; `NativeCylindricalEdgeFirst.data` and `compactData` take arbitrary ends).
* Coordinator decision §5 (general port versus manuscript specialization of `Jref`/`upper`).

### 7. Collision risks

* `CylindricalRegularity/Interfaces.lean` (`EndDataRegular`, typed to the seed) will be re-typed to `Q.data p` by the
  owner of `end-data-regularity`; `crx`/`scj` are asked (consult-021 actions) to list declarations typed to
  `hRef upper hUpper`; the end family adds a parameter `(p, U)` to those objects.
* Name space `JainFirst.Unconditional.CylindricalEndData` is new; declaration names (`chordFlow_eq_of_hamiltonian`,
  `chordEquivOfHamiltonian`, …) are inside it, no clash with `NativeCylindricalAdmissible.Family.chordEquiv`.
* The draft's `seed_freeze_zero/one`, `endFreeRegion_*`, `sphereProductInclusion_isClosedEmbedding` are new helper
  names in the same namespace.

### 8. Files and strict results

| file | lines | result |
| --- | --- | --- |
| `JainFirst/Unconditional/CylindricalEndData/Interfaces.lean` | 262 | `leanq build` passed (warnings as errors) |
| `JainFirst/Unconditional/CylindricalEndData/FirstLemmas.lean` | 136 | `leanq build` passed |
| `JainFirst/Unconditional/CylindricalEndData/Assembly.lean` | 91 | `leanq build` passed |
| `JainFirst/Unconditional/CylindricalEndData/Audit.lean` | 68 | `leanq build` passed; 12 enforced `#print axioms` (standard three), 2 examples |
| `research/agents/cyl_end_data/survey/drafts/EndFamilyDraft.lean` | 199 | `leanq check` passed (no artifact); `endPerturbations` axioms `[propext, Classical.choice, Quot.sound]` |
| `CylindricalEndData/Construction.lean` | 146 | `leanq build` passed (package F) |
| `CylindricalEndData/Members.lean` | 94 | `leanq build` passed (package M) |
| `CylindricalEndData/Collars.lean` | 65 | `leanq build` passed (package K) |
| `CylindricalEndData/Main.lean` | 82 | `leanq build` passed (closing theorem, fits) |
| `CylindricalEndData/Audit.lean` (extended) | 174 | `leanq build` passed; 26 guards, 7 examples |
