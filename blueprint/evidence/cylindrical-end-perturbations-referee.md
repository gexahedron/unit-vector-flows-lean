# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--end-perturbations

Source: `research/agents/weight_actions/cylenddata/referee/REPORT.md`

## Referee report `epref`, 5 Dec 2026: `cylindrical-test-curves--end-perturbations`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own file is `research/agents/cyl_end_data/referee/epref_Check.lean` (422 lines).

**Reviewed:** the 8 modules in `JainFirst/Unconditional/CylindricalEndData/` (each module's last receipt matches
the current source and artifact hashes; no stale direct dependency); the proposed record change; the committed
record at `origin/main` (46d8584), the consult 021 decision and the consult 022 reply; manuscript lines 740–766 and
2643–2758.

**Check result:** strict `leanq check --agent epref` exited 0 with no messages in 42.7 s (source sha256
`5fcf7c42…c931a0`). It has 11 enforced guards, all `[propext, Classical.choice, Quot.sound]`, and no sorry or
axiom.

### Verdict: ACCURATE WITH WORDING

The Lean is sound and is the closing statement consult 022 prescribes. The proposed record text needs 3 M and 5 L
changes, listed below. There is no H issue.

### Q1. Is the Lean what the committed statement says?

**One Hilbert-parameterized family, one datum per index.** Accurate.
`EndFamily.data : HilbertParameters → Finset E × Bool → StripData` (Interfaces.lean:172), with
`HilbertParameters = ℓ²`. One parameter is shared by all indices. Support, cutoff, radius and base coefficient are
per index (:163–170).

**Varies only J.** Accurate: `sameHamiltonian` (:183), and the other two `StripData` fields are proofs
(Members.lean:48–55).

**Interior times, outside fixed neighbourhoods of the chords.** Accurate.

- `frozen` (:196–197): a member equals the seed when `p = 0` or `q ∉ endFreeRegion a U`.
- `endFreeRegion` (:153–154) is `chordFlowFreeTarget`, i.e. `((0,1) × M) ∩ {(t,x) | chordFlow t 0 x ∉ U}`
  (ChordFlowPhysicalFreeRegion.lean:58–60).
- So the frozen set is all `t ≤ 0`, all `t ≥ 1`, and the moving collar `{(t,x) | φ_{t→0} x ∈ U}`. It does not
  depend on `p`.
- `EndCollar` (:148–149) puts every chord start of every index in `interior U`, and `φ_{t→0}(γ t) = γ 0`. So the
  moving collar contains an open neighbourhood of every chord graph.

**Freezing only for t ∉ (0,1), with no band, is enough and is what consumers need.** The manuscript requires only
`J_{s,0} = J_P` and `J_{s,1} = J_Q` (lines 760–766), and consult 022 forbids a band. The seeds themselves are not
banded: `nativeCylindricalEndReferenceData_lower` holds only for `t ≤ 0`, and the generic cylinder constructor
already accepts them. The injective-point argument needs only an open set of interior times.

**"Every member keeps …"** Accurate. `EndMembers` (:204–219) is proved by `membersOfFamily` (Members.lean:58).
Nondegeneracy and finiteness are transported from the hypotheses `hEnd` and `hFinite` (:226–229). The clauses are:
the Hamiltonian (:206); `Jref` at time 0 (:207) and `upper i` at time 1 (:208); the seed's structure on the moving
collar (:209–211); `Q.data 0 i = P a i`, the seed (:212); endpoint nondegeneracy (:213–214) and finite end chords
(:215); one final-frame lower slice across indices at each `p` (:216–219).

**"The perturbation directions are dense in the permitted class."** The Lean does not state this; it gives a
different, more concrete claim.

- `coefficient` (:185–195) writes `J(Q.data p i)` in the Cayley chart about `Jref`. It equals `baseCoefficient i`
  plus `nativeRelativeHilbertCoefficient … (support i) (cutoff i) (univBall 0 (radius i) p)`.
- That second term is the cutoff times the projected restriction of the literal dictionary
  `smoothAmbientHilbertMap (support i)`, whose range is dense (`denseRange_smoothAmbientHilbertMap`,
  SmoothAmbientHilbertParameters.lean:49).
- `cutoff_active` (:179–180): on the sphere product the cutoff is nonzero exactly on the permitted region.
  `cutoff_support` (:181): its support lies in the interior of the support set.
- So density of the dictionary at each index is a proved fact about the very object used. Density in the class of
  all permitted variations is only an informal consequence, not a theorem.
- The representation is exactly what the universal-surjectivity engines consume: the hypothesis `hB` of
  `surjective_stripWeightedUniversal_of_hilbertWindow` (RelativeAmbientComplexWindow.lean:89), and `hCoeff` of
  `exists_cobordismFixedBoundary_hilbertUniversalSurjective_of_activeRegion`
  (CobordismFixedBoundaryHilbertUniversalFromRegion.lean:57).
- The record must say "density per index, carried by the representation". The proposed edit dropped the committed
  clause without saying so.

**`U = univ`.** It is allowed (`endCollar_univ`, Collars.lean:44; consult 022 allows it). Then the permitted region
is empty and every family is constant (check `univ_family_constant`). This is harmless for a construction-only
node, but the record must say the action asserts no nontriviality. `end-data-regularity` is the consumer that would
catch a trivial family: it needs an active visit (`hW`, `hWne`, `hFree` at RelativeAmbientComplexWindow.lean:89;
`hHit` at CobordismFixedBoundaryHilbertUniversalFromRegion.lean:57), and none can exist when `U = univ`. Any
`U ≠ univ` gives a nonempty permitted region, and at each of its points every index has a parameter `p ≠ 0` that
changes the structure there (check below).

**One parameter vs independent parameters.** One shared ℓ² parameter suffices. For each index, the set of `p` at
which `p ↦ Q.data p i` is regular is residual. The finite intersection over the indices is residual, which gives
one common `p*`. Consult 022 confirms joint density in a product is unnecessary. The record's "regular end tuple
p*" is therefore a single `p*` in ℓ².

### Q2. Compiled check (`epref_Check.lean`)

- `cayleyFormula_injective` (:55): `J(1+C)(1−C)⁻¹` is injective in `C` when the denominators are invertible.
- `univ_family_constant` (:153): over `univ`, every `EndFamily` is constant.
- `mem_endFreeRegion_of_not_mem` (:163): if `x ∉ U`, then `(1/2, φ_{0→1/2} x)` lies in the permitted region.
- **Content, `exists_member_ne_seed` (:186):** for any `EndFamily`, any index and any point of the permitted
  region, some `p ≠ 0` has `J(Q.data p i) ≠ J(seed)` at that point. It is derived from the structure's fields only
  (`cutoff_active`, `cutoff_support`, `coefficient`, `base_eq`, `base_valid`, `radius_pos`, `frozen`), with
  `denseRange_smoothAmbientHilbertMap` and `surjective_nativeCompatibleAmbientAction`.
- `retained_height_nontrivial` (:310): at any height with `hEnd` and `hFinite` (so at the retained height, with no
  new selection), there are a collar `U ≠ univ` with `EndCollar` and a family with `EndMembers` in which every index
  has a moving `p ≠ 0`. `selected_height_nontrivial` (:335) gives the same at the selector's height.
- `finalFrame_lower_eq_seed` (:347), consumer fit for the cylinder: every member's final-frame lower slice equals
  that of the seed of `(∅,false)`, independent of both `p` and `i`. This is the `hLower` premise of
  `NativeCylindricalEdgeFirst.data_at_lower` (NativeCylindricalEdgeFirstSplitData.lean:242–243), before the
  selected-edge transport. The lane's `EndMembers.finalFrame_freeze_zero` (Assembly.lean:73) gives only equality at
  the same `p`. The p-independent form that consult 022 asks for is a one-line corollary of
  `finalFrame_freezeSmooth_zero_eq` (FirstLemmas.lean:120).
- `coefficient_at_seed_centre` (:358): at each index, `coefficient` is exactly the `hCoeff` shape of the generic
  engines, whose Cayley centre is the base's time-0 slice, with the seed as base.
  `exists_actualStripStateRegular_badNeighborhood` (RelativeNativeStateRegularity.lean:53) takes
  `pair := fun p ↦ Q.data p i` directly. Consumer work that remains (not a defect here): the generic cobordism
  engine needs a zero Hamiltonian, so the end route must remove the Hamiltonian first (consult 022 step 3). The
  global `coverage` field is replaced by `cutoff_support` at active visits, and the visits come from the escape
  collar.
- Guards: the 9 check theorems plus `endPerturbations` and `exists_height_smallCollar_endFamilies`, all with the
  three standard axioms.

### Q3. Inputs

- `endPerturbations` (Main.lean:45) is itself hypothesis-free: it is quantified over every `a`, `hEnd`, `hFinite`
  and `U`. At the retained `a`, `hEnd` and `hFinite` are conjuncts of the one selector invocation
  (NativeCylindricalEndsAlignedReferences.lean:59–62 and :63–64).
- `transverse-test-image--common-height-family` is used.
- `cylindrical-test-curves--compact-end-chords-finite` is used; its evidence is exactly the finiteness conjunct.
- `cylindrical-test-curves--end-nondegeneracy` is not used. Its conclusion is pairwise nondegeneracy via
  `nondegeneratePair_chordFlow`; the Lean uses the endpoint conjunct, which is that node's premise.
- Declarations reused without an arrow: `nativeCylindricalEndReferenceData_freeze_zero` and `_one` (upstream of
  common-height-family); `nativeCylindricalFinalFrame_common_lower`, the evidence declaration of
  `transverse-test-image--common-lower-structure`; the generic engine
  `exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion`
  (CobordismFixedBoundaryHilbertFamilyOnFreeRegion.lean:42), which belongs to no node.

### Q4. Required changes (record wording only; no Lean change required)

- **M1 (density):** replace the silent drop of the committed density clause with the exact representation and
  "density per index carried by it". Do not claim density in the permitted class.
- **M2 (one statement per node):** `smallCollars` is an independent conclusion that belongs to consult 022's
  collar-escape action; mention it in evidence only. Remove "Collars exist inside every neighbourhood of the chord
  starts." from the statement and "; small collars exist" from CHANGE and from `note`.
- **M3 (same witness):** name `endPerturbations` (quantified over every `a`) as the closing theorem, applied to the
  retained `a`. State that `exists_height_endFamilies` and `exists_height_smallCollar_endFamilies` re-invoke the
  selector existentially. They are non-vacuity corollaries and must not be a source of the height for downstream
  actions.
- **L1:** say that `U = univ` is included and gives a constant family, and that no nontriviality is asserted.
- **L2:** remove the end-nondegeneracy arrow, or keep it only with the sentence "hEnd is the endpoint conjunct of
  the selector, the premise of end-nondegeneracy". Adding `transverse-test-image--common-lower-structure` is
  optional.
- **L3:** in evidence, name the lemmas `membersOfFamily` actually uses. It does not use
  `chordDataReferenceIndependent` or `heightFinalFrameCommonLower`.
- **L4:** add to assumptions the collar step of consult 022, the manuscript instance, and that `p*` is a single
  parameter.
- **L5:** the `EndFamily` check row omits the base coefficient, the compact support and the per-index radius.

#### Exact replacement text

**Title:** keep "Construct permitted end perturbations".

**Statement:** "For every height a at which, for every end index i ∈ Finset E × Bool, the seed P(a, i) (the height
equation over the aligned Cayley reference) has nondegenerate chord endpoints and finitely many end chords — in
particular the one retained common height, without a new selection — and for every closed set U of the target
containing in its interior the start of every end chord of every index (U = univ included), construct one family
Q(p) of compatible isolated-end data parameterized by the separable Hilbert space ℓ², one datum per end index,
jointly smooth in p, that changes only the time-dependent complex structure: per index, in the Cayley chart about
the common lower slice Jref, its coefficient is the seed's coefficient plus a cutoff times the native ambient
Hilbert dictionary (a map with dense range), the cutoff being nonzero on the sphere product exactly on the
permitted region — interior times 0 < t < 1, outside the collar U moved by the common height flow — and Q(p) equals
the seed off that region and at p = 0. Every member keeps the height Hamiltonian, the slice Jref at time 0, the
prescribed slice upper(i) at time 1, the seed's structure on the moving collar (a neighbourhood of every chord
graph), the endpoint nondegeneracy and the finite end chords; Q(0) is the seed; and at each parameter the
final-frame data of all indices have one lower slice."

**Assumptions:** "Finite graph and incidence data, 0 < R < 1/8, the fixed edge, the compatible reference structure
Jref and upper boundary structures (manuscript instance, consult 022: Jref = J₀, upper(s, false) = J₀,
upper(s, true) = Φ_*J₀ for the retained nativeTraceEdgeEndMap Φ; the theorem holds for arbitrary compatible ones),
the buffered test window, the one retained common height a with its endpoint nondegeneracy and finite end chords,
and the actual end branes. Selection order (consults 021, 022): height a; one collar U inside a proved escape
neighbourhood; end family Q(p) over U and cylindrical families F(p, s); one weight cap for all (p, b); the retained
weight δ; one regular parameter p* (finite intersection of per-index residual sets); then b*_s for each stage.
Every downstream action uses the same U, Q(p*), families, weight and A*_s = F(p*, s)(b*_s). One end datum per
index, reused through endIndex at every stage; never a separate witness for a repeated occurrence of an end. The
outgoing ends (insert edge s, true) are treated directly with their own brane nativeTraceEndStageBrane. No
positive-width frozen time band. Density is per index and is carried by the representation; density in the class of
all permitted variations is not a separate theorem. Collars include univ, where the family is constant: this action
asserts neither regularity nor nontriviality (nontriviality enters through the escape collar and the visits of
end-data-regularity). The Cayley paths are seeds; their explicit construction does not establish regularity."

**Evidence:** "endPerturbations (JainFirst/Unconditional/CylindricalEndData/Main.lean:45) proves EndPerturbations
(Interfaces.lean:224) with no hypothesis; it is the closing theorem, applied to the retained height a with the
conjuncts hEnd, hFinite of the one invocation of exists_nativeCylindricalEnds_aligned_references
(NativeCylindricalEndsAlignedReferences.lean:59–64). Construction: familyExists (Construction.lean:124) applies
exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion
(CobordismFixedBoundaryHilbertFamilyOnFreeRegion.lean:42) at every index with base the seed and the open,
relatively compact permitted region endFreeRegion (Interfaces.lean:153, chordFlowFreeTarget); one ℓ² parameter for
all indices with per-index cutoff, support and radius. Members: membersOfFamily (Members.lean:58), from the field
frozen (slices at t = 0 and 1, moving collar, p = 0) and the Hamiltonian-only dependence of the flow, endpoint
nondegeneracy and chord carriers (FirstLemmas.lean: chordFlow_eq_of_hamiltonian, chordEquivOfHamiltonian,
nondegenerateChordEndpoints_iff_of_hamiltonian, finalFrame_freezeSmooth_zero_eq via
nativeCylindricalFinalFrame_common_lower). Density per index: the coefficient field uses smoothAmbientHilbertMap,
whose range is dense (SmoothAmbientHilbertParameters.lean:49), in the shape consumed by the universal-surjectivity
engines; no separate density theorem. For U = univ the family is constant; for U ≠ univ every index has a
parameter p ≠ 0 that changes the structure (referee check). exists_height_endFamilies and
exists_height_smallCollar_endFamilies (Main.lean:51, 65) re-invoke the selector and are non-vacuity corollaries,
not a source of the height for downstream actions; smallCollars (Collars.lean:48) is compiled for the later
collar-escape action. Strict local builds with receipts, 26 enforced three-axiom guards (Audit.lean) and an
independent statement referee with its own compiled check: blueprint/evidence/cylindrical-end-perturbations-referee.md."

**CHANGE:** "cylindrical-test-curves--end-perturbations is recorded as Formalized: at every height with the compact
end hypotheses (applied at the retained height) and for every collar of the chord starts (univ included, where the
family is constant) there is an end family in the native Hilbert/Cayley representation, density per index carried
by the dense ambient dictionary, whose members keep the Hamiltonian, the two boundary slices, the seed near the
chords, endpoint nondegeneracy, finite chords and, at each parameter, one final-frame lower slice."

**note:** "Proved: the end family over every collar, with the member properties."

**Arrows:** keep `transverse-test-image--common-height-family` and
`cylindrical-test-curves--compact-end-chords-finite`; remove `cylindrical-test-curves--end-nondegeneracy` (L2);
`transverse-test-image--common-lower-structure` is an optional addition (L2).

**Check row `EndFamily` (L5):** "Structure: height, collar; per index the seed's Cayley coefficient about Jref,
compact support, smooth cutoff with range in [0, 1] active exactly on the permitted region and supported in the
interior of the support, positive radius; same Hamiltonian, joint smoothness, literal coefficient formula with the
ambient Hilbert dictionary, frozen at parameter zero and off the permitted region."

**Note for the consumer `aligned-reference-cylinder` (not a change here):** use the lower slice that is independent
of p and the index (`finalFrame_freezeSmooth_zero_eq` with `EndMembers` clauses 1–2; see the check
`finalFrame_lower_eq_seed`), not `EndMembers.finalFrame_freeze_zero`.


---

## Survey: cylindrical-test-curves--end-perturbations

Source: `research/agents/weight_actions/cylenddata/survey-PLAN.md`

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
