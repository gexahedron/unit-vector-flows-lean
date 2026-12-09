# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--admissible-perturbation-region

Source: `research/agents/weight_actions/perturbation/referee/REPORT.md`

## Referee report: action `mixed-regularity--admissible-perturbation-region` (agent `apref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `apref_Check.lean`
(sha256 `6f77488c48ac04e4…`, strict `leanq.py check`, exit 0) with enforced three-axiom checks of
`admissiblePerturbationRegion`, `exists_heightStagePerturbation_members`, `exists_mixedStage_frozenCollars`,
`exists_mixedStage_freeRegularRegions`, `exists_heightStagePerturbation`, `perturbedMember`, and the theorems
`freeTarget_not_boundary`, `exists_roundCompanion`, `family_round_via_membership`, `visits_in_cutoffSupport`,
`surjective_familyAmbientAction`, `denseRange_familyDictionary`, `roundWitness_visits`.

### Verdict

**Accurate with wording.** No high-severity finding. The Lean proves what it claims, the escape and visits
arguments are genuine, and the class conditions are really preserved. Two phrases of the coordinator's draft were
inaccurate (M1, M2) and the committed record text has to be replaced (M3).

Reviewed: `JainFirst/Unconditional/StagePerturbation/{Interfaces,Collars,Visits,Family,Main,ConsumerFit,Audit}.lean`
(agent `ap`). Every final author receipt is a strict build with exit 0, no missing dependency artifacts and a source
hash matching the current file; no `sorry`, `axiom`, `native_decide`; `Audit.lean` has 36 enforced axiom checks and
7 examples.

### Findings

- **M1. "At every stage s ≠ ∅ that has chords" is wrong.** The Lean puts the family's datum at every height stage,
  `HeightStage G s := s ≠ ∅ ∧ ¬(s = univ ∧ FinalDisjoint G)` (`OrdinaryStage/Interfaces.lean:85–86`;
  `StagePerturbation/Interfaces.lean:153`; `Family.lean:179–182`), whether or not that stage has chords, and keeps
  P's data exactly at ∅ and, when the final supports are disjoint, at the full stage (`Interfaces.lean:154–155`).
  Write "at every height stage (every s ≠ ∅ except the full stage when the final supports are disjoint)".
- **M2. "Every chord of every stage" is ambiguous.** `FrozenCollars` (`Interfaces.lean:134–136`) concerns the chords
  of the height Hamiltonian of `mixedStageRoundData a` from the vertex brane to `edgeStage s`, for every s (∅ and
  univ included as brane pairs). These are the chords of every height-stage datum of every member (same
  Hamiltonian). The collar does not contain the product chords of the base stage P(∅), which is never perturbed.
- **M3. The committed record's text must be replaced.** It speaks of "the same selected family P", "the same-P
  perturbation family" and of the compatible-variation theorem. The Lean family perturbs the round reference J₀, is
  chosen from a alone and serves every member at once; P's own interior structure at the height stages is discarded
  and P is kept only at ∅ and at the chordless full stage. This is enough for `mixed-regularity`, which selects its
  own member, but the old wording misdescribes it; neither the compatible-variation sentence nor the listed file
  `JainFirst/Pairwise/GraphEndpoint.lean` is used.
- **L1. The statement does not rule out a useless collar.** If U were the whole target the free region would be
  empty and the family constant; the visits clause would then force that no member has a nonstationary strip at a
  height stage, so the visits clause carries the content. The proof's U is a finite union of pairwise disjoint
  closed balls of positive radius centred at the finitely many chord-start points, each inside the sources of all
  end Darboux charts at its centre (`Collars.lean:176–188`), hence a proper subset of the compact target.
- **L2. Wording of the injectivity clause:** "comap 𝓝(t(z), u(z)) ≤ 𝓝 z, i.e. every point whose time–target value
  is near that of z is near z" (`Interfaces.lean:129`, identical to the template,
  `RoundGraphRelativeHilbertPair.lean:83`).
- **L3. Cayley junk value: no issue.** The formula uses `Ring.inverse (1 − C)`, 0 on non-units, but the same field
  asserts C in the compatible Cayley ball and the data come from the general constructor, as in the template.
- **L4.** `ConsumerFit.lean` (chord equivalence, an open frozen chord neighbourhood on which all parameters agree,
  the tail cutoff window, Fredholm charts at every parameter through `mixed-index--fredholm-derivative`, already an
  input of `selected-weight`) is outside the statement: conveniences, no extra arrow.
- **L5.** The Lean is untracked; commit it with the record.

### Answers

1. **What the Lean says; non-vacuous.** `HeightStagePerturbation` (`Interfaces.lean:75–110`) has exactly the fields
   of `RoundGraphRelativeHilbertPair` (`RoundGraphRelativeHilbertPair.lean:45–65`) with the reference replaced by
   `mixedStageRoundData a`: support, cutoff, radius, data, coverage, smoothCutoff, radius_pos, cutoff_support
   (cutoff ≠ 0 ⇔ free target), sameHamiltonian, jointSmooth, coefficient (C in the Cayley ball,
   J = J₀(1+C)·Ring.inverse(1−C), C = `nativeRelativeHilbertCoefficient … support cutoff (univBall 0 radius p)`),
   frozen, plus `zero_round`, a conclusion of the general constructor that the template drops
   (`NativeRelativeHilbertFamily.lean:112`). The data are determined by (support, cutoff, radius) through the same
   general Hilbert coefficient, whose dictionary is dense (`SmoothAmbientHilbertParameters.lean:49`); the family is
   built by the same constructor `exists_nativeRelativeHilbertFamily` (`Family.lean:74–81`). It cannot be a constant
   family in disguise, and the general `surjective_nativeCompatibleAmbientAction` instantiates with `fam.coefficient`
   with no further hypothesis (`surjective_familyAmbientAction`). Region: the free target is
   `(Ioo 0 1 ×ˢ univ) ∩ {(t,x) | chordFlow A t 0 x ∉ U}` (`ChordFlowPhysicalFreeRegion.lean:58–60`), interior times
   outside the moving collar, in original coordinates. Class conditions preserved: `boundary_round` since the free
   target lies in (0,1)×M (`Family.lean:97–103`; `freeTarget_not_boundary`); `ends_round` at every stage since the
   open set f⁻¹(int U), f(t,x) = chordFlow t 0 x, contains every chord graph of every stage and misses the free
   target (`Family.lean:142–165`); the class does ask for roundness near the chord graphs of all stages
   (`OrdinaryStage/Interfaces.lean:126–127`), all of them orbits of the one height flow, so the single collar
   handles them. Membership is literally `P.changeInterior (perturbedData P fam p) …` (`Family.lean:232–236`).
   Visits: `RequiredVisits` (`Interfaces.lean:122–129`) is the template's clause for the actual strip
   `stripMap u.map` in original coordinates with the actual `stripTimeDerivative A` (∂ₜu − X_H). One datum for all
   height stages is honest: `StripData` has a Hamiltonian, a structure and two proof fields, no branes, and the
   class conditions on a height-stage datum do not depend on the stage. Not vacuous: generic axes exist and the
   class is nonempty; from the bare statement the referee derived a round companion member for every member, the
   round values of every `fam.data p` through membership, and the visits inside the family's own cutoff support.
2. **Manuscript route.** Frozen neighbourhoods (tex 2616–2619): disjoint closed balls around the chord starts inside
   the end Darboux charts from the general `exists_chordFlow_endDarbouxChart` with
   `genericHeightAxes_nondegenerate` (`Collars.lean:135–153, 176–188`). A strip inside 𝒦 is stationary
   (tex 2620–2632): connectedness puts the straightened strip in one ball (`Collars.lean:207–215`), both end chord
   starts equal its centre (:221–235), local exactness gives zero energy (:255–258;
   `ChordFlowLocalExactness.lean:42–55`, no hypothesis on the complex structure), zero energy is not nonstationary
   (:259). The escape holds for every datum with the reference Hamiltonian and round chord-graph neighbourhoods at
   every stage, with arbitrary interior structure (`Collars.lean:160–165`); the end decay is
   `exists_mixedStageCompatibleCore_memberUniform_C1` (`EndDecay.lean:187–196`,
   `mixed-regularity--selected-weight`), discharged by the class fields `height` and `ends_round` (`Visits.lean:97`);
   no roundness on the moving collar is assumed for the visits. Chords of different stages sharing a start point:
   balls are indexed by start points and lie in the chart sources of every (stage, chord) starting there
   (`Collars.lean:170–188`); handled correctly. Regular time-slice-injective points (tex 764–766, 2642–2675): the
   general `exists_chordFlowStraightened_freeRegularRegion` and `chordFlow_physical_freeRegion`
   (`Visits.lean:66–76`); the injective-point theorem is not re-proved and the vertex lemma's companion argument is
   not needed (no symmetries). Cayley/ℓ² family (tex 2693–2711): the general `exists_nativeRelativeHilbertFamily`.
3. **Split with `mixed-regularity`: honest.** This action is the construction of the family, the frozen support and
   the required visits, with ends preserved. `mixed-regularity` still owns: the joint section in (state, parameter)
   and its parameter derivative; the ambient parameter action and its surjectivity at a visit; universal
   surjectivity at a visit (`surjective_stripWeightedUniversal_of_hilbertWindow`, with the cutoff window and
   `coverage`); Sard–Smale per (height stage, chord pair) and the finite intersection in Λ; identification with the
   `selectedSection` linearization at the selected weight; the base stage ∅ from the local datum; the all-index and
   stationary-strip bookkeeping. One Λ and one datum suffice (finitely many residual sets); perturbing around the
   round reference suffices (the consumer only has to exhibit a member).
4. **Arrows.** `mixed-regularity--supported-compatible-variation` is not used:
   `CobordismFixedBoundarySupportedVariation` is not in the import closure of `StagePerturbation/Audit.lean`
   (1262 modules), nor in that of the template consumer `RoundGraphRelativeGenericStrips.lean` (829 modules). Used:
   `ordinary-stage-data` (class, `changeInterior`, `genericHeightAxes_nondegenerate`, `genericHeightAxes_finite`,
   `ordinaryStageWitness`) and `mixed-regularity--selected-weight`
   (`exists_mixedStageCompatibleCore_memberUniform_C1`). Not used directly: `ordinary-stage-data--chord-finiteness`,
   `decay`. The general library lemmas (end Darboux charts, finite collars, chart-rate transfer, local exactness,
   free regular regions, the physical free region, the Hilbert family) are sorry-free, in the closure of
   `generic-strip-data`, with no active owning node: evidence and source checks, no arrow. Recommended needs:
   `ordinary-stage-data`, `mixed-regularity--selected-weight`. **Prune
   `mixed-regularity--supported-compatible-variation`**: this action was its only consumer; the chosen route of
   `mixed-regularity` is the Hilbert-family/Sard–Smale route of `generic-strip-data` (tex 2693–2711), whose closure
   does not contain the module; its Lean users are zero-Hamiltonian fixed-boundary variation files referenced by no
   active node. Preserve its record and Lean.
5. **Record text.**
   - Title: "Construct globally permitted perturbations".
   - Statement: For axes a generic for all stages there are, chosen from a alone (before the local packet and the
     member), (i) a closed set U of the target containing in its interior the start point of every chord of the
     height Hamiltonian of mixedStageRoundData a from the vertex brane to the stage brane, at every stage s (these
     are the chords of every height-stage datum of every member), and (ii) one family of strip data indexed by the
     separable Hilbert space Λ = ℓ², with the height Hamiltonian at every parameter, jointly smooth in the
     parameter, whose structure is given by the Cayley formula J₀(1 + C)(1 − C)⁻¹ with C in the compatible Cayley
     ball, C being the Hilbert coefficient field (the parameter mapped onto a ball of positive radius) multiplied by
     a smooth cutoff that is nonzero exactly on the free region — the points (t, x) with 0 < t < 1 whose image under
     the height flow from time t back to time 0 lies outside U — and equal to the round structure J₀ outside that
     region and everywhere at the parameter 0; such that: (a) for every local packet (F, aL), every member P of
     𝒫(a, F, aL) and every parameter p, the stage family with the family's datum at every height stage (every s ≠ ∅
     except the full stage when the final supports are disjoint) and with P's data at the base stage and, when the
     final supports are disjoint, at the full stage, is again a member of 𝒫(a, F, aL) (the Hamiltonians, the round
     structure at the two boundary times and the round structure near all chord graphs are preserved), the
     parameter 0 giving the round reference at every height stage; (b) every nonstationary strip u between two
     chords of its stage, at every height stage of every member of 𝒫(a, F, aL), for every local packet, has an open
     nonempty set of points z of the open strip at which (t(z), u(z)) lies in the free region, ∂ₜu − X_H ≠ 0, and
     every point whose time–target value is near (t(z), u(z)) is near z.
   - Assumptions: Finite graph G with incidence enumeration φ; GenericHeightAxes G φ a; the class
     OrdinaryStageFamily G φ a F aL of ordinary-stage-data. One datum serves all height stages: strip data carry no
     branes, and the class's conditions on a height-stage datum do not depend on the stage. The family perturbs the
     round reference, not a given member's interior structure; choosing the member (a regular parameter) belongs to
     mixed-regularity. The base stage and the full stage with disjoint final supports are not perturbed, and the
     product chords of P(∅) are not in U. The visits are proved for every member without roundness on the moving
     collar, using only the class's round chord ends (through the member-uniform end decay) and local exactness. No
     regularity, Fredholm, transversality or Sard–Smale statement is made.
   - Needs: `ordinary-stage-data`, `mixed-regularity--selected-weight`.
   - Consumer note for `mixed-regularity`: it can cite this action for the collar U, the one Hilbert family on Λ
     and the members perturbedMember P fam hU p, the frozen boundary times and chord neighbourhoods common to all
     parameters, and the visits of every nonstationary strip of every member at every height stage (this discharges
     its requirement that nonstationary strips leave the round neighbourhoods). It still owns the steps listed in
     answer 3.
   - Source checks: `HeightStagePerturbation`, `RequiredVisits`, `FrozenCollars`, `MemberVisits`, `FamilyMembers`,
     `AdmissiblePerturbationRegion` (definitions); `admissiblePerturbationRegion` (none);
     `exists_heightStagePerturbation_members`; `exists_mixedStage_frozenCollars`; `requiredVisits_of_escape`,
     `exists_mixedStage_freeRegularRegions`, `memberVisits_of_freeRegularRegions`; `exists_heightStagePerturbation`,
     `perturbedMember`, `boundary_round`, `ends_round`, `data_zero`; `OrdinaryStageFamily`, `HeightStage`,
     `changeInterior`, `genericHeightAxes_nondegenerate`, `genericHeightAxes_finite`;
     `exists_mixedStageCompatibleCore_memberUniform_C1`; `exists_chordFlow_endDarbouxChart`;
     `exists_finite_disjoint_closedBall_collars`; `chordFlowStrip_energy_eq_zero_of_closedDarboux_image`;
     `Strip.not_nonstationary_of_energy_eq_zero`; `exists_chordFlowStraightened_freeRegularRegion`;
     `chordFlowFreeTarget`, `chordFlow_physical_freeRegion`; `nativeRelativeHilbertCoefficient`,
     `exists_nativeRelativeHilbertFamily`; `RoundGraphRelativeHilbertPair` (the template, for the field comparison).
