# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity

Source: `research/agents/weight_actions/mixedreg/referee/REPORT.md`

## Referee report: action `mixed-regularity` (agent `mrref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `mrref_Check.lean`
(sha256 `10718219ccaed6c9…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T23:48:29+0100) with 18 enforced
three-axiom guards (the four closing theorems, the assembly, the seven package theorems, and the referee's six
theorems `mrref_weight_satisfiable`, `mrref_nonvacuous`, `mrref_selector_shape`, `mrref_onto_not_injective`,
`mrref_stationary_onto_kernel`, `mrref_residual_member`).

### Verdict

**Accurate with wording**, on three conditions. Nothing is wrong with the Lean: the closing statements are proved,
say what the record says and are not vacuous.

- **H1 (record):** the base stage P(∅) must become its own open action in the same blueprint edit.
- **M1:** the sentence on the residual set and `perturbedMember` must either be added to the Lean or moved to the
  evidence. (Done after the report: `Main/ResidualMember.lean`, theorem `residualRegularMember`, the referee's
  compiled `mrref_residual_member`.)
- **M2:** the needs must be corrected.

Integrity: for all 40 modules of `JainFirst/Unconditional/StageRegularity/` the latest successful strict build
receipt matches the source and the published artifact (0 mismatches); no `sorry`, `axiom`, `native_decide`, `admit`,
`unsafe`, `implemented_by`. (After the report the coordinator corrected documentation comments of `Interfaces.lean`
(finding L1), added `Main/ResidualMember.lean` and rebuilt the folder strictly.)

### Findings

- **H1. Recording the action as proved with only a reworded assumption would drop an obligation nobody else owns.**
  The committed record gives the base stage to this action ("its regularity has to come from the selected local
  datum"; "It still owns: … the base stage from the local datum"). The Lean has no clause for P(∅):
  `selectedSection` requires s ≠ ∅ (`SelectedSection/Main.lean:95–100`); `BaseStageNativeRegular`
  (`Interfaces.lean:159`) is not proved. None of the ten consumers needs base-stage regularity by its statement, but
  the chosen route does: `replaceEdge ∅ e` (`FiniteStageCountEndpoint.lean:56–58`) is an edge comparison with P(∅)
  as an ordinary continuation endpoint; the continuation records require "actual regular endpoint operators"
  (`continuation-maps--one-dimensional-compactification`), "endpoint regularity"
  (`--zero-dimensional-compactness`) and recovery collars at broken ends (`--boundary-gluing`);
  `continuation-analysis--common-weight` owns only the gaps. The split is mathematically clean: P(∅) is the same for
  every member (field `base`, `OrdinaryStage/Interfaces.lean:114`), so no choice of P can affect it.
- **M1.** `MixedRegularityAll` (`Main/AllStrips.lean:49`) exports only `∃ P`; `perturbedMember` and the residual set
  appear only inside the proof (`Assembly.lean:81–121`).
- **M2. The arrows do not match the proof.** Conclusions used: `ordinary-stage-data`,
  `mixed-regularity--admissible-perturbation-region`, `mixed-regularity--selected-weight`,
  `mixed-regularity--selected-physical-section`, `mixed-regularity--selected-end-jets`. `generic-strip-data`: its
  conclusion (`exists_roundGraphRelative_genericStripData`, `centered_derivative_onto`) is never referenced; only
  general definitions and lemmas of the shared library in its closure are used. `mixed-regularity--selected-fredholm`:
  its Lean (`selectedSection_fredholm`) is not referenced; the Fredholm input is the
  `MixedStageCompatibleCoreFredholmAt` witness of `StageWeight`, turned into a completed section by
  `exists_completedPhysicalSection_of_fredholmAt` and transported by conjugacy (`Centers/JointCenters.lean:150–177`).
- **L1. Stale documentation in `Interfaces.lean`** (stationary strips "not part of the action"; the base stage's
  per-factor regularity "carried in `MixedRegularityOrder`", which holds only when the selector hypothesis is
  instantiated with the local selector, an instantiation that is not compiled). Corrected after the report.
- **L2.** The stationary clause exports only surjectivity although its proof gives invertibility
  (`Stationary/Main.lean:235–248`); a one-line corollary would serve `uniform-right-inverse`.
- **L3. Wording.** "Equal to P₀ at the base stage" is automatic in the class; only the full-stage clause carries
  information. "Onto" means: from the weight-δ completion `StripW1p δ Cᵤ.planes 4` of the retained moving planes
  onto `StripLp 4` of the e^{δ|s|}-weighted residual (L⁴_δ in the manuscript).
- **L4 (optional).** The stationary clause does not depend on the member; keeping it in this action as one
  quantifier over all strips is acceptable.
- **L5 (advisory).** `strip-compactness`, `strip-compactness--regular-quotient-isolation` and
  `pair-square--curved-identity` should be read for s ≠ ∅ (base finiteness comes from
  `product-model--base-counts`, square ∅ from `baseZero`). `cylindrical-test-curves--all-strip-regularity` is about
  strips of the cylindrical datum, not of P(s); what it takes from this action should be confirmed with its lane.

### Answers

1. **What the Lean says; non-vacuous.** `RetainedRegular` (`Interfaces.lean:97–102`) and `AllStripsRegular`
   (`Main/AllStrips.lean:38–43`): surjectivity of `(selectedSection G φ P hw hs u).linearization` for every
   (nonstationary / every) strip of every stage s ≠ ∅; `Strip` is a finite-energy solution between two chords;
   `Nonstationary` is genuine non-constancy in s. `MixedRegularity` and `MixedRegularityAll` have the shape
   `∀ a, GenericHeightAxes → ∀ εL F aL δ, (∀ P, StageWeight P δ) → ∀ P₀, ∃ P, (∀ s, ¬HeightStage s → P.data s = P₀.data s) ∧ ∀ hw, …`:
   the member is chosen after δ and P₀, one P serves every `hw`. The order forms follow axes → cap → selector of the
   `SelectedWeightOrder` shape applied once at the cap → δ below the cap with `∀ P, StageWeight` → the member. The
   weight hypothesis is satisfiable (`stageWeight_of_cap`; `mrref_weight_satisfiable`) and has to quantify over all
   members because every parameter of the family gives a member. "Onto" is genuine: `C.linearization` is the
   Fréchet derivative at 0 of the retained chart's section, from the closed span of weighted jets with boundary
   values in the moving planes onto `Lp Fibre 4` of the open strip. `mrref_nonvacuous`: generic axes exist, a cap
   exists, the class is nonempty and for every P₀ there is an actual member with `AllStripsRegular`.
   `mrref_selector_shape`: the actual local selector is accepted by `mixedRegularityAllOrder`.
   `mrref_onto_not_injective`: at a nonstationary strip the retained linearization is onto and not injective
   (`selectedOrbit ≠ 0` in its kernel), so the index is at least one. `mrref_stationary_onto_kernel`: at a
   stationary strip it is onto and `selectedOrbit = 0`.
2. **Package statements honest; chain complete.** `MixedJointCenter` (`Interfaces.lean:179–219`) forces the section
   to be the family's equation (`equation_literal`: on the smooth core of the region, for every parameter, the
   section is the weighted residual of `fam.data p`), smooth on `region × Λ`, with a Fredholm left partial and an
   onto derivative at the centre. `MixedStripRegular` / `RegularAt` ask for a state of a centre's core whose tube
   map is the strip, at which the equation vanishes and the fixed-parameter section has onto derivative; they
   cannot be satisfied trivially, and in any case the closing statement is about `selectedSection` itself.
   `FrameConjugacy` gives isomorphisms e, t with `C.linearization ∘ e = t ∘ D_b` for any completed section;
   `surjective_of_mixedStripRegular` (`Assembly.lean:59–74`) turns a regular witness into surjectivity for the
   retained one. Hypotheses on strips are minimal (nonstationarity and the visits; end jets from
   `selectedEndJetsAction`); no index, isolation or regularity hypothesis anywhere. The residual set is nonempty: Λ
   is ℓ², complete, and density is used (`Assembly.lean:119`). The intersections are countable: a countable
   subcover within a stratum by second countability of the carrier (`RelativeSardSmalePullback.lean:74`,
   `Residual/Carrier.lean:157`), finitely many stages and reference chords (`Residual/Stratum.lean:156–185`). The
   readout covers every nonstationary strip of every parameter near a centre: the carrier is
   `Σ p, {nonstationary strips of fam.data p}` with the (parameter, weighted ambient jet) topology
   (`Residual/Stratum.lean:85–101`), and `WeightedReadout` reads every point of a neighbourhood of every carrier
   point as a core state of that point's centre tube (:107–123). Replacing the open weighted-inverse action this way
   is sound: the conclusion is about parameters only and the auxiliary topology needs only second countability and
   continuity; the template was proved the same way.
3. **Route.** Manuscript 757–766 and 2640–2759: Cayley Hilbert family frozen near the chords; common weight; A_u(Y)
   and universal surjectivity; Sard–Smale in a countable cover by weighted strip charts; stationary strips by the
   constant strip operator. The Lean follows it step by step. Spot-checks, all correct:
   `mixedStageOffCentre_fderiv_conjugate` (`Frame/ConjugacyCentred.lean:61–169`; uses that the residual vanishes at
   both states because u solves the equation); `residual_mixedStage_regularChordStratum`
   (`Residual/Stratum.lean:61–139`; instantiates `exists_nativeRelative_badParameterNeighborhood`, resting on the
   local parametric Sard–Smale theorem for a C^∞ map with Fredholm left partial);
   `surjective_linearization_of_not_nonstationary` (`Stationary/Main.lean:78–248`; constant core, identity
   transport, round principal coefficient, zero zeroth-order derivative, constant chart transition, invertible
   constant end model from clause 2 of `HeightChordAdmissible`).
4. **Scope.** No consumer's statement needs regularity of P(∅) strips from this action (proper or selected stages
   only; the retained Cᵤ exists only at s ≠ ∅; `baseZero` uses topologically isolated strips, the product transfer
   and `vertex-model`). But `replaceEdge ∅ e` needs P(∅) as a regular continuation endpoint, so the base stage must
   become a separate open action in the same edit:
   - id `mixed-regularity--base-stage`, title "Regularity of the base stage from the local datum";
   - statement: "For axes a generic for all stages, the local packet (F, aL) and the weight δ retained by
     mixed-regularity--selected-weight (the local selector at the cap ε(a), with its per-factor acceptance at δ),
     the base datum P(∅) — the vertex product of F.data aL, the same for every member of 𝒫(a, F, aL) — has
     nondegenerate product chords, δ lies below a realized end spectral gap of every product chord, and every actual
     native strip u of P(∅) between two product chords, stationary or not, is the centre of a realized native
     section chart at weight δ (vertex brane and empty-stage brane) whose derivative at u is onto.";
   - Lean shape: `BaseStageNativeAdmissible` (`SelectedWeight/Interfaces.lean:184`) together with
     `BaseStageNativeRegular` (`StageRegularity/Interfaces.lean:159`) extended to stationary strips, plus product
     nondegeneracy;
   - needs: `ordinary-stage-data`, `mixed-regularity--selected-weight`, `varying-vertex-data` (and the product
     nodes its proof will use);
   - consumers: `continuation-maps--one-dimensional-compactification`, `continuation-maps--boundary-gluing`,
     `continuation-maps--zero-dimensional-compactness`, `continuation-analysis--endpoint-compactness`;
     conservatively also `cylindrical-test-curves--all-strip-regularity`.
   Including the stationary strips is right: with all-index regularity a disc can bubble off only at an index-zero,
   hence stationary, strip, so the minimal-disc face operators of `uniform-right-inverse` contain the linearization
   at a stationary strip of P(s); the stationary clause gives what the strip side needs (onto on W^{1,4}_δ; the
   proof gives invertibility). "All-index" is met: there is no index restriction anywhere.
5. **Arrows.** Needs: `ordinary-stage-data`, `mixed-regularity--admissible-perturbation-region`,
   `mixed-regularity--selected-weight`, `mixed-regularity--selected-physical-section`,
   `mixed-regularity--selected-end-jets`. Remove `generic-strip-data` (the route is a port of its template; its
   conclusion is never used; its only consumer is this action, so it leaves the active graph; keep its record and
   Lean and cite it in the evidence as the template). Remove `mixed-regularity--selected-fredholm` (not used; it
   stays active through its other consumers).
6. **Record text.**
   - Title: "Select a member with onto stage derivatives".
   - Statement: "For axes a generic for all stages, every local packet (F, aL), every weight δ that is a weight of
     every member of the class 𝒫(a, F, aL) of ordinary-stage-data (StageWeight; in particular the retained weight of
     mixed-regularity--selected-weight, obtained below the cap ε(a) before the member) and every member P₀, there is
     a member P of 𝒫(a, F, aL), chosen after δ and equal to P₀ at the base stage and, when the final supports are
     disjoint, at the full stage, such that for every stage s ≠ ∅ and every actual native strip u of P(s) between
     two chords of that stage — stationary or not, of any index — the linearization of the retained completed
     physical section Cᵤ of mixed-regularity--selected-physical-section (its derivative at the centre, from the
     weight-δ completion W^{1,4}_δ of its moving trace planes to L⁴ of the e^{δ|s|}-weighted residual) is onto. The
     full stage with disjoint final supports has no chords. Nothing is claimed for the strips of the base stage
     P(∅) (action mixed-regularity--base-stage)." With the residual theorem compiled: "With the collar U and family
     of mixed-regularity--admissible-perturbation-region, chosen from a alone, P can be taken to be
     perturbedMember P₀ fam hU p for every p in a residual set of the Hilbert parameter space Λ, depending on δ."
   - Assumptions: "Finite graph G with incidence enumeration φ; generic means GenericHeightAxes G φ a. The member is
     produced inside the class (OrdinaryStageFamily.changeInterior through perturbedMember), keeping the
     Hamiltonians, the round time-boundary values and the round chord ends; it agrees with P₀ off the height stages.
     The inputs are read for every member, because the weight must serve every parameter of the family before the
     member is chosen. One weight: regularity is claimed at the given δ only. Nonstationary strips leave the round
     chord neighbourhoods by the visits of admissible-perturbation-region. The selection covers every genericity
     requirement on the strips of P(s), s ≠ ∅ (all indices; stationary strips are regular for every member by the
     invertible constant end model). The empty stage is fixed in the class and is the same for every member, so no
     choice of P affects it; its native regularity (product nondegeneracy, product end gap above δ, product section,
     transfer of the local regularity) is the separate action mixed-regularity--base-stage."
   - Consumer notes: consumers can cite `mixedRegularityAll` / `mixedRegularityAllOrder` (all strips of stages
     s ≠ ∅), `mixedRegularity` (nonstationary only), `surjective_selectedSection_of_retainedRegular`,
     `frameConjugacy` (chart independence of Fredholmness, index, kernel and surjectivity),
     `surjective_of_mixedStripRegular`, and `perturbedMember` through the residual theorem. They still own native
     quotient charts and isolation, gluing and uniform right inverses, index computations and compactness,
     invertibility of stationary operators if needed, and P(∅) goes to the new action.
   - Source checks: `mixedRegularityAll`, `mixedRegularityAllOrder` (none); `mixedRegularity_of_packages` (the three
     package statements); `surjective_of_mixedStripRegular`; `mixedStageOffCentre_fderiv_conjugate` (height
     Hamiltonian, 0 < δ, canonical compact tube, true background, coefficient domain and smoothness, a core state
     with the strip's map); `residual_mixedStage_regularChordStratum` (the readout, end decay above δ per parameter,
     centres at nonstationary strips); `isFredholm_spatialLinearization_of_fredholmAt`; `jointCentersExist_of`;
     `surjective_mixedStageJoint_partials`; `jointSection_fredholm_onto_of_universalAtVisit`; `jointSectionExists`;
     `weightedReadout`; `surjective_linearization_of_not_nonstationary` (height Hamiltonian, not nonstationary,
     round ends, clause 2 of `HeightChordAdmissible` for the input chord); `stationaryRetainedRegular`; the engine
     `Native/StripAnalysis/RelativeSardSmalePullback.lean`; inputs `admissiblePerturbationRegion`, `perturbedMember`,
     `stageWeight_fredholmAt`, `selectedWeightOrder`, `selectedEndJetsAction`, `selectedSection`,
     `exists_completedPhysicalSection_of_fredholmAt`.
