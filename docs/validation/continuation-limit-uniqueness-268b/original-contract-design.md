# Independent original-contract design: continuation limit uniqueness

Reviewer: `paper_gap_review` (author-separated from the implementation).

Action: `continuation-maps--breaking-limit-uniqueness`, claim #184.

Source inspected: repository snapshot `d295842b59f103e122ff4bf394b1981f4365b236`, read-only at `/home/agent/jain-d032/repo`. This document proposes and audits the contract; it grants no compilation, axiom-audit, artifact, or mathematical acceptance to new code.

Current-main follow-up: the carrier and exactness findings below were checked again at `c39877ec962607286ee8e297755c5ac21003944c` in `/home/agent/jain-268b/repo`. Searches across the actual continuation, native-interface and Floer sources found the raw `BreakingIndex`, preglue/frame predicates and native level records, but no completed fixed-outer-fibre continuation breaking quotient carrier or complete breaking-convergence predicate. A new faithful carrier/relation is therefore necessary; it should be visibly related to the already published raw `BreakingIndex` rather than advertised as an existing definition.

## Original contract

For a fixed required selected continuation problem K and complete outer chord paths, every sequence in its native index-one fibre has at most one limit in the disjoint union of that native fibre and its allowed breaking carrier. Interior convergence is convergence of the actual compactified maps. Broken convergence is smooth local strip-level convergence to one untranslated K-component and one translated autonomous endpoint component, together with convergence of the original total continuation energies to the sum of those two component energies. Equality of broken limits means equality of the K-component and equality of the autonomous component in the original translation quotient. The complete matching chord must agree. Redundant stationary endpoint levels are excluded. Both breaking signs and simultaneous interior/broken convergence must be handled.

The recorded prerequisites are exactly:

1. `continuation-maps--index-one-broken-convergence`.
2. `continuation-maps--unbroken-limit-convergence`.

The theorem may be stronger than this contract, applying without an index restriction to any sequence with the stated convergence. It must not strengthen convergence by an extra uniqueness, tightness, compactness, energy, or decay hypothesis that is not derived from the recorded geometric data.

## Native objects and conventions

`JainFirst/Floer/ContinuationCore.lean` defines `ContinuationStrip K lower upper input output`. Its single data field is the literal `map : C(ChordInterval × ChordInterval, M)`; the remaining fields establish full ends, moving tracks, smoothness, equation, and finite original energy. Equality of maps therefore gives equality of strips once their endpoint types have been transported. No translation quotient is present or appropriate for this component.

The repository names the positive-infinity path `input` and the negative-infinity path `output`. Thus `atInput` reads the whole path on `(chordFinish, t)` and `atOutput` reads the whole path on `(chordStart, t)`. These names must not be reversed to match a different informal arrow convention.

`JainFirst/Floer/StripCore.lean` defines `StripModuli input output` as the quotient of nonstationary autonomous strips by their actual real source translations. In particular, membership in this quotient already rules out a stationary autonomous endpoint level. `NativeInterface.V2.stripPoint` is the canonical map into that quotient.

`ContinuationBreakingNonlinear.BreakingIndex` in `JainFirst/Unconditional/ContinuationBreakingNonlinear/Core.lean` supplies the raw sign-dependent matched pairs:

- Negative: `w : ContinuationStrip K lower upper input x.val`, `u : Strip Pminus x y`, with the glued outer output `y.val`.
- Positive: `w : ContinuationStrip K lower upper x.val output`, `u : Strip Pplus y x`, with the glued outer input `y.val`.

It includes parametrized autonomous representatives and does not impose index conditions or nonstationarity. It is an input index for retained frames, not by itself the final allowed boundary carrier.

The native continuation charts in `Pairwise/NativeSelectedContinuationRegularityData.lean` use subsets of the original `C(Square, M)` map space and preserve the original full paths. `NativeRegularAt` retains the actual weighted chart/state derivative. None of those derivatives or regularity hypotheses are needed for a stronger uniqueness theorem on all convergent native sequences.

## Suggested exact interface

Fix K, its two original endpoint data Pminus/Pplus, tracks, and outer Hamiltonian chords `output : HamiltonianChord Pminus ...` and `input : HamiltonianChord Pplus ...`.

A faithful broad carrier is the sum of:

```
negative : Sigma middleMinus,
  ContinuationStrip K lower upper input.val middleMinus.val
    × StripModuli middleMinus output

positive : Sigma middlePlus,
  ContinuationStrip K lower upper middlePlus.val output.val
    × StripModuli input middlePlus
```

The actual allowed index-zero/index-one carrier is a subtype of this carrier. A proof for this larger carrier restricts to the original allowed one without extra analytical assumptions. If the implementation uses representative records, its final result must still descend to the displayed original translation quotient and show independence of representative choices.

This subtype observation is mathematical design, not a claim that such an allowed-carrier subtype is already defined in Lean. In the inspected current main the recorded carrier-finiteness and broken-convergence actions remain open. The contribution should prove a clear restriction theorem or give an explicit consumer that takes the existing required index predicates, without introducing a target-shaped axiom or assuming the quotient comparison.

For a negative representative `(w,u)`, require a centre `a_n -> -infinity`, unshifted smooth local convergence to w, shifted smooth local convergence of `v_n(s+a_n,t)` to u, and `E_K(v_n) -> E_K(w)+E_Pminus(u)`. For a positive representative use `a_n -> +infinity` and Pplus. Equivalent lengths R_n -> +infinity with shifts -R_n/+R_n are acceptable, provided the equivalence is proved and no central translation is introduced.

The original smooth convergence can use the existing `ContinuationJets.PhysicalJetConvergence` together with compact-local value convergence, or the original canonical chart-jet statements. The proof only needs C0 and first jets, so a separate weaker analysis interface is reasonable if an explicit full-smooth-to-analysis adapter is proved. Do not define the final convergence predicate directly by assuming energy capture, bounded relative centres, or limit uniqueness.

Interior convergence must be `Tendsto (fun n => (v_n).map) atTop (nhds v.map)` in the original continuous-map space, or its proved equivalent uniform convergence on the compact square. It must not silently require convergence of energies.

## Proof obligations and pitfalls

### Central components and full matching chords

Unshifted compact-local C0 convergence identifies the two central maps pointwise on the closed strip by uniqueness of limits in the metric target. `compactStripMap_ext` then extends that equality to the compactified square. This gives literal central equality, not equality modulo translations.

For two negative limits, evaluate equal central maps at `(chordStart,t)` for every t to get equality of the complete middle-minus paths; for two positive limits use `(chordFinish,t)`. Use `ContinuousMap.ext` and the Hamiltonian-chord subtype equality to transport the autonomous components to the same full chord fibre before applying quotient equality. Endpoint values at t=0 or t=1 alone are insufficient.

### Same-sign broken limits

Given two end centres a_n and b_n of the same sign, if their relative distance has no frequently bounded subsequence, then `abs(a_n-b_n) -> +infinity`. The three source windows at 0, a_n, b_n are eventually pairwise disjoint. They read the original central density and both positive autonomous densities. Hence

```
E_K(w) + E_P(u) + E_P(u') <= lim E_K(v_n).
```

The first broken reading already has `lim E_K(v_n)=E_K(w)+E_P(u)`, contradicting `E_P(u')>0`. Thus there is a frequently bounded relative-centre subsequence. Compactness of a bounded real interval produces a finite relative shift, and the same compact-local C0 comparison as the ordinary uniqueness theorem identifies the two actual autonomous maps up to that real shift. The centre subsequence is only a device to prove equality of the originally supplied limits; it does not replace the input sequence or select a different limit.

The central continuation component is allowed to be stationary or to have zero energy. Requiring it to be nonstationary would weaken the original contract.

### Opposite-sign broken limits

Equality of the unshifted central maps identifies their full ends. It forces each autonomous endpoint strip to have the corresponding equal outer and matching chord. This alone does not force that strip to be stationary; same-ended positive-energy strips are not excluded by the mere endpoint identities.

Use the same three-window energy inequality, with centres 0, a_n -> -infinity, b_n -> +infinity. The endpoints have strictly positive energies by nonstationarity. Each broken reading identifies total limiting energy as central energy plus its one endpoint energy. Adding both endpoint masses contradicts either exact total-energy identity. This argument avoids introducing an extra index-parity or same-ended-strip exclusion theorem.

### Interior/broken exclusion

Use the original full-square C0 convergence, not an added interior-energy premise. An escaping centre sends every fixed finite s to the corresponding compactified horizontal boundary. Uniform convergence on the square and continuity of the interior limiting map then force the shifted endpoint limit to equal that full outer chord for every s and t. It is independent of s, contradicting nonstationarity of the autonomous endpoint component.

This also applies to moving boundary tracks: the argument compares literal maps and the full outer path, and does not translate K or the central component.

### Interior/interior equality

Uniqueness in the original metric continuous-map space gives equal maps directly. Finish native equality by proof irrelevance/extensionality, preserving the original endpoints and any retained index-one fibre witness.

## Existing analytic tools to reuse

The broad ordinary analogue is accepted under `JainFirst/Unconditional/NativeLimitUniqueness/`:

- `StripUniqueness.map_eq_shift_of_bounded_centres` and `map_eq_shift_of_frequently_bounded_centres` contain the bounded real-centre argument. Their source-sequence parameter is autonomous, but the proof only uses its maps; a new additive generalization should expose arbitrary compactified source maps rather than pretending a continuation sequence is autonomous.
- `StripUniqueness.full_chords_eq_of_map_eq_shift` and `stripPoint_eq_of_bounded_centres` show the required full-path and quotient readbacks.

Continuation-specific original-energy tools already exist:

- `ContinuationCentralEquationPassage/DensityReadback.lean`: `continuation_density_of_pointwise_first_jet` and `continuation_density_locally_uniform_of_chartC1` derive the literal K-density convergence from actual C0/first-jet convergence.
- `ContinuationCentralEquationPassage/AutonomousWindowMassConvergence.lean`: `shifted_autonomous_window_mass_tendsto` gives convergence of the original shifted continuation window mass to the actual endpoint density integral. It retains the full closed strip, literal shift and exact endpoint datum.
- `ContinuationCentralEquationPassage/NativeLevelDensityBudget.lean`: `native_escaping_density_readout` already derives pointwise shifted original-density convergence from exact endpoint windows and the original full jet packet. `native_central_density_readout` provides the central counterpart for its producer packet.
- `ContinuationCentralEquationPassage/SeparatedWindowEnergy.lean`: `sum_shiftedContinuationWindow_limit_energy_le` is the finite separated-window Fatou inequality.
- `ContinuationCentralEquationPassage/TotalLevelEnergy.lean`: `sum_entire_continuation_level_energy_le` and `central_and_escaping_entire_energy_le` pass to whole original energies. They require a.e. density convergence on a fixed exhaustion and an eventual bound B. To use an exact total-energy limit E, apply them at every B>E and then let B decrease to E.
- `AdmissibleContinuationFamily.exact_negative` and `.exact_positive`, in `ContinuationData/PerturbationCore.lean`, provide exact tail coefficients on Iic 0 and Ici 1 for every parameter of the same retained family. The final consumer must obtain these fields from its stored original family; an unexplained extra endpoint-coefficient premise would remain an attachment gap.

The selected-family bridge is literal: every compact constructor stores `CompactContinuationFamily.family : AdmissibleContinuationFamily ... Pminus Pplus ...`; the `selectedMoving` constructor stores `NativeCylindricalSelectedComparison.Family.family : AdmissibleContinuationFamily ... A A ...`, with A equal to the exact previously retained selected cylindrical datum. Thus `.family.exact_negative c` and `.family.exact_positive c` apply at the unchanged stored parameter c. For the moving case, the two endpoint data coincide but the lower endpoint supports are the original moving track at `chordStart` and `chordFinish`, respectively. They must not be identified. `ContinuationBreakingPreglue/Paper.lean`, `SelectedMovingBreakingPreglues`, spells out the exact data, lower/upper tracks and two endpoint supports for both values of `forward`.

The physical density lemmas require the actual form to be nondegenerate, finite-dimensional real tangent models and, for the relevant chart statements, boundaryless model-with-corners. The original compact sphere products and moving plane-times-sphere products satisfy these conditions. A generic theorem with those structural hypotheses is legitimate; the final paper application must discharge them.

## Required paper coverage

`PaperContinuation` in `Pairwise/NativeSelectedContinuationRegularityPaper.lean` has nine constructors: ordinary, compactPhysical, compactFinal, ordinaryToIncoming, incomingToOrdinary, selectedCompact, ordinaryToSelectedIncoming, selectedIncomingToOrdinary, selectedMoving. The last retains its previously selected cylindrical member and both moving directions. A generic all-admissible-family theorem can cover all nine uniformly; an explicit instantiation/readback must show that it uses each stored family and its actual endpoints/tracks without reselection.

If the code proves only a generic conditional comparison lemma, or only one fixed compact case, keep the blueprint action Open. To close the original node, the final theorem must establish uniqueness on the actual native fibre-plus-allowed-breakings relation (or a proved stronger carrier with exact restriction), with all ordered interior/negative/positive cases and original convergence clauses covered.

## Independent acceptance checks to run after implementation

1. Read the complete exported theorem types and complete defining bodies of every new carrier/convergence predicate. Confirm no target conclusion or energy-tightness assumption was hidden in a structure field.
2. Verify same K, tracks, full outer/middle chord paths, source sequence and original density in every comparison.
3. Confirm arbitrary stationary/zero-energy central components are permitted and only the autonomous endpoint is required to be nonstationary.
4. Confirm the full-square interior relation has no added energy convergence assumption.
5. Confirm sign preservation and original autonomous translation quotient equality, not map equality of one convenient representative alone.
6. Confirm all nine stored paper families are covered, or an exact stronger all-admissible-family theorem is instantiated for them.
7. Freshly compile every owned implementation/audit/consumer root; audit every actual-origin declaration recursively for only propext, Classical.choice and Quot.sound; inspect complete public types and predicate bodies.
8. Independently validate the exact source pin and original provider artifacts/receipts before any blueprint promotion. Existing imported compiler artifacts alone supply no acceptance for new roots.

## Manuscript assessment

The v2 paper invokes ordinary continuation chain-map and inverse-homotopy compactifications in its Floer foundations (near the displayed pair-square identity and finite-count paragraph). The proposed theorem supplies a necessary unique-limit component of that construction. No manuscript amendment is indicated by the contract itself. A future mismatch, such as a genuinely weaker convergence hypothesis in the manuscript or an inconsistent prerequisite, must be reported rather than silently repaired in the theorem statement.
