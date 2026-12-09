# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--selected-end-jets

Source: `research/agents/weight_actions/endjets/referee/REPORT.md`

## Referee report: action `mixed-regularity--selected-end-jets` (agent `ejref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `EjrefCheck.lean`
(sha256 `37115dc61a656031…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T18:44:54, no missing artifacts) with
`ejref_action_unfolded`, `ejref_nonvacuous`, `ejref_ambient_C0`, `ejref_swapped_end_forces_equal_chords`,
`ejref_chartEndJets_inSource` and 17 enforced three-axiom checks.

### Verdict

**Accurate with wording.** No high-severity finding. Reviewed: the four files of
`JainFirst/Unconditional/SelectedEndJets/` (read directly). Their strict-build receipts (agent `ej`, 18:23–18:32,
exit 0) match the sources on disk.

### Findings

- **H: none.** The Lean proves what its docstrings say and is not vacuous; the ends are assigned correctly (input at
  x → +∞, output at x → −∞); the rate is fixed before the strip and strictly above the δ of `StageWeight`; the tail
  Cauchy–Riemann premise is discharged for the actual strip of the actual datum `P.data s`; the only inputs are the
  member's fields and proved nodes.
- **M1 (consumer arrow; does not affect this action).** `degree-energy-bound--proper-stage-fixed-index-energy`: the
  cited snapshot `NativeSelectedFixedIndexEnergy.lean.txt` (l. 192–283) takes no end-jet premise; it uses the Fredholm
  sections and `certifiedTails_of_constantEnds`, which needs only the constant ends of the straightened map. Its
  mathematics does not need the end jets either (index from the realized Fredholm sections, energy from the polygon
  class, C⁰ end convergence already in the `Strip` carrier). The arrow is not justified by the consumer's chosen
  route: note "no end-jet premise in the cited source" on that consumer, or prune the arrow after checking its
  planned proof.
- **M2 (record bookkeeping).** The committed record lists only `ChordAutonomousTailJets.lean` and
  `ChordNativeDecayTransport.lean` (the files of `decay`). The proof also uses sorry-free library lemmas owned by no
  active node: `ChordAmbientJetDecay.lean` (`exists_ambientChordJets_of_chordFlow_coordinates`),
  `MixedStageCompatibleCoreEndProfiles.lean` with `ChordFlowTailCR.lean` (round tail equation),
  `ChordFlowAutonomousGeometry.lean` (end limit of the straightened strip), `ChordFlowBoundary.lean` (the
  backward-moved brane is a Lagrangian embedding). None is the conclusion of an open node. Add them and the four
  `SelectedEndJets` files to the record.
- **L1 (which end is which).** In Lean `Strip (P.data s) i o` has the input chord i at x → +∞ and the output chord o
  at x → −∞ (`StripCore.lean:62–70`, `stripParameter_tendsto_atTop`). The manuscript writes x → y for "x at s = −∞,
  y at s = +∞" (tex 788–790), so the same strip is "o → i" there. Same content (all ordered pairs are quantified);
  the record should say "input i at x → +∞, output o at x → −∞".
- **L2 (name of the rate).** "γ" clashes with selected-weight, where γ is the C¹ rate bound
  (`SelectedWeight/Interfaces.lean:103`); the rate here is chosen strictly between δ and min(γᵢ, γₒ)
  (`SelectedWeight/ConsumerFit.lean:103`). Call it r.
- **L3 ("native sense").** Precisely: in the preferred chart `extChartAt Iₛ x₀` at any ambient point x₀, on every
  compact set K ⊆ [0,1] of chord times whose chord points that chart covers, with the strip inside the chart on the
  tail (`NativeInterface/Ends.lean:62–75`); C and R also depend on the end, x₀ and K.
- **L4 (Lean form, no effect on truth).** `ChartEndJets` (Interfaces.lean:75–82) does not itself say that the
  straightened strip lies in the chart's source on the tail. Harmless: every straightened strip converges to the
  chord start, which is in the source (`chordFlowStraightened_tendsto_end`); `ejref_chartEndJets_inSource` derives
  the same bounds on a tail inside the source.
- **L5 (consumer records).** The zero-Hamiltonian consumers (`…ActualInverse.lean:56–65`, `…ShiftOrbit.lean:62–71`)
  need readout jets for every strip of the zero-Hamiltonian datum; this action supplies them only for straightened
  strips of strips of P(s) (`chartEndJets_readoutJets`, ConsumerFit.lean:110). Closing that needs the inverse
  straightening (every strip of the straightened datum comes from a strip of P(s)), which is not in Lean. This
  action straightens to the initial-time frame (lower brane fixed, upper brane moved back;
  `ChordFlowUntwisting.lean:35–98`); those consumer records mention a final-time frame, and the transfer between
  frames by a fixed diffeomorphism is not in Lean either.
- **L6 (observation).** `exists_mixedStageCompatibleCoreTranslation_uniform_ambientChordJets`
  (`MixedStageCompatibleCoreTranslationAmbientJets.lean:62`) gives ambient jets for any compatible datum, but its rate
  bound is chosen after the datum, so it cannot guarantee a rate above a δ fixed before the member. The author's
  route through `StageWeight` is the right one and is needed.

### Answers

1. **What the Lean says; non-vacuous.** `ChartEndJets` (Interfaces.lean:75–82): for each end one chart ψ centred at
   the start point of the end chord; then for every strip u and order k there are C, R ≥ 0 with
   ‖iteratedFDerivWithin k (ψ ∘ v u) (univ ×ˢ Icc 0 1) (x,t)‖ ≤ C e^{−rate|x|} on the tail (`R ≤ x` for the input,
   `x ≤ −R` for the output); `v u (s,t) = chordFlow P t 0 (u.map (s,t))` (`ChordFlowStrip.lean:41–42`), the actual
   flow of the actual datum run back to time 0. `AmbientEndJets` (90–96): the same bound for
   ι(u(z)) − ι((end chord)(chordParameter z.2)) within `Floer.closedStrip`. `NativeEndJets` (100–102):
   `ExponentialChordAsymptotics (P.data s) u rate`. `PairEndJets` (109–113): a rate with 0 < rate, δ < rate and the
   three forms. `MemberEndJets` (116–119): for every s ≠ ∅ and every pair. `SelectedEndJetsAction` (124–127):
   `StageWeight P δ → MemberEndJets P δ` for every a, F, aL, P, δ. Order: the rate and the charts precede every
   strip; C, R come after the strip, the order and the end (`ejref_action_unfolded`). The rate is
   (δ + min γᵢ γₒ)/2 (`SelectedWeight/ConsumerFit.lean:103–112`). Convergence is toward the original chord at the
   same t (`chordParameter` is the identity on [0,1]); only the straightened form compares with a point, the chord
   start, which is the constant chord of the straightened datum (`ChordFlowUntwisting.lean:57–74`). Ends:
   `ejref_ambient_C0` derives uniform C⁰ convergence to the strip's own end chord along the correct tail;
   `ejref_swapped_end_forces_equal_chords` shows the same bound toward the output chord on the +∞ tail would force
   i = o. No junk values: `univ ×ˢ Icc 0 1 = Floer.closedStrip`, with unique derivatives. Hypotheses: only
   `StageWeight`; the proof uses the fields `height` (Main:98), `ends_round` (Main:99), `axes_generic`
   (Main:100–101) and proved nodes; nothing assumed about strips. Non-vacuity (`ejref_nonvacuous`): for nonempty E
   there are generic axes and a cap ε > 0 such that for every admitted packet some member has both
   `StageWeight P (ε/2)` and `MemberEndJets P (ε/2)`. At the full stage with disjoint final supports there are no
   chords (Main:186–188).
2. **Manuscript and `decay`.** The manuscript uses the Robbin–Salamon asymptotic estimates at nondegenerate ends
   (tex 831–832), chooses the weight "below the gap and the end-decay bounds" (2714–2716), uses exponential decay to
   put ∂ₛu in the weighted space (2795–2797) and the weighted end estimates for nearby zeros (2822), and changes
   variables by the Hamiltonian flow (803–811). The Lean follows the same route in the initial-time frame: at a
   height stage the Hamiltonian is the literal height Hamiltonian (`height`), whose flow preserves the round
   structure, and the structure is round near every chord graph (`ends_round`), so the straightened tail solves the
   autonomous round equation; the C¹ decay of selected-weight is raised to all orders by
   `exists_autonomous_tail_allOrders_exp` (`decay`) and transported by
   `exists_ambientChordJets_of_chordFlow_coordinates` and `exponentialChordAsymptotics_of_chordFlow_coordinates`.
   The tail equation is discharged for the actual datum: Main:121 uses
   `mixedStageCompatibleCore_round_tail_cr G a (P.height s hs) (P.ends_round s hs) u out`
   (`MixedStageCompatibleCoreEndProfiles.lean:61–71`, through `ChordFlowTailCR.lean:136–160`), which uses only the
   open neighbourhood of the actual chord graph, that the tail eventually lies in it, and that the pulled-back
   structure is round at height. The interior structure of the member is arbitrary.
3. **Consumers.** (1) represented-translation-jet: needed and supplied — `hEnd` of the orbit and slice theorems is
   exactly `AmbientEndJets` with δ < rate; fit `stageWeight_translationSliceAt` (ConsumerFit.lean:82–90), only
   `u.Nonstationary` extra; the slice theorem chooses its own transport, background and tube, and attaching them to
   the retained Cᵤ is the consumer's or selected-physical-section's job. (2) selected-actual-weighted-inverse:
   needed (tex 2822); the present Lean fits only per strip for straightened strips (L5). (3)
   selected-shift-derivative: needed (tex 2795–2797); `ShiftDerivative` (l. 90–94) takes readout jets of the given
   strip, supplied for straightened strips; `ShiftOrbit` needs them for every strip of the zero-Hamiltonian datum
   (L5). (4) strip-gluing--stage-preglue: needed; the cited `StripGluingPreglue.lean:43–53` is a vector-space
   prototype (full derivatives on ℝ×ℝ, linear boundary planes, one common chart) and that shape is not supplied; the
   common chart is (`chartEndJets_centeredJets`: jets in any chart centred at the end chord). (5)
   proper-stage-fixed-index-energy: no end-jet premise and its route does not need one (M1).
4. **Inputs.** Proved nodes: `ordinary-stage-data` (class, fields, `genericHeightAxes_nondegenerate`,
   `OrdinaryStage/Selection.lean:94`); `mixed-regularity--selected-weight` (`stageWeight_endDecay`,
   `stage_trichotomy`, `stageWeight_of_cap`, `heightWeightCap_exists`, `selectedWeightOrder`); `decay` (the two
   lemmas above). Unowned sorry-free library lemmas: `exists_ambientChordJets_of_chordFlow_coordinates`,
   `mixedStageCompatibleCore_round_tail_cr`, `chordFlowStraightened_round_tail_cr`,
   `chordFlowStraightened_tendsto_end`, `chordFlowReverse_lagrangianEmbedding`, `chordFlowReverse_range`,
   `mixedStageCompatibleCore_nondegenerate`, `graphBranes_support`, `nativeStageBrane_support`,
   `productStructure_compatible`, `sphereProductInclusion_contMDiff`, `chord_eq_flow`, `chordFlow_trans`,
   `chordFlow_self`; in the consumer fit only `exists_cobordismFixedBoundary_centeredReadoutJets`,
   `exists_centered_stripEnd_chart_jet_le_exp`. None is cited by an open node; all checked theorems have the three
   standard axioms.
5. **Record text.**
   - Title: "Control the selected full chord-end jets".
   - Statement: For every member P of the class 𝒫(a, F, aL) of ordinary-stage-data and every δ with
     StageWeight(P, δ) (this includes every δ ∈ (0, ε(a)) and the retained weight of
     mixed-regularity--selected-weight): for every stage s ≠ ∅ and every ordered pair of chords (i, o) of P(s) there
     are, chosen before the strip, one rate r with 0 < δ < r and one chart at each end centred at the start point of
     the end chord, such that every actual native strip u of P(s) with input chord i (x → +∞) and output chord o
     (x → −∞) converges with all derivatives at the exponential rate r to its original parametrized end chords, in
     three forms: (a) for ι∘u − ι∘(end chord)(t) in the sphere-product inclusion ι; (b) in the native sense: in the
     preferred chart at every ambient point, on every compact set of chord times that the chart covers, with the
     strip in the chart on the tail; (c) for the strip straightened by the actual chord flow, in the chosen centred
     charts. Constants and tail lengths depend on the strip and the order; in (b) also on the end, the chart and the
     compact set. The full stage with disjoint final supports has no chords. Nothing is claimed for the base stage
     P(∅).
   - Assumptions: Same member P and same retained δ as selected-weight; the charts are selected-weight's end-decay
     charts. Only the fields height, ends_round and axes_generic of P are used; the interior structure is arbitrary.
     No hypothesis on strips, no regularity, no strip finiteness. Lean's `Strip (P.data s) i o` is the strip the
     manuscript writes o → i.
   - Files: the four `SelectedEndJets` files, `ChordAutonomousTailJets.lean`, `ChordNativeDecayTransport.lean`,
     `ChordAmbientJetDecay.lean`, `MixedStageCompatibleCoreEndProfiles.lean`.
   - Source checks: `selectedEndJetsAction` (only `StageWeight G φ P δ`); `strip_tail_allOrders` (`HeightStage`, a
     centred chart, 0 < rate, the C¹ tail bound; discharged in `chartEndJets_of_stageWeight`);
     `stageWeight_endDecay` (`StageWeight`, `HeightStage`); `exists_autonomous_tail_allOrders_exp` (J tame; both
     sides Lagrangian embeddings meeting at x; chart centred at x; map smooth on the closed strip, tail tends to x;
     Cauchy–Riemann equation with the fixed J eventually on the tail; sides on the branes; C¹ bound at the rate);
     `mixedStageCompatibleCore_round_tail_cr` (height-Hamiltonian equality, `MixedStageCompatibleCoreRoundEnds`);
     `exists_ambientChordJets_of_chordFlow_coordinates` (ι smooth, 0 < rate, centred all-order chart jets at both
     ends); `exponentialChordAsymptotics_of_chordFlow_coordinates` (0 < rate, the same chart jets);
     `chordFlowStraightened_tendsto_end` (nothing beyond the `Strip` carrier); `ExponentialChordAsymptotics`
     (definition, `NativeInterface/Ends.lean`); `stageWeight_translationSliceAt` (`StageWeight`, `HeightStage`,
     `u.Nonstationary`).
