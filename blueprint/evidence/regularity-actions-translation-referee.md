# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--represented-translation-jet and mixed-regularity--translation-jet-nonzero

Source: `research/agents/weight_actions/translation/referee/REPORT.md`

## Referee report: actions `mixed-regularity--represented-translation-jet` and `mixed-regularity--translation-jet-nonzero` (agent `tjref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdicts and record text. Compiled evidence in this folder: `tjref_Check.lean`
(sha256 `8b37cb0b2960…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T19:53:37+0100; two earlier runs failed on
the referee's own syntax errors) with 29 enforced three-axiom guards and the seven theorems
`tjref_action1_unfolded`, `tjref_W1p_ext`, `tjref_ne_zero_from_jet`, `tjref_kernel_of_fderiv`,
`tjref_stationary_ends`, `tjref_centreFrame_eq_compactTube`, `tjref_translationOrbit_eq`.

### Verdicts

- **Action 1** `mixed-regularity--represented-translation-jet`: **accurate with wording** (M1, M2, L1).
- **Action 2** `mixed-regularity--translation-jet-nonzero`: **accurate with wording** (move the converse to the
  evidence, M2).

No high-severity finding: the construction is genuine; uniqueness is genuine (the identity is on the full Lp
representative, for the measure of the domain); the stationary case is honest; everything is built from
`selectedSection` and its fields; nonvanishing is a real statement. Reviewed: the four files of
`JainFirst/Unconditional/SelectedTranslation/` (sha256 prefixes `8f63b209df66` Interfaces, `bafe952c7906` Main,
`8f3a6c87a2bb` ConsumerFit, `d9a5e8189280` Audit; they match the `tj` receipts). No `sorry`, `axiom`,
`native_decide`, `admit`, `implemented_by`, `import all`; only committed modules are imported. Manuscript
(tex 2793–2797): exponential decay puts ∂ₛu in the weighted space and differentiating the equation gives
D_u ∂ₛu = 0; the Lean follows that route.

### Findings

- **M1. The identity is on the full weighted first jet.** `StripW1p δ planes 4` is a closed submodule of
  `Lp (E×E×E) 4 (volume.restrict openStrip)` (NativeInterface/V2/StripSpaces.lean:33–36): each element is the L⁴
  class of a triple. `stripJet δ ξ z = e^{δ|z.1|} • (ξ z, ∂ₛξ, ∂ₜξ)` with derivatives within the closed strip
  (:21–23). `SectionTranslationRepresented` (Interfaces.lean:83–87) equates the whole representative with that
  triple for ξ z = `C.tube.frame 0 z (mfderiv … (stripMap u.map) z (1,0))` (:75–79). So orbitᵤ is the W^{1,4}_δ
  class of ξ, the record's "whose jet is exactly …"; a wording that names only the value must not be used. The
  identity determines the element: `stripW1p_eq_of_ae_eq` (Main.lean:83–87) and, independently, `tjref_W1p_ext`.
- **M2. Independent conclusions must not be bundled in the statements.** The kernel clause
  (`selectedOrbit_linearization`, Main.lean:334–346) is not in the committed record and no consumer of this node
  takes it (ShiftOrbit concludes it itself, ShiftOrbit.lean:79); keep it in the evidence. "Equivalently, the field
  read from Fᵤ" describes the frame (a parenthesis). "0 when u is stationary" follows from the characterization (one
  clause saying stationary strips are included). The converse of action 2 (`selectedOrbit_ne_zero_iff`,
  Main.lean:349–355) goes to the evidence.
- **L1. The frame.** The identity uses the tube frame at the centre state `Cᵤ.tube.frame 0 z` (Main.lean:233;
  SpatialStripTube.lean:166–169); Fᵤ is `Cᵤ.frame`. Links: `selectedOrbit_jet_field` (Main.lean:240–248): almost
  everywhere on the open strip the same identity with `mixedStageCompatibleCoreTranslationField G φ a u Fᵤ`, the
  ambient derivative read through the spatial reader at the Fᵤ-features (TranslationField.lean:55–57, :136–141);
  `tjref_centreFrame_eq_compactTube`: the inverse of the centre tube frame is the fibre derivative at 0 of the
  canonical compact tube built from Fᵤ; `sectionTubeFrame_zero_eq` (ConsumerFit.lean:90–104). Record wording: "read
  in the tube frame of Tᵤ at the centre, the frame that Fᵤ determines through the canonical compact tube
  (equivalently, on the open strip, the ambient longitudinal derivative of u read through Fᵤ)".
- **L2. Nonvanishing needs only the jet identity.** `selectedOrbit_ne_zero` (Main.lean:305–315) goes through the
  orbit theorem with end jets, but `strip_translation_jet_ne_zero` (Native/StripAnalysis/Translation.lean:41–65;
  energy positivity) gives it from the jet identity and nonstationarity alone (`tjref_ne_zero_from_jet`). The end
  jets are needed only for existence in action 1 (decay at a rate above δ puts ξ into W^{1,4}_δ; Orbit.lean:59–63,
  76–80). The arrow from action 2 to action 1 carries the whole dependency.
- **L3. Scope.** Every member, every δ with `StageWeight`, every stage s ≠ ∅, every chord pair and every strip,
  stationary ones included; strips of P(∅) are not covered. The record must say "Nothing is claimed for P(∅)".
- **L4. Files.** The records list `MixedStageCompatibleCoreTranslationSlice.lean`, which the Lean does not use and
  must not use (`…TranslationSliceAt` is an existential Prop).
- **L5.** The ConsumerFit docstring (:15–20) attributes the trace planes to ShiftDerivative; they are premises of
  ShiftOrbit and Quotient only. No effect on the verdict.
- **L6. The consumer fits are conditional and honestly labelled.** `selectedOrbit_rawJet_of_centreFrame`,
  `…quotientInputs_of_centreFrame` (ConsumerFit.lean:128–170) assume the `centreFrame` relation of the cobordism
  section data (NativeSectionData.lean:68–69). It is satisfiable for the retained tube, but what would supply it is
  not built: an ambient frame, normalization, trace planes equal to Cᵤ.planes, a zero Hamiltonian after
  straightening, readout jets toward constant points.

### Answers

1. **What the Lean says; non-vacuous.** `stripMap u.map z = u.map (stripParameter z.1, chordParameter z.2)`;
   `mfderiv … (stripMap u.map) z (1,0)` is ∂ₛu, u smooth on the closed strip. `Strip.Nonstationary`
   (StripCore.lean:92–94): there are s, s′, t with u(s,t) ≠ u(s′,t). Uniqueness: `selectedOrbit_unique` (:252–262),
   `existsUnique_selectedOrbit` (:265–273); the `Classical.choose` is irrelevant (`tjref_translationOrbit_eq`: any
   orbit with the jet identity is `selectedOrbit`). Non-vacuity: nonzero at nonstationary strips;
   `tjref_kernel_of_fderiv` gives a nonzero kernel element of `fderiv` of the retained section map at 0. Stationary
   case: not nonstationary ⇒ constant in s (Main.lean:108–112) ⇒ horizontal derivative 0 ⇒ the field read from Fᵤ is
   0 on the open strip ⇒ 0 represents the jet (`sectionTranslationRepresented_zero`, :154–167) ⇒ `selectedOrbit = 0`
   (:276–283); `tjref_stationary_ends`: the two end chords then coincide, the strip is the constant strip over one
   chord, so 0 is its true jet. `selectedOrbit_linearization` is about `CompletedPhysicalSection.linearization`
   itself, the derivative at 0 of the retained section map. Audit: 43 enforced guards.
2. **Retention.** `exists_selectedOrbit` (Main.lean:176–192) uses `(selectedSection …).translationOrbit`, i.e. the
   retained frame, tube, background, domain and coefficient maps, with the domain on `Cᵤ.planes`. Nothing
   destructures `…FredholmAt`, `…SpatialSectionOn`, `…TranslationSliceAt`. The rate comes from an existential but
   the element does not depend on it. `selectedOrbit_proof_irrel` holds by `rfl`.
3. **Frame.** See L1.
4. **Nonvanishing.** `selectedOrbit_ne_zero` takes only P, hw, hs, u and nonstationarity; the base theorem's
   `orbit ≠ 0` (Orbit.lean:85) is inequality in the subtype `StripW1p`, proved by energy positivity.
5. **Consumers.** Their Lean uses the orbit only through the raw-jet identity (all three theorems) and
   nonvanishing (Quotient). All are stated for `CobordismFixedBoundarySpatialSectionData`
   (NativeSectionData.lean:61–92) with end readout jets toward constant points (which force both end chords to be
   constant paths); ShiftOrbit and Quotient also need zero Hamiltonian, the trace planes, Fredholmness and readout
   jets for every strip. At a height stage there is no direct instantiation. Both arrows are honest.
6. **Inputs.** selected-physical-section (`selectedSection`, its fields, `translationOrbit`); selected-end-jets
   (`pairEndJets_of_heightStage`); selected-weight (`stage_trichotomy`, the third part of `StageWeight`; cap and
   order forms); ordinary-stage-data (field `height`). Unowned base lemmas, all with the standard axioms:
   `exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets`,
   `mixedStageCompatibleCoreTranslationField` and `_eq_mfderiv`, `exists_strip_translation_slice_of_exp_decay`,
   `strip_translation_jet_ne_zero`. None is the conclusion of an open node.
7. **Record text.**
   - Action 1, title "Represent the actual translation vector". Statement: For every member P of the class
     𝒫(a, F, aL) of ordinary-stage-data, every δ with StageWeight(P, δ) (in particular the retained weight of
     mixed-regularity--selected-weight), every stage s ≠ ∅, every chord pair and every actual native strip u of
     P(s), stationary strips included, the retained element orbitᵤ of the weighted domain W^{1,4}_δ of the retained
     section Cᵤ is constructed. It is the unique element of that domain whose weighted jet is, almost everywhere on
     the open strip, e^{δ|s|}(ξᵤ, ∂ₛξᵤ, ∂ₜξᵤ). Here ξᵤ is the physical longitudinal vector ∂ₛu read in the tube
     frame of Tᵤ at the centre, the frame that Fᵤ determines through the canonical compact tube (equivalently, on
     the open strip, the ambient longitudinal derivative of u read through Fᵤ). For a stationary strip ξᵤ vanishes
     and orbitᵤ = 0. orbitᵤ depends only on (P, δ, s, u). The full stage with disjoint final supports has no chords.
     Nothing is claimed for P(∅).
   - Action 1, assumptions: Any member P, so the statement holds for the member selected later. δ with
     StageWeight(P, δ), fixed before the strip. No hypothesis on the strip. Uses exactly Cᵤ = selectedSection and
     its fields: the domain W^{1,4}_δ of its moving trace planes, the tube Tᵤ and the frame Fᵤ; no witness is
     re-extracted from MixedStageCompatibleCoreFredholmAt, MixedStageCompatibleCoreSpatialSectionOn or
     MixedStageCompatibleCoreTranslationSliceAt. The domain consists of L⁴ classes of weighted jets (value, ∂ₛ, ∂ₜ);
     the identity holds almost everywhere for the measure of the domain, so it determines the element and the
     choice in the definition is irrelevant. The frame is the tube frame at the centre state, not the transport Fᵤ
     itself. This action does not assert nonvanishing.
   - Action 1, needs: selected-physical-section, selected-end-jets (unchanged). Files: the four `SelectedTranslation`
     files, `SelectedSection/ConsumerFit.lean`, `SelectedEndJets/Main.lean`,
     `Pairwise/MixedStageCompatibleCoreTranslationOrbit.lean`, `Pairwise/MixedStageCompatibleCoreTranslationField.lean`,
     `Native/StripAnalysis/Translation.lean`, `NativeInterface/V2/StripSpaces.lean`; drop
     `MixedStageCompatibleCoreTranslationSlice.lean`.
   - Action 2, title "Prove the retained translation vector nonzero". Statement: For every member P of
     𝒫(a, F, aL), every δ with StageWeight(P, δ), every stage s ≠ ∅ and every nonstationary actual native strip u of
     P(s), the retained element orbitᵤ of mixed-regularity--represented-translation-jet is nonzero in the weighted
     domain of Cᵤ. Nothing is claimed for P(∅). Assumptions: same P, δ and Cᵤ; exactly orbitᵤ = selectedOrbit, with
     no other vector and no phase normalization; the only hypothesis on the strip is nonstationarity (two
     translation parameters and a time at which u takes different values). Needs: represented-translation-jet.
   - Consumer notes. selected-shift-derivative: orbitᵤ = selectedOrbit in the unchanged domain of Cᵤ; its jet
     identity is stated in the centre tube frame and gives the raw-jet premise for every frame family with the
     centreFrame relation to Tᵤ (`selectedOrbit_rawJet_of_centreFrame`); the cited theorems are stated for the
     cobordism section data of a zero-Hamiltonian strip with end readout jets toward constant points; still missing,
     as part of that consumer: packaging the retained tube in that form after the chord-flow straightening, with
     trace planes equal to Cᵤ.planes (or redoing the proofs on the retained section); the retained linearization
     kills orbitᵤ (`selectedOrbit_linearization`). selected-represented-quotient: nonvanishing is
     `selectedOrbit_ne_zero`, the raw jet as above, the same packaging missing; the slice functional of
     `selectedOrbit_slice` is not retained.
   - Source checks: `sectionTranslationJet`, `SectionTranslationRepresented`, `RepresentedTranslationJetAction`
     (definitions); `selectedOrbit` (hw, hs); `selectedOrbit_jet`, `_jet_field`, `_unique`,
     `existsUnique_selectedOrbit` (hw, hs); `selectedOrbit_eq_zero_of_not_nonstationary`; `selectedOrbit_ne_zero`,
     `_ne_zero_iff`, `translationJetNonzeroAction` (hw, hs, nonstationary); `selectedOrbit_linearization`;
     `representedTranslationJetAction`; `CompletedPhysicalSection.translationOrbit` (height Hamiltonian,
     nonstationary, δ < rate, ambient end jets); `pairEndJets_of_heightStage` (hw, HeightStage);
     `exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets`;
     `mixedStageCompatibleCoreTranslationField_eq_mfderiv` (canonical compact tube, open strip);
     `strip_translation_jet_ne_zero` (nonstationary, jet identity in some frame of isomorphisms); `stripJet`,
     `StripW1p` (definitions).
