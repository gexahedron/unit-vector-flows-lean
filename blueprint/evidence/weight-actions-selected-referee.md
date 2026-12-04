# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: mixed-regularity--selected-weight

Source: `research/agents/weight_actions/selected/referee/REPORT.md`

## Referee report: action `mixed-regularity--selected-weight` (agent `swref`, 4 Dec 2026)

Transcribed by the coordinator from the referee's final message (the referee's own write was refused); shortened in
wording, complete in findings, verdict and record text. Compiled evidence in this folder: `RefereeCheck.lean`
(sha256 `7a06bb78…`, strict `leanq.py check`, exit 0, receipt 2026-12-04T15:42:41+0100), with the theorems
`referee_nonvacuous`, `referee_cap_order`, `referee_selector_shape`, `referee_base_not_height`,
`referee_every_nonempty_stage` and enforced three-axiom checks, also of `heightWeightCap_exists`, `selectedWeight`,
`exists_mixedStageCompatibleCore_memberUniform_C1`, `endSpectralRealization_of_roundEnds`, `stageWeight_endDecay`.

### Verdict

**Accurate with wording.** No high-severity finding. Reviewed: the six files of
`JainFirst/Unconditional/SelectedWeight/` (read directly). Their strict-build receipts (agent `sw`, 15:07–15:22)
match the current sources; no `sorry`, `axiom`, `native_decide`; nothing imports untracked files.

### Findings

- **M1. The two consumers claim the base stage, but their inputs do not cover it.**
  `mixed-regularity--selected-physical-section` ("every actual native strip u of P") and
  `mixed-regularity--selected-end-jets` ("every actual native strip of P") include P(∅). Their inputs cover height
  stages only: `mixed-index--physical-section` needs the literal `mixedStageRoundData` Hamiltonian (premise `hH`
  of `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground`,
  `MixedStageCompatibleCoreSpatialSection.lean:85`), which P(∅) does not have; `decay` needs nondegenerate ends, and
  product nondegeneracy at ∅ (`StageNondegenerate`, `OrdinaryStage/Interfaces.lean:238`) is unproved. Both need
  rewording, together with the status change:
  - physical section: "For every actual native strip u of every height stage of P (every stage s ≠ ∅; the full
    stage with disjoint final supports has no strips), construct its completed physical section Cᵤ at the retained
    weight δ on the full original moving-trace domain."
  - end jets: "Every actual native strip of every height stage of P has all-order exponential jets toward its
    original parametrized end chords at a rate greater than the retained δ, common to each entire fixed-ended
    stratum."
- **M2. Four corrections to the proposed record text** (incorporated in the record text below): say explicitly that
  nothing is claimed for the product chords of P(∅); "a realized weighted section with Fredholm derivative" (the
  identification with the retained Cᵤ belongs to `selected-fredholm`); state the decay clause exactly (rate bound
  γ > δ, a chart at each end chosen before the strip, C¹ decay at every rate below γ); "axes generic for all
  stages", cap "chosen from a (and the graph data) alone, before the packet, the member, the stage, the chord and
  the strip".
- **M3. Native analysis of the base stage is a real obligation on the chosen route, outside this action.** At the
  Lean endpoint `FiniteCountWitness` (`FiniteStageCountEndpoint.lean:50–60`): `baseZero` uses topologically
  isolated strips, the product transfer and `vertex-model` (no weight); `square ∅` follows from `baseZero`;
  `replaceEdge ∅ e` is an `EdgeComparison` between P({e}) and P(∅) (`EdgeReplacement.lean:35`), built through
  `joint--edge-comparison` → `transverse-test-image--independent-weighted-map` → the `continuation-*` actions, with
  P(∅) as an endpoint datum. The manuscript does the same (tex 3158–3164; 796–800; `prop:cone` at 1154). That step
  needs for P(∅): product nondegeneracy, a product end gap above the endpoint weight, product end models, product
  regularity. Today these are owned only implicitly by `continuation-analysis--common-weight` ("admissible for
  every actual end operator in each required endpoint family … Construct the gaps/nondegeneracy for the full actual
  endpoint operators") and by `mixed-regularity`. No consumer of this action uses them. Advisory: name P(∅)
  explicitly in `continuation-analysis--common-weight`, Lean shape
  `∀ P, ND (P.data ∅) ∅ ∧ ∀ g : mixedStageChord G (P.data ∅) ∅, ∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization (P.data ∅) B₀ (nativeStageBrane ∅) (chordFlow (P.data ∅) 0) g gap`
  (the author's `BaseStageNativeAdmissible` plus nondegeneracy). The author's caveat is right:
  `SpectralGapRealization` (`V2/Sobolev.lean:101`) is a coercivity estimate in the sup norm of `Dart E → ℝ²`, and
  the elementary product bound gives only min gap/√|V|.
- **L1. Arrows.** `common-weight` is not used (nothing in the import closure of `SelectedWeight/Audit.lean` refers
  to `RoundGraphHeightDecayAcceptance`). Its only consumer is this action; once the arrow is removed it can be
  pruned, keeping its record and Lean. The spectral lemmas actually used
  (`mixedStage_uniform_spectralWeight_of_nondegenerate`, `MixedStageEndWeights.lean:92`;
  `exists_endSpectralRealization_chordFlow`, `ChordEndRealization.lean:60`) are sorry-free library lemmas with no
  active owning node: list them in evidence and source checks, no arrow.
- **L2. The selector instantiation is not compiled** (179 missing artifacts). The referee is convinced it
  type-checks: the selector (`TrineKleinHilbertHeightSourceGluing.lean:45–84`) has the type
  `∀ ε hε hπ {β}, 0 < β → ∃ rate > 0, ∃ δ > 0, δ < β ∧ ∃ F a, ∃ gap, <conj>`; `referee_selector_shape` compiles
  this binder shape with an arbitrary dependent conclusion and shows `selectedWeightOrder` keeps it at the same
  δ, F, aL.
- **L3.** The final assembly must invoke the selector exactly once, at β = ε(a); the same (F, aL) must serve as
  the datum S of `vertex-model` and `pair-square--local-height-*` and as the index of the class.
- **L4.** `strip-gluing`, `collar-coverage`, `ordinary-low-dimensional-compactification`,
  `pair-square--curved-identity` say "Q = S or P(s)" / "each P(s)" without excluding s = ∅. On the chosen route
  `square ∅` comes from `baseZero`, so they should be read for s ≠ ∅; otherwise they inherit M3.
- **L5 (cosmetic).** `Interfaces.lean:83` cites `common-weight` as a shape reference; clause 2 of
  `HeightChordAdmissible` is stated with the round J₀ (correct at height stages through `ends_round`,
  `boundary_round`).

### Answers

1. **Non-vacuous, and what it says.** Clause 1: `AdmissibleWeight` is `0 < δ < gap`
   (`NativeInterface/Sobolev.lean:42`); `EndSpectralRealization` (`V2/Strips.lean:145–165`) frames the chord by the
   actual flow differential, ties the structure to `A.complexStructure` along the actual chord and the frames to the
   actual brane tangents, and requires the coercivity estimate (`V2/Sobolev.lean:101`); an arbitrary gap does not
   satisfy it. Clause 2: the normalized chart straightens the actual supports and the constant end model is
   invertible for every |δ′| ≤ δ. Clause 3: a rate bound γ > δ, charts chosen before the strip, C¹ decay of genuine
   finite-energy strips at every rate below γ. `MixedStageCompatibleCoreFredholmAt` is a substantive existential.
   `referee_nonvacuous`: the class is nonempty for generic axes and every packet with 0 < εL < π, and a weight
   below the cap is the `StageWeight` of an actual member. In `HeightWeightCap` ε precedes δ, εL, F, aL, P, s, i,
   o, u (`referee_cap_order`); `heightWeightCap_exists` has the single hypothesis `GenericHeightAxes` and takes
   the minimum of four numbers chosen from the reference datum. The two new supporting theorems have no hidden
   hypotheses.
2. **The selector abstraction is honest** (`SelectedWeightOrder`, `Interfaces.lean:166`; proof `hsel ε` then
   `stageWeight_of_cap`).
3. **Base stage:** verdict (a) — this action does not need native admissibility at P(∅); the reworded action is
   complete as stated. The obligation of M3 belongs to the continuation actions and `mixed-regularity`.
4. **Manuscript.** Tex 2712–2716 (local vertex family): round near the same chords, hence a common gap; δ below
   the gap and the end-decay bounds, fixed for the whole family. The Lean applies the same reasoning to the class
   of height-stage data. The manuscript prescribes neither one weight shared by the local packet and the global
   stages nor the order axes → cap → packet; the Lean order is that of `ordinary-stage-data` and adds no
   mathematical uncertainty (every requirement is "δ small", and the selector accepts any cap).
5. **Arrows.** Rests on `ordinary-stage-data`, `ordinary-stage-data--chord-finiteness`,
   `mixed-index--fredholm-derivative`, `decay`, `varying-vertex-data`. Remove `common-weight`.
6. **Record text.**
   - Title: "Choose the selected-stage analysis weight".
   - Statement: For axes a generic for all stages there is a cap ε(a) > 0, chosen from a (and the graph data)
     alone, such that every δ ∈ (0, ε(a)) is admissible for every chord pair of every stage s ≠ ∅ of every member
     of 𝒫(a, F, aL), for every local packet (F, aL): at each actual chord δ lies below a realized end spectral gap
     of its end operator (framed by the actual flow and branes); the constant round end model is invertible at
     every weight |δ′| ≤ δ; there is a rate bound γ > δ and, at each end, one chart centred at the chord, chosen
     before the strip, in which every actual strip with that end decays in C¹ at every rate below γ; and every
     actual strip between two such chords has a realized weighted section at δ with Fredholm derivative of the
     round-model index. (The full stage with disjoint final supports has no chords.) The retained δ is the weight
     obtained by applying the local selector of varying-vertex-data with cap ε(a), with its packet (F, aL) and all
     its conclusions at that δ. Nothing is claimed for the product chords of the base stage P(∅).
   - Assumptions: Use the class 𝒫(a, F, aL) of ordinary-stage-data: every height stage has the literal
     Hamiltonian of mixedStageRoundData a and the round structure on open neighbourhoods of all chord graphs; the
     interior structure is arbitrary, so the statement holds for the member selected later. The cap precedes the
     local packet, the member, the stage, the chord and the strip. The base stage P(∅) (vertex product of F.data
     aL) is analysed per factor at the local packet's accepted weight; its product nondegeneracy and product end
     gap are not proved here and are not used by the consumers of this action.
   - Source checks: `Main.lean` `heightWeightCap_exists` (`GenericHeightAxes` only), `finalStageChordless` (none),
     `stageWeight_of_cap` (`HeightWeightCap a ε`, 0 < δ < ε), `selectedWeightOrder` (none; internal premise is the
     selector shape); `EndDecay.lean` `exists_sameFlow_commonInputTailC1`, `…OutputTailC1` (compatible J and
     reference nondegenerate pair; per datum same flow, same start point, tail Cauchy–Riemann equation),
     `exists_mixedStageCompatibleCore_memberUniform_C1` (reference nondegeneracy and finiteness at all stages; per
     datum same Hamiltonian, round ends at all stages); `Spectral.lean` `endSpectralRealization_of_roundEnds`,
     `exists_reference_spectralCap`; base theorems
     `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`,
     `exists_mixedStageCompatibleCore_uniform_endModels`, `mixedStage_uniform_spectralWeight_of_nondegenerate`,
     `exists_common_tailC1_chart_atTop/atBot`; the selector
     `exists_trineKleinHilbertHeight_accepted_whole_sourceGluing` (checked by shape only, not compiled).

Companion edits: required — reword the two consumers (M1); advisory — name P(∅) in
`continuation-analysis--common-weight` (M3); read the "Q = P(s)" gluing and compactness actions for s ≠ ∅ (L4).
