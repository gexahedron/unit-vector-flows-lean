# Statement & Full-Contract Referee Report (`continuation-analysis--common-weight`)

Tracked copy of the independent referee report cited by the blueprint record for `continuation-analysis--common-weight`.

---

Source: `research/agents/continuation_analysis/REFEREE_COMMON_WEIGHT.md`

## Independent Full-Contract & Same-Witness Referee Report: `continuation-analysis--common-weight`

- **Action**: `continuation-analysis--common-weight` ("Choose the continuation end weight")
- **Statement**: *"One retained positive weight is admissible for every actual end operator in each required endpoint family of `K_b`."*
- **Inputs (all Formalized)**: `continuation-data`, `ordinary-stage-data--chord-finiteness`, `cylindrical-test-curves--whole-cylindrical-chords-finite`.
- **Package**: `JainFirst/Unconditional/ContinuationWeight/` (7 additive modules: `FinalFrameSpectral.lean`, `ZeroHEndRates.lean`, `Interfaces.lean`, `OrdinaryAllStages.lean`, `CylindricalAllEnds.lean`, `Main.lean`, `Audit.lean`).
- **Verdict**: **PASS** (after expanding `Audit.lean` from 24 to all 30 public theorems/definitions so 100% of public theorems across all 6 implementation files carry enforced `#guard_msgs` standard-3-axiom checks).

### 1. Full-Contract & Same-Witness Audit

1. **All required endpoint families of `K_b` covered at ONE single positive weight `δ > 0` chosen before solution charts and local selection (`continuationCommonWeightCap`, `continuationCommonWeightOrder`, `continuationCommonWeight`)**:
   - **Ordinary stages `s ≠ ∅` (`OrdinaryStageAllStagesAdmissible`, `StageWeight G φ P δ`)**: covers all `HeightStage G s` (realized `EndSpectralRealization`, invertible constant Fredholm end models for `|δ'| ≤ δ`, common C¹ decay rate `> δ`, `MixedStageCompatibleCoreFredholmAt`) and the chordless full stage under `FinalDisjoint G` (`stage_trichotomy`, including `IsEmpty E`). Final-time frames `chordFinalFrameData (P.data s) hσₛ` receive exact same-gap `EndSpectralRealization` (`endSpectralRealization_chordFinalFrame`) and member-independent `ZeroHEndRateWitness` with `rate = γ / 4 > δ` (`exists_roundChord_memberUniform_rateWitness`, `exists_ordinary_height_finalFrame_rateCap`).
   - **Protected base stage `s = ∅`**:
     - literal product nondegeneracy `baseStage_nondegeneratePair`;
     - exact `BaseStageNativeAdmissible G φ a F aL δ` (`SelectedWeight/Interfaces.lean:184`) proved via `exists_baseStage_spectralCap_before_localSelection` (cap chosen before `(F, aL)` and `P`);
     - final-time frame `OrdinaryStageFinalFrameAdmissible G φ P ∅ δ` with member-independent rate cap `exists_ordinary_base_finalFrame_rateCap` (`baseStage_chordFlow_eq_productRotation`, `baseStage_finalFrameStructure_eq_round`);
     - sharper block-diagonal summed-norm coercivity without `√|V|` sup-norm loss: companion theorem `baseStage_summedBlockGap_at_weight` (wrapping `exists_baseStage_summed_block_end_gap_of_pairAcceptance` for any local `PairRegularityAcceptance ... δ`).
   - **Retained cylindrical compact ends (`CylindricalCompactEndsAdmissible`, all `i : Finset E × Bool`)**: retains the exact already-selected `a_cyl` (independent of ordinary axes `a`, no height reselection or common-height substitution), proving `NondegeneratePair` and exact same-gap `EndSpectralRealization` for both physical (`originalHeightData`) and final-time (`originalFinalData`) frames plus `ZeroHEndRateWitness` with `δ < W.rate`.
   - **Retained noncompact edge-first cylindrical ends (`CylindricalEdgeEndsAdmissible`)**: covers outgoing ends (all `s : Finset E`) and incoming ends (all proper stages `edge ∉ s`, matching `torus_compactUpper`) over the exact noncompact `actualSharedData`, `lowerBrane`, and `upperBrane`, proving literal `NondegeneratePair`, literal noncompact `EndSpectralRealization` (`exists_endSpectralRealization_zeroHamiltonian`, no `[CompactSpace M]`), baseline `ordinaryCountWindow`, and `ZeroHEndRateWitness` with `δ < W.rate`.
   - **Parameter invariance across all `b : HilbertParameters` (`ContinuationFamilyEndpointsFixed`)**: certifies `ExactOnStripData` on `Iic 0` (`exact_negative`) and `Ici 1` (`exact_positive`) for every `CompactContinuationFamily` and `CylindricalContinuationFamily` constructed by `continuation-data`, so the asymptotic end operators are literally independent of `b`.

2. **Downward-closed cap composability & honest boundaries**:
   - `ContinuationCommonWeightCap` produces ONE positive cap `β > 0` before `δ`, `(F, aL)`, `P`, `K`, `b`, and holds for **every `δ ∈ (0, β)`**. Thus it composes cleanly by `min` with `varying-vertex-data` (`continuationCommonWeightOrder`), with `CylindricalFredholm.familyCountCap` (`cylindrical-test-curves--all-strip-fredholm`), and with `cylindrical-test-curves--common-spectral-weight` before any regular member selection.
   - `CylindricalEdgeEndsAdmissible` targets the baseline `actualSharedData` collars constructed by `continuation-data` item (3) (`CylindricalContinuationFamily`) and baseline `ordinaryCountWindow`, matching the exact declared inputs of `continuation-analysis--common-weight`. Once `cylindrical-test-curves--selected-comparison-endpoints` constructs `A*`-collared comparison families for the selected member `A* = F(b*)`, identifying the chord end operators of `A*` with baseline `actualSharedData` (via chord protection off `closure (freeRegion RD W)`) carries the same cap and `ZeroHEndRateWitness` rates to `A*`.
   - Cross-parameter ordinary pairs `(a₁, ε₁, F₁, aL₁)` vs `(a₂, ε₂, F₂, aL₂)` share any weight below `min β₁ β₂` from `ContinuationCommonWeightCap`.
   - Note that the sharper block-diagonal base-stage coercivity is provided by the companion theorem `baseStage_summedBlockGap_at_weight` (since it consumes local `PairRegularityAcceptance ... δ`), rather than as a conjunct of `def OrdinaryStageAllStagesAdmissible`.

### 2. Verification & Hygiene Summary

- **Builds**: All 7 modules compiled cleanly via `leanq.py build ... -DwarningAsError=true` with matching current-SHA receipts and 0 missing transitive `.olean`s (`build_missing.py --list`).
- **Axiom audit**: 30/30 enforced `#guard_msgs` `#print axioms` checks in `ContinuationWeight/Audit.lean` covering every public theorem across all 6 implementation files (plus `chordFinalLowerBrane`); every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Hygiene**: Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`. Zero edits to existing base modules or other lanes' files (`ZeroHamiltonianEnds*.lean` untouched and unimported).
- **Orientation / algebra checks**: `ZeroHEndRateWitness.hGap` swaps `boundaryPlane n` and `P₁` on `out = true`, matching `stripEnd_negativeAreaTail_le_exp_of_coercive`; `W.alpha = 2 c γ`, `W.rate = α / 4 = c γ / 2`; `standardComplex_near_coercive` gives `c = 1/2`, `Mbound = 3/2`, `rate = γ / 4` independent of `(F, aL)` and `P`.
