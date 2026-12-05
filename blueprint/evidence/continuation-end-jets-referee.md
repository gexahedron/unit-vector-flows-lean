# Statement & Full-Contract Referee Report (`continuation-analysis--end-jets`)

Tracked copy of the independent referee report cited by the blueprint record for `continuation-analysis--end-jets`.

---

Source: `research/agents/continuation_analysis/REFEREE_END_JETS.md`

## Independent Full-Contract & Same-Witness Referee Report: `continuation-analysis--end-jets`

- **Action**: `continuation-analysis--end-jets` ("Control the actual continuation end jets")
- **Statement**: *"Every full native solution for `K_b` has the weighted end jets required by its original continuation charts at the retained weight."*
- **Inputs (all Formalized)**: `continuation-data`, `continuation-analysis--common-weight`.
- **Package**: `JainFirst/Unconditional/ContinuationEndJets/` (8 additive modules: `ZeroHTailEngine.lean`, `FinalFrameTailBridge.lean`, `Interfaces.lean`, `CompactContinuation.lean`, `CylindricalContinuation.lean`, `Main.lean`, `ConsumerFit.lean`, `Audit.lean`).
- **Verdict**: **PASS** (19/19 public theorems audited with enforced `#guard_msgs` standard-3-axiom checks; docstring precision fixes applied to `ConsumerFit.lean` and re-verified).

### 1. Full-Contract & Same-Witness Audit

1. **All four required continuation families of `K_b` covered for EVERY `b : HilbertParameters` and EVERY full native solution `u`** (`continuationEndJets`, `continuationCommonWeight_and_endJets_below_cap`):
   - **Compact ordinary-stage pairs** `(P₁.data s₁, P₂.data s₂)` across ALL stages `s₁, s₂ : Finset E`, including the protected base stage `s = ∅` and chordless `(Finset.univ, FinalDisjoint G)` (`OrdinaryContinuationEndJets`, `CompactContinuation.lean`).
   - **Compact ordinary-to-cylindrical physical pairs** `(P.data s, originalHeightData a_cyl i)` in BOTH directions across all stages `s` (including `s = ∅`) and all `i : Finset E × Bool` (`OrdinaryToCylindricalContinuationEndJets`, branches 1–2).
   - **Compact ordinary-to-cylindrical final-time pairs** `(chordFinalFrameData (P.data s) hσₛ, originalFinalData a_cyl i)` in BOTH directions (`OrdinaryToCylindricalContinuationEndJets`, branches 3–4).
   - **Moving-boundary cylindrical comparison pairs** (`forward = true` and `forward = false`) on the noncompact edge-first ambient `CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)` across every proper stage `edge ∉ s` over `actualSharedData`, `movingLowerTrack`, and `upperBrane` (`CylindricalMovingContinuationEndJets`, `CylindricalContinuation.lean`).

2. **Exact collar attachment, unstraightened parametrized end chords, and full jet conclusions (`ContinuationStripFullEndJets`, `ContinuationEndJetsAt`, `ContinuationGlobalClosedStripJets`)**:
   - Uses exact collars `K.family.exact_negative b` (`Iic 0`, `out = true`, `s₀ = 0`, `output`) and `K.family.exact_positive b` (`Ici 1`, `out = false`, `s₀ = 1`, `input`), plus exact moving-boundary collars `K.lower_negative_collar` / `K.lower_positive_collar`.
   - For non-zero-H compact ends, `FinalFrameTailBridge.exists_finalFrameFlow_transportJets` flows back via `(t, y) ↦ chordFlow P 1 t (ψ.symm y)` to recover all-order jets for the **original unstraightened continuation map** `stripMap u.map` toward the **actual parametrized end chord** `g.val (chordParameter z.2)`.
   - Produces strictly positive decay rates `rate_pos > δ` and `rate_neg > δ` above the SAME retained common weight `δ` from `ContinuationCommonWeightAt`:
     - all-order smooth ambient readout jets (`ι : M → V`, every `k : ℕ`);
     - all-order native `extChartAt` exponential chord asymptotics matching `NativeInterface.ExponentialChordAsymptotics` character-for-character on every compact `K ⊆ [0, 1]` with `g '' K ⊆ (extChartAt I x₀).source`;
     - global uniform closed-strip jet bounds on ALL of `closedStrip` for every smooth finite-dimensional readout `ι : M → V` and every `k : ℕ`, including the explicit `k = 1` bound `global_firstJet_bound_of_continuationStripFullEndJets`;
     - compiled consumer-fit bridges (`ConsumerFit.lean`): `weighted_tail_decay_of_continuationStripFullEndJets` (exponential decay of `exp (δ * |s|)`-weighted jets at surplus rate `η = min (rp - δ) (rn - δ) > 0`), `global_firstJet_bound_of_continuationStripFullEndJets`, and `integrableOn_exp_tail_rpow` (`L^p` integrability on both strip tails for all `p ≥ 1`).

3. **Honest scope & downstream boundaries**:
   - **Selected cylindrical endpoints (`cylindrical-test-curves--selected-comparison-endpoints`)**: `CylindricalMovingContinuationEndJets` covers `continuation-data` item (3)'s baseline `actualSharedData`-collared comparison families at proper stages `edge ∉ s`, matching the exact declared inputs of `continuation-analysis--end-jets`. The underlying noncompact zero-H engine (`exists_zeroHContinuation_endJets_of_witness` + `continuationGlobalClosedStripJets_of_twoEnds`) is completely parametric in the zero-H end datum `A` and continuation datum `D` (with no compactness assumption), so it transfers directly to `A*`-collared families (`A* = F(b*)`) once `cylindrical-test-curves--selected-comparison-endpoints` is formalized.
   - **Precision on `hB` (`HamiltonianImageContinuationTrineNativeSection.lean:118`)**: `global_firstJet_bound_of_continuationStripFullEndJets` gives the map-side global first-jet bound `‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip w‖ ≤ B` for every smooth readout `ι : M → V`. In `TrineNativeSection:118`, `hB` bounds the feature map `χ = (t, rawCoords(u), T.matrixMap)` which also includes the transport `T : StripProductTransport` constructed inside `continuation-analysis--sections`; the exponential end jets of `ContinuationEndJets` feed directly into `StripProductTransport.exists_certified_end_C1` to bound `T.matrixMap` and hence `χ`.
   - **Cross-parameter ordinary pairs**: `OrdinaryContinuationEndJets` quantifies over `P₁, P₂ : OrdinaryStageFamily G φ a F aL` sharing `(a, ε, F, aL)`; cross-parameter pairs `(a₁, ε₁, F₁, aL₁)` vs `(a₂, ε₂, F₂, aL₂)` follow directly from the public engine theorems `exists_compactContinuation_endJets_of_witness` and `continuationGlobalClosedStripJets_of_twoEnds`.
   - Solution-dependent constants are explicitly allowed by the contract; uniform estimates across sequences of strips remain with `continuation-analysis--endpoint-compactness` and the gluing actions.

### 2. Verification & Hygiene Summary

- **Builds**: All 8 modules compiled cleanly via `leanq.py build ... -DwarningAsError=true` with matching current-SHA receipts and 0 missing transitive `.olean`s (`build_missing.py --list`).
- **Axiom audit**: 19/19 enforced `#guard_msgs` `#print axioms` checks in `ContinuationEndJets/Audit.lean` covering every public theorem across all 7 implementation files; every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Hygiene**: Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`. Zero edits to existing base modules or other lanes' files.
- **Direction & sign audit**: Verified all sign/direction conventions across `out = false` (`atTop`, `Ici 1`, `exact_positive`, `chordFinish`, `input`, `R ≤ s`, `exp (-rate_pos * |s|)`) and `out = true` (`atBot`, `Iic 0`, `exact_negative`, `chordStart`, `output`, `s ≤ -R`, `exp (-rate_neg * |s|)`), both moving-boundary directions `forward = true/false`, all 5 compact pair patterns, tail energy shifting, and middle-strip compactness bounds.
