# Statement & Full-Contract Referee Report (`continuation-data`)

Tracked copy of the referee report cited by the blueprint records for `continuation-data`.


---

## Referee: continuation-data

Source: `research/agents/continuation_data/REFEREE.md`

## Statement & Full-Contract Referee Report: `continuation-data`

- **Action**: `continuation-data` ("Construct the admissible continuation family")
- **Target promotion**: `open` -> `proved` (Formalized)
- **Package**: `JainFirst/Unconditional/ContinuationData/` (namespace `JainFirst.Unconditional.ContinuationData`)
- **Date**: 2026-12-05

### 1. Contract & Statement Check

The blueprint contract (`blueprint/milestones.json`, `blueprint/evidence/complete-source-audit/integration/60-continuation-referee.json`) requires constructing one admissible family `K_b` of native continuation data joining every required ordered pair of retained endpoint data, retaining exact `H` and `J` on negative and positive collars, fixed boundary structures, original boundary tracks, and all permitted perturbation/support restrictions, without reselecting endpoints or modifying base data.

The acceptance statement `AdmissibleContinuationFamilies G φ` (`Interfaces.lean:289-329`) is proved unconditionally (`Main.lean:25`, `admissibleContinuationFamilies`) with zero extra hypotheses beyond finite graph data `(G, φ)`, and checked by a hypothesis-free `example` in `Audit.lean:252-259`. It establishes all four components simultaneously over the same complete separable Hilbert parameter space `HilbertParameters`:

1. **Universal compact fixed-boundary family** (`exists_compactContinuationFamily`, `CompactPairs.lean:88`): for every ordered pair `(P_minus, P_plus)` of `StripData (sphereProductForm (Dart E))`, constructs `CompactContinuationFamily P_minus P_plus` over `cylindricalContinuationBetween P_minus P_plus`, with exact `ExactOnStripData` negative collar on `Iic 0` and positive collar on `Ici 1`, unchanged compatible complex structure `(data b).complexStructure = D₀.complexStructure`, exact boundary-structure preservation at `t = 0` (`lower_boundary_preserved`) and `t = 1` (`upper_boundary_preserved`) whenever both endpoints agree there (proved via `SmoothTwoForm.Compatible.cayleyPath_congr` and `cayleyPath_self`), joint `C^∞` smoothness, exact linearity in `b` (affine native residual), compact interior source support in `ρ '' closure sourceCore`, linear curvature cost bound `B₀ + B₁ * ‖b‖`, bounded frame readout, and dense localized Hamiltonian directions.
2. **Ordinary-stage pairs across arbitrary parameters and stages** (`ordinaryStage_compactContinuationFamily`, `CompactPairs.lean:133`): for any `P₁ : OrdinaryStageFamily G φ a₁ F₁ aL₁`, `P₂ : OrdinaryStageFamily G φ a₂ F₂ aL₂`, and any stages `s₁, s₂ : Finset E`, constructs `CompactContinuationFamily (P₁.data s₁) (P₂.data s₂)` retaining the exact fixed round product structure `J₀ = potentialProductStructure (Dart E)` at both `t = 0` and `t = 1` for every `b : HilbertParameters` and every `r : ℝ` (via `OrdinaryStage.roundBoundaryData`).
3. **Ordinary-to-cylindrical physical and final-frame pairs in both directions** (`ordinaryToCylindrical_compactContinuationFamily`, `CompactPairs.lean:159`): joins `P.data s` with `originalHeightData hRef upper hUpper a_cyl i` and `chordFinalFrameData (P.data s) hσₛ` with `originalFinalData hRef upper hUpper a_cyl i`, in both directions.
4. **Moving-boundary cylindrical comparison families in both directions** (`exists_cylindricalContinuationFamily`, `CylindricalMoving.lean:471`): for every selected edge `edge : E`, compatible `(Jref, upper)`, `R ∈ (0, 1/8)`, window `W : NativeCylindricalTestWindow hR`, stage `s : Finset E`, retained height `a_cyl`, and direction `forward : Bool`, constructs `CylindricalContinuationFamily` over `ContinuationData.ofStripData (actualSharedData ...)` and the actual constructed `lowerBrane` / `upperBrane` embeddings (`CylindricalGraphBraneAttachment`), with:
   - exact negative-collar (`s ≤ 0`, `chordStart`) and positive-collar (`1 ≤ s`, `chordFinish`) lower tracks matching the constructed `lowerBrane` outgoing/incoming supports (`lower_negative_collar`, `lower_positive_collar`);
   - joint `C^∞` smoothness of the moving profile in `(s, x)` (`contDiff_movingProfile_stripParameter`) and exact shear straightening (`movingProfile_eq_shear`: the moving lower graph is literally the image of `W.outgoingProfile` under `cylindricalTestComplexShear W.C W.H (movingBoundaryClock forward c)`);
   - exact fixed upper support `(upperBrane edge hR s).support = cobordismFixedBoundaryUpper hR (remainingStage edge s)` (`upper_support`);
   - exact planar split `dπ ∘ J = i ∘ dπ` everywhere (`planar_split_J`), exact lower-boundary structure `actualCompactLower` along `t = 0` (`cylindricalFamily_lower_structure`), and exact end-fibre structure matching `originalFinalData` along all three selected end fibres (`cylindricalFamily_end_fibre_structure`) for every parameter `b`;
   - vanishing exterior Hamiltonian vector field off `window (W.C + 3) (W.H + 1)` (`exterior_zero_X`), uniform planar confinement of every moving-boundary continuation strip to `window (W.C + 3) (W.H + 1)` (`uniform_confinement`), and guaranteed nonempty open free-region visit `W_u ⊆ sourceCore` mapped into `interior (window (W.C + 3) (W.H + 1))` (`free_region_visit`, proved by contradiction using `hamiltonianVectorField_perturbation_zero` and the tight unperturbed barrier `window (W.C + 2) W.H`).

### 2. Same-Witness & Consumer-Fit Verification

- **No witness reselection or endpoint replacement**: Every compact family uses the exact supplied `P_minus`, `P_plus`, `P₁.data s₁`, `P₂.data s₂`, `originalHeightData`, and `originalFinalData`. Every cylindrical family uses the exact supplied `actualSharedData`, `lowerBrane`, `upperBrane`, and `W`. No existing base file is modified.
- **Direct compiled consumer bridges (`ConsumerFit.lean`)**:
  - `hilbertParameterMap` constructs the bounded linear parameter map `HilbertParameters →L[ℝ] Lp V p (volume.restrict Ω)` from `frame_direction_bound` and linearity of `perturbation`, with `hilbertParameterMap_ae_eq`.
  - `surjective_universal_of_admissibleContinuationFamily`, `surjective_universal_compact`, and `surjective_universal_cylindrical` discharge `hApprox` in `surjective_continuationWeightedUniversal_of_hamiltonianDirections` (`HamiltonianImageContinuationUniversal.lean:53`), proving surjectivity of `L.coprod B` directly (in the cylindrical case automatically supplying `W_u` from `free_region_visit`).
  - `escaping_end_window_of_admissible` connects `exact_negative` and `exact_positive` to `ContinuationStrip.compactStripShift_equation_onEnd` and `compactStripShift_integral_density_le_energy` for arbitrary parameter sequences `b : ι → HilbertParameters`.
  - `uniform_energy_bound_on_ball_of_admissible` connects `curvature_bound` and `cylindricalEnds` to `ContinuationStrip.energy_eq_of_area_limit`, yielding one uniform energy allowance across every closed ball `closedBall (0 : HilbertParameters) R_ball` and every compact target subset `C`.

### 3. Exact Scope & Remaining Downstream Obligations

Only `continuation-data` is promoted (`open -> proved`). All ten downstream consumers remain `open` with their exact contracts intact:

- `continuation-analysis--common-weight` (now ready; owns selecting a common positive end weight across the endpoint operators of `K_b`);
- `continuation-analysis--end-jets`, `continuation-analysis--sections`, `continuation-analysis--fredholm`, `continuation-analysis--universal-onto` (own weighted end jets, completed physical section realization, state Fredholm property, and attaching the concrete realized `L` to `surjective_universal_*`);
- `continuation-regularity` (owns Smale–Sard selection of a single regular member `K = K_{b*}`);
- `continuation-analysis--endpoint-compactness`, `continuation-analysis--parameter-data`, `cylindrical-continuation-energy--fixed-boundary-collar`, `cylindrical-continuation-energy--analytic-correction-bound`, `capped-weights--continuation-broken-class` (own endpoint compactification, relative continuation homotopies `H_{τ,c}`, fixed-boundary collar energy estimates, analytic correction bounds, and broken-class weight transport).

### 4. Mechanical Verification

- All 8 additive modules under `JainFirst/Unconditional/ContinuationData/` (`ScalarHilbert.lean`, `PerturbationCore.lean`, `Interfaces.lean`, `CompactPairs.lean`, `CylindricalMoving.lean`, `Main.lean`, `ConsumerFit.lean`, `Audit.lean`; 3,359 lines total) compiled cleanly under `leanq.py build --agent contdata --memory-mb 8192` (`-DwarningAsError=true`, exit code 0, zero warnings) with matching current-SHA receipts in `leanq-receipts.jsonl`.
- `build_missing.py --list JainFirst.Unconditional.ContinuationData.Audit` reports `0 module(s) to build`.
- Forbidden-token scan (`sorry`, `axiom`, `native_decide`, `admit`, `implemented_by`, `unsafe`) across all 8 files is completely clean.
- `Audit.lean` enforces 39 `#guard_msgs (whitespace := lax) in #print axioms ...` guards across all public theorems in all 7 implementation modules (every guarded declaration depends solely on `[propext, Classical.choice, Quot.sound]`), plus a hypothesis-free `example : AdmissibleContinuationFamilies G φ`.

**Verdict**: **PASS** — `continuation-data` satisfies its full mathematical and witness contract and is ready for promotion to Formalized (`proved`).
