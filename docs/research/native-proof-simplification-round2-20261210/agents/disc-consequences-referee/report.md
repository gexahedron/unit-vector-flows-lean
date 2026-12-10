# Independent referee: three native disc corollaries

Reviewer: `/root/disc_consequence_referee`. Date: 2026-12-10. Original-contract baseline: `1d8a17ec916043f8c7684540c8d99a6339b47725`. This report records my independent source/contract reasoning and my own read-only graph computation. I did not invoke an author migration, compiler or source-acceptance verifier. No builds, cache copies, model consultations, subagents, jobs, canonical edits, commits or pushes occurred. Only this referee's assigned report directory was written.

## Verdict

| Original Open action | Verdict | Exact replacement |
|---|---|---|
| `face-pregluing--disc-corrections` | **ESTABLISHED as a direct record-assembly corollary** | Package each literal map of the same retained C using `Floer.Strip.mk`, with full ends/branes from W and smoothness/equation/finite energy from the existing recovery children. |
| `collar-coverage--disc-native-continuity` | **ESTABLISHED as a direct application of an accepted theorem** | Apply `DiscScaleFrameFamily.map_continuous` locally to the same C in the retained source identifications, then use locality of continuity on the positive scale interval. |
| `collar-coverage--disc-recovery-smoothing` | **ESTABLISHED as a direct quantitative consequence of accepted bounds** | The uniform-frame packet already gives the needed forward physical tube difference estimate. Combine it with uniform actual source-to-value control and the retained correction/centre bounds. |

All three can be removed as separate Open records without adding an analytic producer or enlarging another contract. Their mathematical conclusions still have to be used at their consumers as the explicit deductions below. No remaining action is promoted to Formalized by this review. In particular construction of the coherent correction C, the normalized inverse, smooth recovery and actual collar/coverage problems remain unfinished.

Applied alone, the three cuts give **768 actions: 615 Formalized, 143 Open, 10 Conditional**, from 771 actions and 146 Open. `check_graph.py` is my independent accounting; `graph-check.json` records its exact expanded dependencies before optional transitive-arrow deduplication.

## 1. Native Strip membership is record assembly

`Floer.Strip` at `JainFirst/Floer/StripCore.lean:64` contains exactly one mathematical datum, its compactified continuous map. Its remaining fields assert:

- both full chord ends;
- the original lower and upper branes;
- closed-strip smoothness;
- the original perturbed equation on the open strip;
- integrability of the original energy density.

The existing `disc-face-sections` contract supplies a literal continuous compactified tube map, with the original branes and both full ends, for every regional state of the same W. The coherent C contract puts its chosen states in that actual region. The same-map readbacks are recorded in `RetainedNativeDiscMeasuredData.lean:117` (`map_centre`), `:120` (`map_ends`) and `:124` (`map_original_boundary`). The retained native section explicitly has `tube.map = chart.map` at `RetainedNativeDiscSection.lean:54`.

The other three existing children supply the literal map's smoothness, pointwise original equation and finite original energy. Hence for each supplied face, fixed node and positive scale in C's existing range, set

    g_(f,epsilon) := Strip.mk (Q_(f,epsilon).map x_(f,epsilon))
      original-output-end original-input-end original-lower original-upper
      supplied-smoothness supplied-equation supplied-finite-energy.

This selects no new state or map. The original boundary readback stated in physical coordinates extends to the entire compactified horizontal boundary: finite longitudinal points use `map_original_boundary`; at either infinite end use `map_ends` and the original Hamiltonian chord's boundary membership. This is a pointwise endpoint case split, not an additional analytic estimate.

All coherence data remain those of C. Since all fields after `Strip.map` are propositions, packing the supplied proofs does not change the family or create a new representative. No nonstationarity premise is part of `Strip`; that conclusion is supplied later by the already retained same-class/positive-energy deduction.

There is no proper-stage restriction: the supplied W's ordinary branch quantifies over every stage, including the empty stage, and its local-S branch covers both sides and the complete original carrier.

**Adapter accounting:** one structure constructor, existing boundary/end readbacks and proof irrelevance. Zero new estimates, selections, scale restrictions or native geometric constructions. Do not retain the heavier abstract `NativeInterface.V2/Gluing` acceptance bundle merely because it was an old source citation: the two consumers here use these native maps, not an additional unlisted convergence or collar conclusion.

## 2. Continuity has an exact existing arbitrary-region API

`DiscScaleFrames/LocalChart.lean:151` proves:

    map_continuous
      (parameter : K -> D.gauge.neighborhood) (Continuous parameter)
      (v : K -> X_base) (Continuous v)
      (forall k, D.source (parameter k) (v k) in Q_(parameter k).region)
      : Continuous (fun k => Q_(parameter k).map
          (D.source (parameter k) (v k))).

The theorem is expressly for **any continuous family of regional states**. Its hypothesis is not membership in the auxiliary fixed ball from `exists_local_window`. Thus no missing inference that C's states lie in that particular auxiliary ball is needed.

Fix any positive base scale epsilon_1 <= epsilon_C. Use the already retained `ordinaryFrames` (`DiscScaleFrames/Main.lean:47`) or `trineFrames` (`:67`) at that same face and node. These packets use the exact source maps retained before C; their source-map identities are `ordinaryFrames_source_eq` and `trineFrames_source_eq` in the same file.

On the local scale window, restrict to epsilon <= epsilon_C and write C in the fixed completed source:

    v(epsilon) = D.source(epsilon).symm (x_epsilon).

Its continuity is exactly the coherent correction action's existing phrase “varies continuously under the retained local source identifications.” The local parameter inclusion is continuous. C supplies the regionality hypothesis, and `D.source(epsilon) (v(epsilon)) = x_epsilon` is the continuous-linear-equivalence inverse identity. Therefore `map_continuous` gives continuity of the literal compactified tube maps. The native packing in part 1 has exactly those maps.

Every positive scale admits such a local neighborhood, so these local conclusions give continuity on `(0, epsilon_C]` in the original compact-open topology. No statement at epsilon = 0 is required. The theorem's target is the actual continuous-map space on the compactified square, so the two infinite ends are included. Compact source and metric target identify this with uniform convergence; no exterior truncation is used.

**Adapter accounting:** restrict an existing continuous local family, compose with an existing arbitrary-region map theorem, and apply locality of continuity. Zero new frame family, common-ball premise, weighted norm comparison or analytic regularity assertion.

### Existing acceptance

The accepted packet is `blueprint/evidence/disc-scale-frames-accepted-31c2/acceptance.json`, run `48146402132`, attempt 1, source `7c5437510c8e23d97f8fcff31157587dfa9e7c5c`. Its exhaustive audit explicitly inventories `DiscScaleFrameFamily.map_continuous`, the frame constructors and their source readbacks; the recorded audit has 397 declarations, 152 private declarations, 15 implementation origins and 120 required public heads, with the three standard recursive axioms.

I checked all 16 recorded owned source hashes against the current files. This is reuse of the already accepted theorem, not a new artifact replay or a newly compiled combined C-consumer wrapper.

## 3. Smoothing already has the required uniform physical tube bound

The suspected missing uniform estimate is present in the accepted uniform-frame packet, and it is a bound on the **actual nonlinear physical tube**, not merely on its residual coefficients.

`RetainedJointOriginalDiscWUniformFrames.lean:47` defines `RetainedJointOriginalUniformFrames W`. Its fields at lines 58–59 are:

    ordinaryInverse : OrdinaryPhysicalFibreInverseAt W radius bound
    trineInverse    : forall j, W.TrinePhysicalFibreDifferenceBound j radius bound.

Despite these field names, each records **both** forward and inverse differences. The forward halves are exactly the estimates needed here:

    ||iota(tube(z,w)) - iota(tube(z,v))|| <= L ||w-v||.

For ordinary stages this is `OrdinaryPhysicalFibreInverseAt` in `RetainedJointOriginalDiscWOrdinaryUniformFramePacket.lean:75` and is constructed by `exists_ordinary_fixed_tube_biLipschitz_below` in `RetainedJointOriginalDiscWOrdinaryUniformInverse.lean:41`. It quantifies before every ordinary stage, face, node and positive scale.

For local S the exact definition is `TrinePhysicalFibreDifferenceBound` in `CompletedTrineFaceWAmbientBiLipschitzLiteral.lean:43`; `exists_actual_trine_uniform_physical_fibre_difference_bound` at line 52 constructs one radius and bound before the complete carrier, node and positive scale. The full joint packet retains one common subordinate radius and bound for both branches.

These are physical fibre-coordinate estimates inside the same W. They are unrelated to the unresolved PDE right inverse or its norm obstruction. The forward half alone suffices.

The ordinary physical inclusion `sphereProductInclusion` is an isometry; for local S this is `trineSpatialInclusion_dist` (`TrineSpatialReverseTrace.lean:43`), equivalently `trineSpatialInclusion_isometry`. Thus the displayed ambient difference is precisely the original target distance.

### Exact smallness and map readback

Let r_G > 0 and L > 0 be the retained uniform geometric radius and forward bound. The accepted uniform value theorem `exists_actual_uniform_measured_value_bound` at `RetainedJointOriginalDiscWMeasuredValueControl.lean:62` gives C_V > 0 such that, in either branch,

    ||Q_epsilon.readValue(x_epsilon,z)|| <= C_V ||x_epsilon||

for every physical point z, using W's actual measured source norm. No uniform comparison with an unscaled source is used.

The unchanged coherent C and centre-residual actions give

    ||x_epsilon|| <= 2 M ||F_epsilon(0)|| <= 2 M b_Q(node,epsilon),
    b_Q(node,epsilon) -> 0

for the already fixed node assignment. Fix any requested smoothing size r > 0. Decrease only the scale threshold so that epsilon <= epsilon_C and

    C_V ||x_epsilon|| < r_G,
    L C_V ||x_epsilon|| < r / 2.

For a finite carrier, take the minimum of the finitely many thresholds. The original smoothing statement only requires a threshold per face; the common finite-carrier choice is therefore harmless and stronger. No constant is moved before an unbounded changing node.

Apply the forward tube difference bound at v = 0 and w = `Q_epsilon.readValue x_epsilon z`. `SpatialStripTube.stripMap_eq_tube` (`SpatialStripTube.lean:135`), together with the retained `map_eq` and the measured readValue definition, identifies its two images with the literal physical maps of `Q_epsilon.map x_epsilon` and `Q_epsilon.map 0`. Therefore

    dist(g_epsilon(z), Q_epsilon.map 0(z))
      <= L C_V ||x_epsilon|| < r / 2.

`Q.map_centre` identifies `Q_epsilon.map 0` with exactly `ordinaryPreglue` or `trineFibrePreglue` of the same published face representative, node and scale. The bound holds on the physical closed strip, including both boundary lines. Every compactified point with finite longitudinal coordinate is such a physical point. At each infinite end the two complete chord paths agree exactly by `map_ends`, so their distance is zero. Consequently the required inequality holds on **every point of the compactified square**.

The target predicates contain precisely this conclusion: `IsOrdinaryDiscFaceSmoothing` (`SmoothingOrdinary.lean:73`) and `IsTrineDiscFaceSmoothing` (`SmoothingTrine.lean:54`) require a native strip with those same full ends whose map is pointwise within r of the published preglue. They impose no additional conformal-coordinate, derivative, class or index premise.

This proves the original recovery-smoothing action without a new nonlinear tube estimate. Its future class-addition consumer still owes its class identity at the stated threshold; physical jets and full-building convergence are not inferred from C0 smoothing alone.

### Existing acceptance

`blueprint/evidence/joint-original-disc-uniform-frames.json` already marks the exact joint frame/tube action proved at verified source `86e8c7335d362713da2f0c5b4af56cac511abdc0`, with the precise joint-packet declaration and its source/olean hashes. The corresponding active source review describes the two-sided physical fibre comparison. The current joint packet's bytes match that source hash. I additionally compared the two literal ordinary/trine forward-bound helper files with that Git commit: both are byte-identical.

The value authority is `blueprint/evidence/joint-original-disc-measured-value-control.json`, verified source `b5a05c1c8da45a0f73ac5069be4b417481fc4b6f`. Its cited theorem and current source hash also match. These are existing proof authorities; this referee does not create a new compiler receipt, exhaustive-origin acceptance or fresh full artifact replay. The combined deduction uses the already returned packet fields and existing value theorem.

**Adapter accounting:** specialize the existing forward bound at zero, compose it with the existing measured value estimate and retained correction estimate, shrink thresholds, and read the actual compactified maps. Zero new tube/representative/source construction, nonlinear estimate, gauge choice or coordinate regularity theorem.

## 4. Exact consumer changes and honest ledger

Retire the three records outside the active proof graph and preserve their original records and source references. Pass their existing prerequisites directly through to the surviving consumers:

- `collar-coverage--disc-class-addition` receives the original smoothing prerequisites, including the same C/native recovery children and accepted value/tube controls. Use the explicit smoothing deduction above at the chosen class-neighborhood radius.
- `collar-coverage--disc-physical-jets` receives those same smoothing prerequisites. Its higher-jet convergence remains Open and is not supplied by the C0 argument.
- `collar-coverage--disc-local-fullness` receives the original native-continuity prerequisites and uses the exact local continuity deduction above. Its geometric local-fullness statement remains Open.

The retired native-corrections record has no surviving direct consumer after the other two retirements; its original prerequisites are passed recursively through those replacements. The existing uniform-frame and centre-residual actions are already ancestors of C/value control, so no additional input action is introduced. Preserve them even if direct-arrow transitive deduplication removes a redundant visible arrow.

My independent `check_graph.py` expands those exact existing dependencies from the original baseline. It verifies all three records were Open, no new action or surviving status change, no dangling references or cycle, exact target prerequisite closure, unchanged Conditional guards, and preservation of every prior surviving ancestor for every surviving node. Its resulting count is 768 = 615 + 143 + 10. The optional arrow reduction and combined campaign ledger remain the coordinator's work.

## 5. Limits

These are three eliminated duplicate consequences, not three completed analytic constructions. All deductions keep the same W, C, original positive weight, complete ordinary/base/local-S carriers, full chord paths, fixed node assignment and published fibreDisc representatives. No seed inverse, nonlinear correction, smooth recovery, collar coverage, scale injectivity or value uniqueness is supplied by this report. In particular none of the deductions repairs the separate fixed-node measured-norm inverse obstruction; the relevant unresolved producer stays explicit.

The accepted arbitrary-region continuity theorem and the accepted uniform physical fibre bounds avoid the two actual failure modes in the brief: no unjustified fixed-ball premise and no inference of scale-uniform tube control from mere per-scale smoothness. The source bindings and independent structural output are preserved next to this report.
