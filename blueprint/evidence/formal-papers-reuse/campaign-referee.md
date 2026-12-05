# Independent PaperLib campaign referee

Status: **ESTABLISHED for the four narrowly stated residual-comparison results, on source-level mathematical review and the coordinator's inspected strict/audit evidence. GAP for the remaining native constructions.** This referee ran no Lean build, Git command, network request, or subagent during this campaign, and changed only this referee directory. The supplied upstream revision is `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`.

The initial proposition “no useful addition beyond chart cocycles” was successfully falsified. The two-sided estimate extracted from `ImplicitFunction.exists_unique_zero_newton_contraction` has a small, useful adaptation to the existing right-inverse slice and an actual retained-correction consumer. This does not imply that another theorem was needed for exact-zero uniqueness: that already follows from the correction packet's `unique_in_range`. The added value is comparison of **approximate** states, including varying-source norm convergence and a physical displacement consequence.

No mathematical must-fix issue remains in the reviewed canonical implementation. The campaign must retain its qualified scope: the survey is of the 108 active remaining actions and the inspected candidate families. It does not certify that every one of PaperLib's modules has no other useful lemma, or that those 108 actions are complete.

## Full 108-action coverage check

The referee independently read all 108 statements, checked the full snapshot records against the active graph, and checked every listed local source path. The frozen snapshot has 98 Open and 10 Conditional actions. Its SHA-256 is `d9958b3a19724d4f98a48cd0d8232efc7a880f5a8b19dd6b1e6f55e6e203f2e4`.

The independent checker is `check_coverage.py`. It checks exact full-record equality with all current Open/Conditional graph nodes, unique IDs, all local paths, the frontier decision row set, and nonempty decision evidence. Focused-lane overlaps are allowed, and neck rows explicitly marked routed/not re-audited are not counted as independent source audits.

The specialist matrix, including the coordinator's final locator-corrected copy `integration/matrix-validated.json`, passes this independent check: exactly 108 unique rows, no missing/extra/duplicate actions, no contract/evidence/file/group drift, no missing local consumer/support files, and no empty required decision fields. Its disposition counts are 86 native-construction, 20 already-local, 1 useful-adapter and 1 mismatch. `coverage_result.json` binds that final checked copy to SHA-256 `84876e84d3ef63793e1e0ef88066bfa1579850862cf0fc377c8759c4379b99f1`. I also read all 108 assessments, rather than treating nonempty fields as mathematical verification. “Already-local” denotes an existing general implication; its missing native hypotheses remain explicit. “Useful-adapter” is supporting work and closes no action.

The earlier coordinator checkpoint separately passes ID/field consistency, recorded as `is_checkpoint=true` in `coverage-checkpoint.json`; it is superseded by the specialist matrix. The checkpoint's coarse candidate families must not be used as the final per-action review.

## Accepted residual estimate: independent derivation and domains

Upstream `PaperLib/Analysis/Calculus/PointwiseImplicit.lean:78` assumes a continuous linear equivalence and constructs a zero by contraction. Its internal `hbounds` proof at lines 138–162 only needs a supplied fixed point, the half-contraction estimate, and the residual identity. Extracting that proof component avoids the unnecessary global inverse and fresh zero selection.

For `D Q = id`, let `Φ(y) = -Q(f(y)-D(y))`. A supplied zero `x` in `range Q` satisfies `Φ(x)=x`. A trial point `y` in the same range satisfies `Φ(y)-y=-Q(f(y))`. On the same radius-r ball, the existing quadratic remainder bound and `4 M K r ≤ 1` give `‖Φ(x)-Φ(y)‖ ≤ ‖x-y‖/2`. The triangle inequality in its two directions gives exactly

`(2/3) ‖Q(f(y))‖ ≤ ‖x-y‖ ≤ 2 ‖Q(f(y))‖`.

Both slice memberships matter. With `X=ℝ²`, `Y=ℝ`, `f(u,v)=D(u,v)=u`, and `Q(t)=(t,0)`, the zero `(0,0)` and trial `(0,1/2)` have zero residual but positive distance. Reversing their roles also disproves dropping the supplied zero's slice condition. All other quadratic/smallness premises hold with `K=0`, `M=1`, `r=1`. This is a genuine missing-direction counterexample, not a continuity objection.

The generic theorem needs no completeness or differentiability assumption because the zero and remainder estimate are supplied. It also handles a degenerate radius or zero-dimensional target; it makes no existence claim. The lower bound is for the **preconditioned residual** `Q(f(y))`, not the raw residual.

`finite_residual_check.py` independently checks 5,207 exact-rational quadratic-slice cases, including zero-radius cases, and 2,601 abstract half-contraction cases. It exhibits both sharp abstract constants and the two off-slice counterexamples. `finite_residual_result.json` records PASS. These are finite sanity checks, not a proof or a Lean receipt.

### The three native consumers

1. `NativeRestoredStageResidualStability.lean:55`, `RestoredStageCorrectionData.residual_stability`, consumes the supplied packet's exact inverse and exact correction. `Nonlinear/Interfaces.lean:116` defines `RemainderEstimateAt` using **the same** `B.nativeChart.sectionMap` and its actual derivative at zero; these match `C.inverse_eq`. Restricting its radius-ρ estimate to radius r uses the explicit `r ≤ ρ`. The packet does not contain the quadratic estimate or `4 M K r ≤ 1`, so both remain explicit. Its operator norm bound yields the valid upper bound `2 M ‖sectionMap(y)‖`. Enlarging a packet's bounds does not enlarge the theorem's valid radius without re-establishing these hypotheses.
2. At line 82, `tendsto_retainedTrial_sub_correction_of_residual` fixes the original retained frames and weight while permitting the actual completed source type to depend on each neck. The conclusion compares scalar norms in each such type. It therefore needs neither an identification between distinct sources nor continuity of the inverse family. Uniform M and the same-map estimates are explicit. It does not select packets or trial points. Neck lengths need not tend to infinity for this comparison alone.
3. At line 105, `eventually_retainedTrial_physical_displacement_of_residual` adds diverging neck lengths and a positive correction decay rate. The preceding comparison plus `NativeRestoredStageCorrection.lean:193` gives `‖y_i‖→0`. The exact region inclusion comes from `hEstimate.1` and `r≤ρ`. `NativeRestoredStageDisplacement.lean:137` then gives uniform displacement from the **same literal preglue**, simultaneously at every point of the **whole closed strip**. The result is not merely on compact interior windows. It says nothing about jets, native equation satisfaction of the trials, classes, energies, or `FullConverge`.

All three consumers retain the same frames, original weight, endpoint data, source planes, inverse, and selected correction. They do not compare different necks' solutions in one common norm, choose a new gauge, or construct coordinates for an arbitrary nearby native solution.

## Independent attempts to find additional useful reuse

The following checks deliberately considered smaller proof components and different upstream fields, rather than rejecting whole modules from their names or strongest hypotheses.

### 1. Nonlinear calculus and finite-parameter operators

The accepted Newton extraction demonstrates that a full theorem's invertibility hypothesis can be avoided when only its comparison argument is needed. Conversely, upstream `PointwiseImplicit` still requires operator-norm continuity of the vertical derivative for its full parametric implicit theorem; pointwise continuity in the horizontal parameter does not remove that requirement. The local `StrongParametricNewton` route is better suited to strongly continuous translated inverses.

`PaperLib/Analysis/Sobolev/NemytskiiOperator.lean:748` proves a scalar multivariate C¹ weak chain rule with a globally bounded derivative; its W1p composition theorem at line 761 additionally requires finite source measure or `g(0)=0`. These are useful theorems, but they do not supply joint C∞ regularity of the actual retained weighted section or its moving boundary realization. Local `BoundedOpenComposition`, `CompactRangeSuperposition`, `SpatialJetSection`, and `RelativeJetSection` already address those completed coefficient maps. A new scalar chain-rule import would not remove the remaining native tube or uniform-jet bounds.

Finite-parameter index arithmetic is also already available: local TauCeti `Analysis/Fredholm/Parametric.lean:593`, `index_coprod`, needs finite-dimensional kernel/cokernel and parameter space, and does **not** require surjectivity of the extension. `HamiltonianImageContinuationWeightedParameter.lean:143,155` constructs the exact state-plus-column derivative. The remaining parameter-index action is attachment to the actual homotopy derivative and its genuine geometric parameters. A generic extra index wrapper would duplicate existing arithmetic.

### 2. Gauge transport without a false global-isomorphism requirement

The selected route at `CylindricalRegularity/Conjugacy/Transfer.lean:55` uses an onto source operator, a bounded onto **target** map, closed range supplied by Fredholmness, and exact range intertwining on a dense core. It does not require a globally bounded isomorphism between the two completed source spaces.

The actual Hamiltonian derivative identity is already present in `BaseCorrection/Onto/Residual.lean:299`: `tubeResidualH_derivative_conjugate` retains the Hamiltonian field, the same physical map and variation field near the point, actual zero, and actual tube derivatives. A general complex-linear gauge product-rule theorem may be useful in other contexts, but it does not replace this concrete attachment. This finding supports reuse of the existing dense-core bridge, not rejection on the basis of an unnecessary global Sobolev gauge bound. These concurrent local modules were inspected as source, not rebuilt by the referee.

One publication qualification was requested, accepted and verified in `blueprint/evidence/formal-papers-reuse/frontier-report.md`: the raw frontier report's broad “Gauge/index transport assumes ... equivalences” bullet now refers specifically to the reviewed upstream `Antidual.index_eq_of_comp_eq`, whose two equivalence hypotheses were checked at line 207. The publication explicitly preserves the preceding local dense-core alternative without a global source-space isomorphism. The raw report is retained as provenance; its broad wording is superseded by this correction.

### 3. Neck estimates and compactness

The exact full-annulus hypotheses were checked. `NeckAnalysis.lean:241` assumes the unperturbed CR equation on the full closed annulus and proves energy decay. Its oscillation theorem at line 425 separately requires C³, `4a≤b`, the supplied small-energy mean-value inequality, and small energy. `ManifoldNeck.lean:392` uses the enlarged open annulus `a/2<|z-z₀|<2b`, integrability/small area, and a basepoint in the selected chart's inner ball.

These are not estimates for a cutoff preglue merely because it was assembled from holomorphic components. Its cutoff terms create the residual. Local `BubbleHalfAnnulusEnergy.lean:63,141,214` instead treats the actual half-annulus, source-dependent structure, real-edge derivatives, and isotropic boundary data. Its boundary decay constant is not silently the full-annulus constant. The same-disc plumbing, Hamiltonian restoration, cutoff/Jacobian terms and retained weighted target norm remain the native attachment.

`GromovCompactness.lean:312` has compact **boundaryless** source and target, a fixed tame structure, sphere bubbles and compact-open convergence away from a finite set. Its total area statement is an inequality. It does not prove native strip ends, boundary-disc bubbles, all physical jets, exact energy/class conservation, or original `FullConverge`. The native half-annulus and selected-concentration machinery is already closer. This is a hypothesis/conclusion mismatch, not a claim that closed-source Gromov compactness is useless mathematics.

### 4. Topology, collars and existing chart use

`Topology/Covering/ProperHomeomorph.lean:126` can turn an actual proper local homeomorphism from a Hausdorff path-connected source to a simply connected target into a homeomorphism. It could be useful after those premises are available. The local `TrineHeightGluingProperness.lean:112,127` proves neck escape from compact sets and nonconvergence to an unbroken point; this alone is not full `IsProperMap` on the gluing parameter domain or local homeomorphism/coverage.

`BoundaryCollarDouble.lean:472` assumes an already constructed Hausdorff manifold with compact boundary. Using it to prove that the desired compactification has a manifold boundary would reverse the dependency. Its existential collar also does not identify the same chosen physical correction map.

The previously imported exact transition source/cocycle is already used by the concurrently landed `NativeSelectedStageObservedCocycle.lean:40`. Its smoothness and `EqOn` conclusions hold on the exact composite source; the middle inverse cancellation is justified there. The coordinate spaces can differ, the represented quotient is the same, and no global total-function equality or new representative is asserted. This is actual landed reuse, not another proposed wrapper. It constructs neither coverage nor a collar.

### 5. Planar rigidity and retained-family quantifiers

Upstream `Subharmonic/Core/MaximumPrinciple.lean:409` requires a bounded open domain, subharmonicity, upper semicontinuity/finite values on the closure and the actual boundary bound. Its strong theorem at line 500 requires an attained interior global maximum. Neither creates the native projection equation or a member's exact exterior/end readback.

Local `NativePlanarRigidity.lean:158` directly derives constancy of the compactified projection of the actual Floer strip from a constant lower boundary, actual complex-structure intertwining and projected Hamiltonian vanishing. Its more primitive compactified theorem is at line 136. The remaining end-family/window actions quantify over all retained parameters and member selections. Their missing common readback/alignment data cannot be replaced by proving the identity theorem once more or applying a seed-datum result to all members.

### 6. Homological algebra, parity and whole-carrier finiteness

`Algebra/Homology/Perturbation.lean:668` proves a homology equivalence for a supplied `LinearSpecialContraction`, a square-zero perturbed differential and invertibility of `1+δh`. It is not a constructor of the native continuation maps, actual weighted boundary identity, or their homotopy. Local `EdgeReplacement.lean:18–49` already gives the exact `ChainRetract` and acyclicity transfer needed by the graph proof. A homological perturbation import would leave the native i,p,h and boundary-count construction unchanged.

The mod-two compact-one-manifold argument is also already reusable: `EvaluationCobordism.lean:29` derives finite equal counts from a supplied genuine compact Hausdorff one-manifold and a boundary equivalence, using TauCeti's boundary parity theorem. This does not construct that compactification or identify its actual boundary multiplicities. Similarly `NativeInterface/V2/Boundary.lean:535` derives whole-carrier rigid finiteness from finite realized classes and finite fibres. Compactness or finiteness of a selected collection is not sufficient for the required entire native carrier. These are actual missing premises, not missing finite-set algebra.

Additional final-matrix spot checks confirm that `HamiltonianFloer.lean:205,379` really requires `diff_sq` and the continuation maps/chain identities/homotopies as record fields. Its line 161 Hofer sandwich concerns periodic vector-space cylinders and explicitly supplied action limits. `JHolomorphicGromov.lean:632` is arithmetic for a defined formal index, not an operator-index attachment. The parameter Sard theorem at `Geometry/Manifold/ParametricTransversality.lean:197` has finite-dimensional source, state and target section variables. In `SymplecticFloer/ArnoldConjecture.lean`, the advertised canonical-megatheorem and general-field corollary sections are empty; they cannot supply a missing general theorem or evidence of an axiom dependency. These exact distinctions in the specialist report are supported.

### 7. Same selected witnesses and honest scope

The disc-face index implication is already at `Unconditional/DiscFaceIndex/Main.lean:64,74`: it consumes the same smoothing family, same attached lower/upper disc, exact original class addition, and a nonempty stage. A new generic Fredholm gluing theorem does not prove that class identity or create the smoothing. Two-strip class addition cannot be relabelled as disc-face class addition. The same restriction applies to choosing concentration profiles, end members, weights and collar maps independently at different steps.

### 8. The direct graph-theorem candidate

I also checked the near-exact target match `Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean`. At line 350, `JainUnitVectorFlowConjecture` is a **definition of a proposition**. Its universe-polymorphic existence theorems at lines 371 and 380 explicitly assume `hJ : JainUnitVectorFlowConjecture`; they do not prove the conjecture. The unconditional existence theorem at line 252 requires `G.IsEven`, which does not hold for general bridgeless cubic graphs. The file's orientation/isomorphism transport and sphere-valued reformulation are legitimate tools, but cannot supply the missing general existence proof for local `Graph.lean:89`, `JainFirstConjecture`. A future interoperability adapter would not advance the active native proof. This conclusion comes from the actual signatures, not the words “conjecture” or “proved under standard axioms” in documentation.

## Source trust, build evidence and final hashes

The focused reports correctly label static source-marker scans as source-only. Absence of the strings `axiom`, `sorry`, `admit`, or `megatheorem` is not recursive axiom acceptance; generated declarations and dependencies matter. Nor does an upstream megatheorem mechanism disqualify an independently extracted elementary argument. The new implementation has a concrete local recursive-axiom check.

I inspected `NativeRestoredStageResidualStabilityAudit.lean` and `integration/strict-audit.txt`. The audit inventories actual originating declarations, imports both public and all declarations, checks four required public theorem heads and their kinds, and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`. The output contains **8 originating declarations: 4 required theorem heads, 3 private generated proofs, and 1 instance**, across two implementation modules. Its real two-dimensional off-slice example also compiles according to the coordinator's strict receipt. The coordinator reports all five scoped strict builds passed; this referee did not rerun them or substitute source text for that receipt.

An independent consistency check of `integration/receipt-draft.json` passed: all five receipt rows have exit code zero and the strict flag, their source and manifest hashes match current bytes, overlapping direct-import artifact hashes agree with their producer receipts, and all eight logged audit rows match the receipt. `receipt-consistency.json` records that check. This checks the provided evidence and its source binding; it does not rehash compiled binaries or constitute a separate build.

Reviewed final canonical source hashes:

| Source | SHA-256 |
|---|---|
| `JainFirst/Imports/PaperLib/NewtonResidual.lean` | `52d58e8a617e31dc3b6977b1c4fd9aaeff31a236169cbcdbba11caae001a201b` |
| `JainFirst/Pairwise/NativeRestoredStageResidualStability.lean` | `21b3a6bafc9722c4b58f56f4893b8e878031de53e191737b1fc1cab466948908` |
| `JainFirst/Pairwise/NativeRestoredStageResidualStabilityAudit.lean` | `72ba5b4a6db6198e37a283bd4a3507f90734475884e611a2995ebd70a554b097` |
| Upstream `PaperLib/Analysis/Calculus/PointwiseImplicit.lean` | `e599ec61adc66a8c7d642256540949af23e1ea8dd2008791f61f6ce6ec66df67` |

`source-fingerprints.json` records 36 independently spot-checked source snapshots. The observed-cocycle source hash is `40757992844850f13fcb97d9fd4b2a01796e64a7baeec3d12e743e4da7e32c43`; it is a concurrent landed contribution outside this new build scope. The inspected audit-log hash is `c2b8fc2ef33501940f4788d0da177167f0eda4df26b59239b79d63b050db7ca2`.

## Referee disposition

**Accept** the small attributed Newton proof adaptation and its three exact consumers, conditional on preserving the reviewed source/artifact binding in the coordinator's final receipt. **Accept** the focused lanes' decisions to reuse existing native/local APIs where their actual hypotheses fit; do not turn those decisions into a global impossibility claim about PaperLib. **Keep the remaining actions open/conditional as recorded.** The support estimate supplies no new chart coverage, collar, minimal-disc preglue, continuation family, native compactification or graph-theorem conclusion.
