# Operator, continuation and quantitative-gluing reuse audit

Status of this lane: **source-only**. The draft is frozen for root integration. This lane made no canonical edits, builds, dependency changes, blueprint changes, Git operations or changes to selected data. Root owns the canonical split, strict checks and exhaustive recursive-axiom audit.

## Accepted component and exact provenance

The useful new component is the `hbounds` argument, lines **138–162**, of `ImplicitFunction.exists_unique_zero_newton_contraction` (enclosing theorem lines 78–163) in:

`PaperLib/Analysis/Calculus/PointwiseImplicit.lean`

at formal-papers revision `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, source SHA-256 `e599ec61adc66a8c7d642256540949af23e1ea8dd2008791f61f6ce6ec66df67`, Apache-2.0. The upper estimate occupies lines 143–149; the lower estimate occupies lines 150–161. The frozen draft's copyright header says 144–178; root has been notified to correct that range to 138–162 when splitting it.

The whole upstream file has only Mathlib imports. The extracted argument itself uses the triangle inequality, a supplied contraction estimate, the fixed-point identity and arithmetic. It uses no PaperLib declaration, TauCeti theorem or `megatheorem`. The canonical adaptation will nevertheless reuse the project's existing `ParametricNewton` API instead of reproving its contraction bound. Thus its actual local import closure includes the current pinned TauCeti dependencies of that API. The full static closure and source hashes are in `dependency-closure.json`; `provenance.json` records the source snapshot and selected candidates. Static source inspection is not a recursive-axiom audit.

The upper fixed-point bound is already available in Mathlib as `ContractingWith.dist_inequality` and `ContractingWith.dist_le_of_fixedPoint`; the useful adaptation is the convenient **two-sided residual-distance statement on the retained inverse slice**, with an exact native application. This report does not claim that both halves were absent from the existing libraries.

## Frozen draft and same-witness contract

`RetainedCorrectionResidualStability.lean` contains four theorem heads, intended for root to split into a small attributed import module and a native consumer module:

1. `JainFirst.PaperLib.norm_sub_slice_zero_bounds`.
2. `JainFirst.Pairwise.NativeRestoredStage.RestoredStageCorrectionData.residual_stability`.
3. `JainFirst.Pairwise.NativeRestoredStage.tendsto_retainedTrial_sub_correction_of_residual`.
4. `JainFirst.Pairwise.NativeRestoredStage.eventually_retainedTrial_physical_displacement_of_residual`.

For `D Q = id`, the existing native Picard map, a supplied zero `x` and trial point `y` **both in `range Q` and in the same radius-r ball**, the first theorem gives

`(2/3) * ‖Q (f y)‖ ≤ ‖x - y‖ ≤ 2 * ‖Q (f y)‖`.

It uses the same quadratic remainder bound and `4 M K r ≤ 1` as the existing Newton theorem. It does not construct an implicit function or select a zero. The radius is not enlarged. The lower bound controls the preconditioned residual `Q (f y)`, not the raw residual `f y`. Dropping the range-Q premise would be false in the presence of a kernel.

The second theorem consumes the **actual supplied** `RestoredStageCorrectionData B M r rate amplitude`. It uses that packet's `inverse`, `inverse_eq`, `inverse_norm`, `correction`, `correction_ball`, `correction_range` and `equation_zero`. Its hypotheses explicitly retain:

- `RemainderEstimateAt G φ B ρ K` for the identical `B.nativeChart.sectionMap`;
- `0 ≤ K`, `r ≤ ρ` and `4 M K r ≤ 1`;
- the trial point in the original radius-r ball and in that packet's inverse range.

The packet alone does **not** imply this result: it stores neither the quadratic bound nor Newton smallness. In particular a `withBounds` enlargement of `r` cannot be used unless these same-radius premises are independently supplied. Its upper bound is `‖C.correction - y‖ ≤ 2 M ‖B.nativeChart.sectionMap y‖`.

The third theorem fixes one original `RetainedFrames W`, its original weight and full endpoints, but allows its actual source spaces to vary with the supplied neck lengths. For supplied packets `C i` and trial points `y i` in those same inverse slices, vanishing **literal restored section residuals** imply `‖(C i).correction - y i‖ → 0`. No continuity of `Q i` in operator norm or any other topology is assumed. The finite uniform bounds `M,r,ρ,K` and same-map estimates are explicit hypotheses.

The fourth theorem is a concrete native recovery use: with neck lengths tending to infinity and the supplied positive correction rate, the existing `tendsto_retainedStageCorrection_norm` and the new comparison bound imply `‖y i‖ → 0`; `retainedFrames_uniform_physical_displacement` then gives uniform displacement tending to zero from the **same literal physical preglue on the whole closed strip**. The trial maps need not solve the equation. They remain the original tube maps of the supplied states, and no new chart, correction, inverse, frame, weight or endpoint is chosen.

## Concrete consumers and limits

The immediate existing consumers are:

- `JainFirst/Pairwise/NativeRestoredStageCorrection.lean:66` (`RestoredStageCorrectionData`) and `:193` (`tendsto_retainedStageCorrection_norm`);
- `JainFirst/Unconditional/StageGluing/Nonlinear/Interfaces.lean:116` (`RemainderEstimateAt`);
- `JainFirst/Unconditional/StageGluing/Nonlinear/ConsumerFit.lean:47` (`exists_zero_of_remainderEstimateAt`), whose exact quadratic/radius conditions are reused;
- `JainFirst/Pairwise/NativeRestoredStageDisplacement.lean:135` (`retainedFrames_uniform_physical_displacement`), the final concrete geometric readout.

The estimate supplies quantitative comparison support for `collar-coverage`, `gluing-uniqueness`, `collar-coverage--sobolev-frame-realizations` and `collar-coverage--parameter-full-convergence`. It replaces a residual-to-distance proof once a nearby state has been represented in the existing weighted chart and phase slice. It **does not discharge any of those actions**. The following remain geometric work:

- representing every nearby native solution in the same chart and inverse slice, including its reparametrization/phase;
- comparing distinct neck parameters or different slices;
- covering a neighborhood of a broken or disc face;
- a homeomorphic collar, parameter convergence iff native `FullConverge`, and coherent overlaps;
- higher derivative convergence and total energy/class identities for arbitrary trial maps;
- all continuation or minimal-disc preglue constructions and their actual nonlinear estimates.

For a trial state already known to be an exact zero in the same slice and ball, the record's existing `unique_in_range` already gives equality; that is not claimed as new. The added value is quantitative comparison for approximate states, and its varying-source native convergence consequence.

## Broader audit: five perspectives

### 1. Exact gauge identity, including derivative and Hamiltonian terms

Upstream `TauCeti.linearCROperator_gauge_equiv` in `Geometry/Symplectic/LinearCauchyRiemann.lean:1217` is a valid proof component for a real-differentiable complex-linear pointwise gauge. It keeps the derivative-of-gauge term. A Mathlib-only port of its algebra is feasible by extracting `dbarAt`, conjugate-linearity, the operator/gauge definitions and the product rule. It does not itself transport the original Hamiltonian linearization or moving boundary planes.

**Disposition: use the already implemented native bridge.** Current local `BaseCorrection/Onto/Residual.lean:299` proves `tubeResidualH_derivative_conjugate`; `ResidualForcing.lean` identifies the original Hamiltonian forcing. `ChartTubeH.lean` reads the real tube derivative. `Bridge.lean:63` proves `surjective_of_actualStripStateRegular_of_realTube`, and `Base.lean:140` instantiates `baseSectionOnto`. No generic complex-gauge port was added because it would replace none of this native work. These are other sessions' sources and were read only.

### 2. Bounded target multiplier and dense-core transfer

`CylindricalRegularity/Conjugacy/Transfer.lean:55` already supplies `surjective_of_denseSpan_intertwining_of_isFredholm`, and `:74` supplies `surjective_operatorMultiplication_of_rightInverse`. `BaseCorrection/Onto/BridgeSupport.lean:112` constructs `exists_vertical_gauge` from the exact realized vertical maps and their two-sided bounds. `Bridge.lean` uses compact-core transport and those target operators.

**Disposition: reuse local results.** The chosen route requires no globally bounded source Sobolev isomorphism; the lack of a global gauge-derivative bound is not silently replaced by such an assumption. PaperLib's general Fredholm or gauge results do not improve this already concrete transfer.

### 3. Fredholm, index, spectral and gluing transport

Broader sources inspected include `Analysis/Fredholm/SchurReduction.lean`, `ContinuityMethod.lean`, `SemiFredholmPath.lean`, `Analysis/FunctionalSpaces/FredholmStructure.lean`, `Geometry/Symplectic/HamiltonianFloer.lean` and the cylinder/complex-calculus sources. These provide Schur-complement identities, method-of-continuity wrappers, finite-dimensional invariants, or Hamiltonian-Floer algebra. None constructs the full original weighted continuation state operator with its moving boundary tracks.

The precise available local maps are:

- `TauCeti/Analysis/Fredholm/Stabilization.lean:56`: `ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`.
- `TauCeti/Analysis/Fredholm/Parametric.lean:593`: `ContinuousLinearMap.index_coprod`.
- `HamiltonianImageContinuationWeightedParameter.lean:143,155`: the literal `continuationStateFamilyLinearization` and its simultaneous derivative; it is the coproduct of the supplied state block and the actual finite Hamiltonian columns. A new wrapper for the two TauCeti facts would add no missing mathematics.
- `Native/StripAnalysis/FibreGaugeConjugacy.lean:35`: `stripJetOperator_intertwines_fibreMap`; `FibreGaugeIndex.lean:101`: `fredholm_index_stripJetOperator_of_fibreGauge`.
- `Native/StripAnalysis/VariablePrincipalFredholm.lean:172`: `isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight`, requiring the exact symbol, compatible variable principal part, actual smooth boundary spanning fields, decaying zeroth term, end local frames and inverses at the retained weight.
- `Native/StripAnalysis/StripEuclideanMovingBoundaryIndex.lean:35`: `exists_index_stripEuclidean_of_movingBoundary`, requiring actual projector/derivative decay and Fredholmness of the literal constant-principal moving-plane operator.

**Disposition: reuse these APIs after native attachment.** `continuation-analysis--fredholm`, `continuation-analysis--parameter-fredholm`, `continuation-analysis--parameter-index` and `cylindrical-comparison--actual-index-attachment` remain open at their geometric full-operator applications. The finite-dimensional parameter extension must be applied to the literal state block, with actual geometric parameters counted; ordinary strip translation cannot be substituted or subtracted.

### 4. Parametric nonlinear regularity and topology

PaperLib `ParametricImplicit`, `PointwiseImplicit`, `UniformImplicit` and `ImplicitSensitivity` were examined. The full implicit theorems impose invertibility of a state derivative and operator-norm continuity of the relevant derivative map, or joint differentiability, on a fixed Banach-space neighborhood. They do not construct the moving native weighted completions. Their generic existence/smoothness parts duplicate existing project APIs and were not imported.

`Unconditional/Gluing/StrongParametricNewton.lean:70` already provides `exists_continuous_sliceZero_of_strong`; its strong topology and uniform bounds are appropriate for translated `Lᵖ` inverses. `continuous_neumannRightInverse_apply` supplies the strongly continuous Neumann correction. These should be retained for `gluing-smoothness--proper-stage-spliced-source-identifications` and any later continuous collar work. The accepted residual estimate is pointwise and therefore introduces no operator-norm continuity assumption.

For actual continuation sections, `HamiltonianImageContinuationTrineNativeSection.lean:118` consumes a bound `hB` for the first derivative of the **geometric feature map** `trineSpatialResidualFeatureMap u.map T`, not just `u.map`. `ContinuationEndJets/ConsumerFit.lean:116` gives the map-side ambient first-jet bound. The selected `StripProductTransport` bounds, full-product tube construction and moving-boundary attachment remain necessary. `HamiltonianImageContinuationWeightedChain.lean` and `WeightedSection.lean` already give the exact native coefficient/residual identities once those data are realized. `NemytskiiContinuousMap` works in continuous-function sup norms on a compact domain; its `toLp` conclusions do not turn an arbitrary noncompact-strip `Lp` norm into a valid nonlinear source norm. Its needed bounded-composition machinery already underlies the local spatial section API.

### 5. Moving collars, smaller components and rejected near-matches

The upstream `WeinsteinLagrangianNeighborhood` theorem concerns a compact boundaryless embedded Lagrangian and constructs a symplectic neighborhood. It does not supply the required same-family noncompact moving boundary collar, fixed end faces, or literal continuation residual transformation. `LagrangianNeighborhood` supplies local cotangent coordinates and adapted potentials; it likewise does not implement that global retained construction.

`ContinuationPlanarCollar.lean` already constructs the literal projected planar collar and its uniform area bound. The full-product action `cylindrical-continuation-energy--fixed-boundary-collar` additionally needs the other factors and the specified fixed Lagrangian boundary. Importing either upstream neighborhood theorem does not remove that work without a concrete retained collar construction.

Upstream `CurveRegularity` and `BeurlingBootstrap` develop local pseudoholomorphic/Beltrami regularity. Their unperturbed interior statements do not directly provide the actual Hamiltonian-forced, moving-Lagrangian-boundary continuation regularity and weighted end identifications. `CylinderEstimates` concerns its specific finite-dimensional Hamiltonian/minimax setup, not the native strip completion. These remain source references only. The accepted `PointwiseImplicit` proof component is the only inspected operator-lane component that was both small and useful at an exact current native consumer without replacing the selected geometric data.

## Verification handoff

Root was given the frozen one-file draft and notified of the attribution-range correction. Root plans the split into `JainFirst/Imports/PaperLib/NewtonResidual.lean` and `JainFirst/Pairwise/NativeRestoredStageResidualStability.lean`. Acceptance requires strict checks of the canonical files and an exhaustive origin/public-head/recursive-axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, followed by the independent consumer review. No blueprint status should change from this supporting estimate.
