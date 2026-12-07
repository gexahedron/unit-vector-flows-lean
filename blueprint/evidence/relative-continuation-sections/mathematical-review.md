# Mathematical and original-contract review: relative continuation sections

## Assessment and scope

The eleven-module section stage, together with the reviewed twelfth compact-coefficient module, makes a substantive reduction of the original relative-continuation problem. The section stage identifies the derivative of the same selected nonlinear family, constructs the actual moving-boundary tube, proves the local coefficient tail condition from the original data and geometry, and applies finite-dimensional Fredholm stabilization to the resulting state-plus-neck derivative. The additive coefficient module constructs the compact family's actual coefficient functions from a retained physical finite-readout witness. These results do **not** close the original parameter-sections, parameter-fredholm, or parameter-index actions.

The remaining geometric and analytic inputs are explicit: existence of the retained finite-readout/domain witness for every required compact chart; construction of the moving family's jointly smooth coefficient realization; the appropriate native reference chart and relative zero correspondence; and Fredholmness of the same native state block. The index/Maslov attachment, global relative regular selection, and compactification/gluing applications are separate obligations.

This is a mathematical and source-contract review by the open_actions_audit subagent. That reviewer authored the MovingClock and MovingTube modules and separately reviewed the other contributors' modules; it is not an independent kernel audit of its own code. Compiler and axiom evidence are recorded separately. Acceptance of the complete twelve-implementation snapshot was pending at this source-review update.

## Reviewed source identity

The reviewed implementation base was published at [cb8f47c6db85ea8a1d3bb204c789496c9f290031](https://github.com/gexahedron/unit-vector-flows-lean/commit/cb8f47c6db85ea8a1d3bb204c789496c9f290031). The current table includes a one-term Moving repair: the canonical state/parameter NormedSpace dictionary is constructed inline in the first public ContDiffOn result, avoiding a direct reference to a private declaration in that signature. Reverting only this dictionary term reproduces the preceding reviewed Moving hash exactly. The next immutable publication pin will be assigned after this review. The previous repaired source and report were published at [2b771d09e703acc9361d3e4c7d317a525b39ff4a](https://github.com/gexahedron/unit-vector-flows-lean/commit/2b771d09e703acc9361d3e4c7d317a525b39ff4a); the earlier eleven-module stage was [27421c6ad439613896cf7ee48627539b73fce37c](https://github.com/gexahedron/unit-vector-flows-lean/commit/27421c6ad439613896cf7ee48627539b73fce37c). The table identifies the reviewed implementation bytes. Accepted compiler and axiom-audit evidence must be pinned separately.

The corrections preserve the intended mathematical statements. Every closed-strip reference in the new Pairwise attachments is explicitly the native `Floer.closedStrip`. This resolves a namespace shadow: another Pairwise definition describes the same set as a product, whereas the native definition uses membership of the second coordinate. The distinction matters for literal native API matching. MovingClock no longer exposes the real-number implementation as a workaround for that shadow; its joint-smoothness compositions have explicit inner functions. Its parameter chain rule, endpoint rewrites, and pointwise map extensionality retain their prior statements.

Tube, Compact, Moving, MovingFreeze, and CompactCoefficients use parameterized target/model/fibre notation to preserve the original finite index type in variable headers. The failure and this syntax repair were reproduced in a strict, axiom-free core-only Lean probe. Compact and Moving reduce their outer definition lets before the proofs, type the joint derivative against the same section and state operator, and transport the composed derivative by an exact continuous-linear-map equality. The original Hilbert parameter is still fixed in the real-neck restriction. Their coefficient-freezing statements omit unused typeclass inputs, and their direct real-number imports expose the order operations used by those proofs; no mathematical premises are added. The latest Compact repair constructs a private manifold instance on the identical target and sphere-product model: the dimension-three Euclidean sphere is analytic, hence smooth, and the finite product inherits that smooth structure. This reproduces the existing construction in [CompactPairs](../../../JainFirst/Unconditional/ContinuationData/CompactPairs.lean), avoiding an instance-search timeout at the native-principal-coefficient binder. It adds no hypothesis, target, chart, or public required theorem; the exhaustive origin audit must still cover the private instance.

GaugeLocal uses explicitly typed derivative congruences, actual inverse-frame equations, and ordinary congruence of the complete residual expression, avoiding failed rewrites through dependent tangent-space types. It directly exposes the manifold module defining the tangent-space cast used by those conversions. The latest strict diagnostics accepted those congruence steps. The current source binds the native complex structure and Hamiltonian vector as local functions valued in E →L[ℝ] E and E, following the accepted WeightedChain proof pattern so the complete residual uses model-space addition and subtraction. It omits the unused manifold instance only in the frame-identity lemma and retains the instance required by the actual continuation datum and zeroth coefficient in the second lemma. An earlier separate Mathlib probe was resource-killed with empty diagnostics, so it provides no acceptance evidence. Family has only end-of-file whitespace cleanup. The hashes below identify all reviewed current bytes independently of local Git HEAD; complete strict acceptance remains pending.

CompactCoefficients now explicitly types the smoothness order as ℕ∞ω and stages the original domain-membership proof before extracting vertical injectivity. Its selected data, coefficients, background jet, original radius, and two tails equal to the original Dminus are unchanged. The bounded-length application explicitly names those same tails and the same radius |T₀| + 2. These are elaboration repairs without new hypotheses or relaxed resource limits.

Moving retains the same relativeMovingTube, translatedData, parameter-dependent frame, original weighted domain and target, and fixed-Hilbert-parameter real-neck restriction. The latest direct imports expose Lp.operatorMultiplication and SpatialStripTube.spatialRelativeSection, the two remaining definition bodies named by the compiler. Its private local state/product instances are exactly [Mathlib's canonical Submodule.normedSpace and Prod.normedSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Basic.lean), retaining the original restricted norm, scalar action, and product norm. The private fixedPerturbation_hasFDerivAt lemma proves the same affine inclusion and chain rule in abstract normed spaces, then specializes to the unchanged Ψ, L, and Bparam. The two instance declarations and helper theorem must be covered by the exhaustive private/generated origin audit. The latest one-term change builds that same dictionary inline from the public Submodule.normedSpace and Prod.normedSpace constructors in the first ContDiffOn clause. This avoids naming the private helper in a public signature; its argument position was checked against the exact pinned ContDiffOn binder order. The function, smoothness order, domain, and target remain identical. No hypothesis, public required head, resource limit, or proof-acceptance gate is changed; raw-error printing remains diagnostic only.

All implementation files below are in JainFirst/Pairwise.

| File | Reviewed SHA256 |
|---|---|
| [NativeRelativeContinuationSectionGerm.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGerm.lean) | 785f1a70f20739a63007a4876f76f2576924a8da79026a112b17125eb5c41cc4 |
| [NativeRelativeContinuationSectionCore.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCore.lean) | 5871e3c0bb0d09bd9d3591c2378a7569d070559a4da5c97f66c5148d96752654 |
| [NativeRelativeContinuationParameterFredholm.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationParameterFredholm.lean) | 633e83b81116ebc425eb5dc3702aaee4f98967c73cfbc9f4e27ffbd076b161ca |
| [NativeRelativeContinuationSectionTails.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionTails.lean) | 8b3e9051c32d9e3beec665b654ebb6819fd5a6d5223b552f888885a11d1213d1 |
| [NativeRelativeContinuationSectionCompact.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean) | 26e903c981f60ff7d771be3c3db91e71b816763e196ceb6a54ada7ccb468a61f |
| [NativeRelativeContinuationSectionMovingClock.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingClock.lean) | b529dc6607d459448ab08da8c82542ecc11fe112cbcfd677118477a5bc2ac971 |
| [NativeRelativeContinuationSectionMovingTube.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingTube.lean) | 548e90c733385a33ec3cb07ead01a0fc86f90e6e759fdd26cf13d91a305834e1 |
| [NativeRelativeContinuationSectionFamily.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionFamily.lean) | cbc4bc3f0187d111ac69411e07d4be06eb1c4094cdf2bf0fc6fccc52b5d4a757 |
| [NativeRelativeContinuationSectionGaugeLocal.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGaugeLocal.lean) | 1532e0018d448066f4cd5aad6a876f0242e8d9e90e74cba164d14d57ea88b7c9 |
| [NativeRelativeContinuationSectionMovingFreeze.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingFreeze.lean) | 1cbc2bddbdd9137bc1889713ca16cf97577903b1382438f4b8544610de1d1d96 |
| [NativeRelativeContinuationSectionMoving.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean) | e0a70767218dcf844f83b3ccb5a194511313cd0dca095a8f79c441e7fecf7c25 |
| [NativeRelativeContinuationSectionCompactCoefficients.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompactCoefficients.lean) — additive follow-up | ba570be2355ccd96cf70e33b533cc623630a7d07a4cdb2d401e9143bf5ac3ec5 |

## Original action contracts

The controlling contracts are the unchanged entries in [the atomic catalogue](../../atomic/catalogue.json). In each case the selected continuation members, ordered endpoints, complete chord paths, original labels or moving tracks, coefficient data, and original weight must remain the same.

| Action | Original obligation relevant here | Review outcome |
|---|---|---|
| continuation-analysis--parameter-sections | Joint smoothness of the full native residual of the retained \(H_{\tau,c}\), including the actual moving tracks and parameter tangent term in the same frame and completion; retain local native zero correspondence and relative boundary charts. | Actual compact and moving residual/derivative bridges are supplied. The follow-up constructs compact coefficients from retained physical readout/domain witnesses. Existence of all required witnesses, the moving coefficient construction, and full relative native zero correspondence remain. Keep Open. |
| continuation-analysis--parameter-fredholm | At fixed \(c\), the state-plus-geometric derivative is Fredholm on the original completion, with the exact native state block and actual moving boundary variation. | The literal derivative is identified and finite-domain stabilization is applied conditionally on that same state's Fredholmness. Its geometric attachment remains an input. Keep Open. |
| continuation-analysis--parameter-index | The same total derivative has state index plus the actual geometric parameter dimension, with the appropriate boundary-face dimension and no ordinary translation subtraction. | The real-neck restriction has the exact operator index shift \(+1\). The action also retains the geometric/cylindrical state-index attachment and face obligations. Keep Open. |
| continuation-analysis--parameter-regularity | Choose one relative perturbation \(c_*\), once, making every required state-plus-homotopy derivative surjective while retaining selected finite faces. | No global regular selection, total-onto argument, or surjectivity conclusion is proved by these modules. |

The original parameter-data action is upstream. This work consumes the concrete selectedCompactRelativeData and translatedData constructed in that lane, retaining its original selected parameters; it neither reselects the map faces nor certifies the entire upstream relative-family contract.

## The actual geometric neck direction

The moving family uses the paper's original round-trip clock

\[
\rho_T(s)=\eta(s+T)-\eta(s-T).
\]

Differentiation in the neck parameter gives

\[
\partial_T\rho_T(s)=\eta'(s+T)+\eta'(s-T),\qquad
\partial_T\rho_T(s)\big|_{T=0}=2\eta'(s).
\]

MovingClock proves these formulas and strict positivity at neck zero for \(0<s<1\). This direction differs from differentiation in the source translation variable, which would produce a difference of transition derivatives. The relative Hamiltonian gate is flat at the identity face, but the boundary clock is not flat in \(T\). A parameter derivative that varied only the Hamiltonian and held the physical map fixed would miss this actual boundary contribution. See hasDerivAt_clock_parameter, deriv_clock_parameter_zero, deriv_clock_parameter_zero_pos, and hasDerivAt_sectionGaugeMotion_im in [MovingClock](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingClock.lean).

Let \(r_T\) be the actual oriented compact clock: \(\rho_T\) for the forward track and \(1-\rho_T\) for the reverse track. Relative to a finite reference neck \(T_0\), the canonical physical chart change is

\[
u\longmapsto
\bigl[(s,t)\longmapsto
\Phi_{(1-t)(r_T(s)-r_{T_0}(s))}(u(s,t))\bigr].
\]

The pointwise shear acts on the original planar factor and preserves every sphere factor. It fixes the entire upper boundary and every point of both complete chord paths, transports the original lower graph at \(T_0\) to the original graph at \(T\), and is exactly the identity at \(T=T_0\). The cocycle and inverse identities are proved on the full compactified physical map. Joint neck/source smoothness includes both source derivatives of the taper. These are geometric identities, with no change of endpoint labels or source coordinates. See sectionGaugeMotion_lower_iff, sectionGaugePhysicalMap_chords, sectionGaugePhysicalMap_comp, and sectionGaugePhysicalMap_jointSmooth in [MovingClock](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingClock.lean).

[MovingTube](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingTube.lean) applies that exact shear through the existing postcomposeContinuationGauge constructor. It retains the completed state space, boundary-plane data, weight, value reader, fullBoundedValue, radius, core, and region. Its physical map is literally sectionGaugePhysicalMap. Its inverse vertical frame comes from the actual differential of the target diffeomorphism, as implemented in [NativeSelectedContinuationSectionTube.lean](../../../JainFirst/Pairwise/NativeSelectedContinuationSectionTube.lean). This supplies a real moving tube and does not posit a fictitious continuation datum obtained by changing only a \(dt\)-Hamiltonian.

## Local support and the radii \(\lvert T_0\rvert+2\) and \(\lvert T_0\rvert+3\)

For the original translated data, the exact source tails lie outside radius \(\lvert T\rvert+1\). On the neck neighborhood \(T\in(T_0-1,T_0+1)\),

\[
\lvert T\rvert+1\leq \lvert T_0\rvert+2.
\]

[Tails](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionTails.lean) therefore proves common exact autonomous tails on that local neighborhood, for all original Hilbert perturbation parameters. It also proves the corresponding compact-family tail statement and the moving clock's exact tail values. The compact extension at nonpositive neck is handled by its literal identity datum. The neighborhoods do not assert one fixed source support for arbitrarily large necks.

Pointwise identity of a moving gauge at one source point is sufficient to identify its vertical fibre differential, but it does not identify its source derivatives. [GaugeLocal](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGaugeLocal.lean) makes that distinction explicit. Its frame theorem uses identity of the full fibre map. Its zeroth-coefficient theorem additionally requires identity throughout a source neighborhood, so both horizontal derivatives of the tube agree.

[MovingFreeze](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingFreeze.lean) obtains that neighborhood when \(\lvert s\rvert\geq\lvert T_0\rvert+3\): the open set \(\lvert w_s\rvert>\lvert T_0\rvert+2\) contains the source point and lies in the common geometric tails. Consequently the actual tube, inverse frame, and both source derivatives there are the reference ones. Combining this with the exact original Hamiltonian and almost-complex-structure tails proves equality of the complete zeroth coefficient for every displacement and all original relative perturbations. The coefficient-freezing conclusion is derived, not supplied as an assumption in the compact or moving attachment.

[Germ](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGerm.lean) explains why this local support information suffices: outside the auxiliary cutoff, the parameter coefficient is locally constant at the reference parameter, so its parameter derivative vanishes. The final parameter formula is the uncut original residual derivative.

## The completed residual and its exact finite-neck restriction

[Core](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCore.lean) handles a fixed physical tube with all parameter variation in the datum. [Family](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionFamily.lean) extends the same completed-section construction to genuine parameter-dependent physical tubes while keeping the state reader fixed. Their local readback hypotheses identify the finite coefficients with the literal principal and zeroth native coefficients on the original open strip.

For a smooth-core state \(b\), the moving attachment identifies the constructed section almost everywhere with

\[
e^{\delta|s|}\,
\mathrm{frame}_{T,c}(b;s,t)
\bigl(\mathrm{Residual}_{D_{T,c}}
              (\mathrm{map}_{T,c}(b))(s,t)\bigr).
\]

Its parameter column differentiates this entire framed residual. Both the varying physical map and the varying frame occur inside the derivative. The underlying coefficient formula already contains both source derivatives of the physical tube, as specified by [HamiltonianImageContinuationWeightedChain.lean](../../../JainFirst/Pairwise/HamiltonianImageContinuationWeightedChain.lean). This avoids dropping the taper drift or the genuine neck-zero boundary motion.

The joint derivative is the literal coproduct \(L\oplus B_{\mathrm{param}}\), where \(L\) is the same section's state derivative and \(B_{\mathrm{param}}\) includes the geometric and original Hilbert directions. The compact and moving stateDerivative_native theorems identify \(L\) with the actual native principal and zeroth coefficient operator at the selected center. They do not replace it by an ordinary zero-H operator.

For the Fredholm conclusion, the original perturbation parameter is held fixed and the **same section** is restricted to \((b,T)\mapsto\Psi(b,(T,c_0))\). In the moving case, \(c_0\) is the original pair of Hilbert parameters. The derivative becomes

\[
(b,r)\longmapsto Lb+B_{\mathrm{param}}(r,0).
\]

The established finite-dimensional stabilization theorem then proves Fredholmness from Fredholmness of \(L\), and its index is \(\operatorname{ind}L+1\). No independence or nonvanishing assumption on the new column is needed. The infinite-dimensional Hilbert perturbation factor is not incorrectly counted as a finite geometric parameter. See compact_geometric_hasFDerivAt and the compact Fredholm/index results in [Compact](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean), their moving counterparts in [Moving](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean), and the underlying reuse in [ParameterFredholm](../../../JainFirst/Pairwise/NativeRelativeContinuationParameterFredholm.lean).

## Additive compact coefficient construction

[CompactCoefficients](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompactCoefficients.lean) supplies a further concrete reduction for the compact original family. It adds exactly nine public heads: four definitions and five theorems.

| Public head | Kind and role |
|---|---|
| Coefficients.parameterAmbientStructure | Definition of the parameter-dependent original structure in the ambient inclusion coordinates. |
| Coefficients.parameterAmbientHamiltonian | Definition of the original parameter-dependent Hamiltonian vector field in those coordinates. |
| Coefficients.contDiffOn_parameterAmbientStructure | Joint smoothness derived from the native joint structure field and smooth inclusion/retraction. |
| Coefficients.contDiffOn_parameterAmbientHamiltonian | Joint smoothness derived from the native joint Hamiltonian, actual symplectic nondegeneracy, and smooth inclusion/retraction. |
| Coefficients.parameterPrincipal | Definition of the actual finite-feature principal coefficient. |
| Coefficients.parameterZeroth | Definition retaining both physical source derivatives of the same tube. |
| Coefficients.contDiffOn_parameterCoefficients | Joint smoothness on the open injective readout domain, using the existing smooth left-inverse construction. |
| Coefficients.parameterCoefficients_match_native | Exact native principal and zeroth readback for every displacement in the retained radius. |
| compact_coefficients_of_retained_readout | Construction of \(G,F\) and their four required smoothness/readback outputs for selectedCompactRelativeData. |

These names are under JainFirst.Pairwise.NativeRelativeContinuationSection. The final theorem obtains the original family's joint Hamiltonian and structure smoothness from PR #67's selectedCompactRelativeData_jointSmooth results. The actual sphere-product symplectic form supplies nondegeneracy. It does not assume smoothness of a prospective \(G,F\), their native coefficient identities, or a target residual realization.

The retained inputs are a smooth readout \(q\), a physical source feature \(\chi\), a bounded background equal to \((\chi,D\chi)\), and a smooth clock satisfying

\[
\operatorname{clock}(\chi(s,t))
 =(\operatorname{continuationBoundedLength}(|T_0|+2,s),t).
\]

The readout identity \(q(\chi(z),x)=i(S.\operatorname{tube}(z,x))\) holds throughout the original ball \(x\in B(0,S.\operatorname{radius})\). Its domain premise covers \(U\times B(0,S.\operatorname{radius})\) and requires actual vertical injectivity and readout range in the smooth retraction domain. It does not silently shrink the radius or reselect \(S\). The bounded-background condition retains the closure of its range inside \(U\).

The full source first jet yields both physical horizontal derivatives of \(S\). Only coefficient evaluation of \(H\) and \(J\) uses the bounded clock; the actual local tails remove that saturation on the finite-neck neighborhood. Thus the original physical equation is recovered at every original displaced point. Openness of the retained \(U\), properness or finite dimensionality of its jet space, and existence of these readout/domain witnesses for every required native chart remain inputs to the downstream completed-section application. The coefficient theorem need not assume those extra functional-analytic conditions merely to prove its own four outputs.

## Inputs and applications still required

The next mathematical reductions should retain the following obligations rather than absorb them into action-status wording.

1. **Supply the retained chart witnesses and the moving coefficients.** The original section attachments take a bounded background in a proper finite-feature normed space, an open coefficient domain containing its closure, jointly smooth \(G,F\), and local physical readbacks. CompactCoefficients now constructs the compact \(G,F\) and proves those readbacks from the retained readout, true first jet, and uniform original-radius domain witness. Existence of these witnesses for every required native relative chart is still necessary. The moving construction supplies the tube and exact tail freezing; its parameter-dependent finite coefficient construction remains an input. Pointwise smoothness of a geometric family alone is not the required bounded superposition realization.

2. **Attach the appropriate native reference chart and relative zero correspondence.** A generic SpatialStripTube plus its center-map equality does not imply that every displaced state satisfies the required original lower and upper brane conditions. MovingTube transports the reference lower-support property by an exact equivalence and preserves the upper support and full chords, once the reference properties are supplied. The current attachment theorems assert residual realization and derivatives; they do not assert a new solution-to-zero homeomorphism for all relative boundary charts. The existing native-local-zeros action must be applied to this same family and its relative faces.

3. **Prove the state Fredholm input for the identical native state block.** The new statements expose this block in original coordinates, frames, weight, and completion, but its IsFredholm premise remains explicit. Reusing the existing Floer/Fredholm theory requires its actual end, boundary-plane, and chart hypotheses for this block. A differently selected datum or a simpler ordinary operator does not discharge it.

4. **Supply the geometric index and boundary-face attachment.** The operator \(+1\) identity does not compute the underlying state index from Maslov or cylindrical geometry. The original parameter-index action retains that separate dependency, as well as each face's actual parameter dimension. No longitudinal translation quotient or translation-dimension subtraction is introduced here.

5. **Complete relative regularity and the later moduli-space arguments.** Joint smoothness and conditional Fredholmness do not imply surjectivity, a single globally selected \(c_*\), countability/coverage, all-neck compactness, energy control, bubble exclusion, recovery/gluing collars, orientations, or chain identities. These are distinct downstream or parallel obligations. In particular the local support radii above do not establish an all-neck uniform energy or right-inverse bound.

## Correspondence with the paper

In [s2_flows_bridgeless_graphs.tex](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), the paragraph following the continuation-energy identity says that one homotopy parameter adds one to the expected dimension: counts use state index \(-1\), and the homotopy boundary identity uses state index \(0\). The new same-section real-neck index formula is the appropriate operator-level component of that statement. Regular moduli-space dimensions and those count/boundary applications still require the additional hypotheses above.

The later moving-boundary discussion uses the same round-trip clock, the taper \(\Phi_{-(1-t)\rho(s)}\), full endpoint identifications, and a relative Maslov comparison. The constructed relative shear is its parameter-relative chart change. The fact that \(\rho_0=0\) while \(\partial_T\rho_T|_0\) is generally nonzero is mathematically consistent: the boundary is stationary as a function of \(s\) at the identity datum, but changes to first order when the neck parameter is varied.

The earlier sentence saying the moving comparison uses the unperturbed equation has now been corrected on main. The checked main commit [55af71be04b820333c47a8c10f0c72a66b7f269b](https://github.com/gexahedron/unit-vector-flows-lean/commit/55af71be04b820333c47a8c10f0c72a66b7f269b) contains the PR #67 correction, integrated with the continuation-curvature contribution in [9265bf9141a8b74b397ac4162633703f6846ba26](https://github.com/gexahedron/unit-vector-flows-lean/commit/9265bf9141a8b74b397ac4162633703f6846ba26). The [checked manuscript](https://github.com/gexahedron/unit-vector-flows-lean/blob/55af71be04b820333c47a8c10f0c72a66b7f269b/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) separates the collar's uniform geometric area bound from the auxiliary Hamiltonians' uniform curvature allowance and gives the original selected-family all-neck curvature argument. The revised TeX and synchronized PDF, together with the owner's build and accepted proof evidence, are now published; the checked main head also refreshes the manuscript fingerprints and page count. This supersedes this report's earlier draft-only publication status. The present section modules do not independently establish those curvature estimates, and the original broader parameter-data and analytic-correction actions remain Open in the integrated contract readback. This review changes only its own status description and does not copy or modify the peer's manuscript, PDF, or evidence. No additional paper correction is justified by the present source review.

## Verification boundary

The runtime review of [strict run 47870312649](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47870312649), against published source cb8f47c6db85ea8a1d3bb204c789496c9f290031, records eleven strict implementation passes: every implementation in the table except Moving. This includes the complete CompactCoefficients construction, GaugeLocal identities, and MovingFreeze attachment. An earlier isolated Mathlib-only probe of the exact clock-parameter derivative proof also passed official Lean 4.36.0 with warningAsError, but that narrower historical check is not the basis for these full-module results.

The aggregate run did not pass. The authenticated 508-byte Moving diagnostic contains only the rejection of a direct private-instance name in the public ContDiffOn signature and its downstream declaration-failure diagnostic. The affine-inclusion and derivative-composition errors remain resolved. The reviewed one-term change instead constructs that same canonical dictionary inline from public constructors and awaits the next immutable strict run. The complete origin/axiom audit remains blocked. Successful compilation of eleven roots does not imply acceptance of the repaired Moving module or the complete public/private declaration inventory.

This report records reviewed mathematical statements, explicit hypotheses, and source identities. It does not itself certify complete-snapshot kernel acceptance, exhaustive public-head coverage, or the absence of disallowed axioms in all compiled declarations. Those require the separate exact-source strict build and origin/axiom audit, including private and generated declarations. Any API-only compiler correction must be reflected in the final immutable build evidence and distinguished from the reviewed hashes above. The original action statuses remain Open regardless of narrower implementation theorems.
