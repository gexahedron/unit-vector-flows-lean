# Mathematical and original-contract review: relative continuation sections

## Assessment and scope

The eleven-module section stage, together with the reviewed twelfth compact-coefficient module, makes a substantive reduction of the original relative-continuation problem. The section stage identifies the derivative of the same selected nonlinear family, constructs the actual moving-boundary tube, proves the local coefficient tail condition from the original data and geometry, and applies finite-dimensional Fredholm stabilization to the resulting state-plus-neck derivative. The additive coefficient module constructs the compact family's actual coefficient functions from a retained physical finite-readout witness. These results do **not** close the original parameter-sections, parameter-fredholm, or parameter-index actions.

The remaining geometric and analytic inputs are explicit: existence of the retained finite-readout/domain witness for every required compact chart; construction of the moving family's jointly smooth coefficient realization; the appropriate native reference chart and relative zero correspondence; and Fredholmness of the same native state block. The index/Maslov attachment, global relative regular selection, and compactification/gluing applications are separate obligations.

This is a mathematical and source-contract review by the open_actions_audit subagent. That reviewer authored the MovingClock and MovingTube modules and separately reviewed the other contributors' modules; it is not an independent kernel audit of its own code. Compiler and axiom evidence are recorded separately. Acceptance of the eleven-module published stage and of the additive twelfth module was pending at this source-review update.

## Reviewed source identity

The eleven-module stage is published at [27421c6ad439613896cf7ee48627539b73fce37c](https://github.com/gexahedron/unit-vector-flows-lean/commit/27421c6ad439613896cf7ee48627539b73fce37c). Its earlier review baseline was [41212a1a8d6ea740b4feb6f696d8c1097e14bcc4](https://github.com/gexahedron/unit-vector-flows-lean/commit/41212a1a8d6ea740b4feb6f696d8c1097e14bcc4). The subsequent API-only Compact follow-up added Function.comp_def to the final restriction simplification. MovingClock specifies smoothTransition's differentiability order as one and normalizes its composed functions directly in its first chain-rule proof. These changes do not alter theorem statements or mathematical arguments.

The twelfth module, CompactCoefficients, is a separately reviewed additive local follow-up awaiting publication and compiler validation at this update. It was not part of the eleven-origin strict/audit run against the published stage. That run's diagnostics also prompted local API-only corrections: GaugeLocal uses function extensionality for coerced equivalences and normalizes the retained radius before dependent conditionals; Compact and Moving open the original continuation-data namespace, with an explicit positive-tail inequality in Compact; MovingClock uses the upstream strip-domain exposure, explicit endpoint rewrites, and pointwise ContinuousMap extensionality. MovingTube uses that same pointwise extensionality directly. Their statements and mathematical arguments are unchanged; acceptance of these corrections is pending. The hashes below identify the reviewed bytes independently of local Git HEAD. Later compiler corrections and the final accepted immutable evidence pin must be recorded separately.

All implementation files below are in JainFirst/Pairwise.

| File | Reviewed SHA256 |
|---|---|
| [NativeRelativeContinuationSectionGerm.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGerm.lean) | 785f1a70f20739a63007a4876f76f2576924a8da79026a112b17125eb5c41cc4 |
| [NativeRelativeContinuationSectionCore.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCore.lean) | 5871e3c0bb0d09bd9d3591c2378a7569d070559a4da5c97f66c5148d96752654 |
| [NativeRelativeContinuationParameterFredholm.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationParameterFredholm.lean) | 633e83b81116ebc425eb5dc3702aaee4f98967c73cfbc9f4e27ffbd076b161ca |
| [NativeRelativeContinuationSectionTails.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionTails.lean) | 8b3e9051c32d9e3beec665b654ebb6819fd5a6d5223b552f888885a11d1213d1 |
| [NativeRelativeContinuationSectionCompact.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean) | 23009df3cefe3f7ff6be876b80bb06f68c2b1c5dcb2508b60cade052319b2a06 |
| [NativeRelativeContinuationSectionMovingClock.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingClock.lean) | 22c8e68075d1fff9693594f13c613251d4d0263529a6b505a0a3d35f6ea568c4 |
| [NativeRelativeContinuationSectionMovingTube.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingTube.lean) | d5b68e1031c64fb37599c87f32159bb4a95d5ea4be6a751a2207ded5fa93d22b |
| [NativeRelativeContinuationSectionFamily.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionFamily.lean) | fad259774f0b3d50664a27c2b34f86bcd91f2d38ecf980b7729f95b02854ff30 |
| [NativeRelativeContinuationSectionGaugeLocal.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionGaugeLocal.lean) | 7a82e6ddf154b941b131a0822f021592903e73bee5560c640d6409b570926f15 |
| [NativeRelativeContinuationSectionMovingFreeze.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingFreeze.lean) | 0f3bd774f77928e939b73426805293272d1b0717bb371bd22ec8e65aa026c38f |
| [NativeRelativeContinuationSectionMoving.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean) | 3924563781066237243f35c616c2bba70a4284933a4688d467c1d147209bcf4d |
| [NativeRelativeContinuationSectionCompactCoefficients.lean](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionCompactCoefficients.lean) — additive follow-up | cc31598ecaea7e49d024da6c060b179c5fd63aa9d084902e9fae062b7040c50d |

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

The earlier sentence saying the moving comparison uses the unperturbed equation is stale relative to the later paragraph allowing supported auxiliary Hamiltonians and requiring a uniform total curvature allowance as the neck grows. The parameter-data contributor f785 has already corrected that sentence in the [PR #67](https://github.com/gexahedron/unit-vector-flows-lean/pull/67) draft pinned at 32eb0c811b2ddaf3abd924318d4231ed5cc285e0; its latest coordination update also reports the matching PDF and metadata rebuilt locally. PR #79 integrated only that lane's twenty-one Lean roots. Publication of its coordinated manuscript, contract, and evidence changes remains that owner's responsibility and gate. This review does not copy or modify the peer's paper, PDF, or evidence. No additional paper correction is justified by the present source review.

## Verification boundary

After the API corrections above, a single isolated Mathlib-only probe of the exact first clock-parameter derivative proof, using the same clock formula, completed with exit code zero and no diagnostics under official Lean 4.36.0 with warningAsError enabled. That check validates this proof's calculus API usage; it does not compile MovingClock's other declarations, MovingTube, the full dependency closure, CompactCoefficients, or the audit.

This report records reviewed mathematical statements, explicit hypotheses, and source identities. It does not certify kernel acceptance, exhaustive public-head coverage, or the absence of disallowed axioms in compiled declarations. Those require the separate exact-source strict build and origin/axiom audit, including private and generated declarations. Any API-only compiler correction must be reflected in the final immutable build evidence and distinguished from the reviewed hashes above. The original action statuses remain Open regardless of narrower implementation theorems.
