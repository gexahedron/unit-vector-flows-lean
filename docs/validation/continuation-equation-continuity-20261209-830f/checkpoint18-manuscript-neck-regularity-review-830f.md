# Manuscript fidelity: finite neck continuity and broken limits

**Conclusion:** no manuscript mismatch is identified. The proposed action supplies a local continuity ingredient for gluing at a fixed selected continuation problem. The manuscript's full gluing and homotopy claims require further results that the blueprint states separately. No paper edit is justified by this review.

This is a read-only source review at checkpoint18 `36b150cad95f67da2dd14a0b91942531d300764c`. Run `48294769916` was pending during review. It grants no compiler acceptance or action closure. The manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`; `f9470e8` is a content-hash prefix, not a commit.

## What the text actually uses

The continuation discussion invokes ordinary Floer continuation and its finite boundary identities (lines 759–801 and 864–881). The moving comparison concludes from compactness up to breaking and gluing that the comparison maps are chain maps and inverse up to chain homotopy (1422–1434). These passages do not specify a derivative of the gluing correction with respect to neck length, nor do they spell out its Banach-space continuity topology.

The paper does explicitly require smooth **datum-parameter** dependence. Its round trip has boundary cutoff `rho_T(s)=eta(s+T)-eta(s-T)` (1308–1316), and its relative Hamiltonian uses smooth functions `g(T)` and `alpha(T)` (1363–1385). For compact fixed-boundary round trips it also calls for a compact smooth family at small finite `T` (1408–1413). Those are requirements on the varying homotopy data. The statement at 1387–1388 that neither `g′(T)` nor `alpha′(T)` enters the curvature calculation concerns the **spatial** derivative `partial_s H`; it does not assert that parameter smoothness is unnecessary.

The paper also requires broken limits: its two transitions separate at `T → ∞`, and the final finite boundary calculation uses compactifications. Finite-neck continuity alone does not establish that part of the argument.

## What this action provides

`UniformStateC1OnClosedBall` (`EquationContinuity.lean`, 37–47) allows an arbitrary topological parameter. At each finite base neck it asks for uniform convergence of the equation and its full **state** Fréchet derivative on one fixed closed source ball. It makes no claim of differentiability in the neck.

`HasLocalGaugeNativeC1` (`EquationNativeContinuity.lean`, 131–140) uses that same ball for the original tube-region condition, state smoothness, full state-C1 continuity, and joint continuity of the native readout into maps of the compactified square. The retained predicates choose the original frame family before quantifying the finite base neck, preserve its full-fibre naturality certificate, and retain the original weight and trace planes. They introduce no point at infinite neck.

**Inference:** with the separate phase, inverse, residual and nonlinear estimates, and a verified fit of the chosen correction into a certified continuity neighbourhood, this is the appropriate regularity for a continuous-parameter implicit/contraction argument producing continuous corrected arcs. It does not establish the corrections by itself. A neck derivative of the corrected family would be stronger than this continuous-arc claim; the cited continuation-gluing passage does not explicitly demand it.

## Distinct remaining requirements

| Parameter or limit | Requirement and its separate obligation |
| --- | --- |
| Finite gluing neck `R`, fixed continuation datum | `breaking-coherent-corrections` produces the sliced zeros and their continuity in the local gauges. `breaking-native-continuity` composes those zeros with the native readout. Our action is an input to these steps. |
| `R → ∞` for a continuation breaking | `breaking-physical-jets`, `breaking-energy-convergence`, injectivity, local fullness, coverage and `breaking-collar` control the actual broken limit and collar. The limit belongs to the compactification containing component pairs, rather than automatically to the original single-map space. |
| Round-trip datum parameter `T` / `tau` | This changes the selected continuation equation itself. `composition-equation-continuity` explicitly includes that dependence; `composition-collar` includes the extension to infinity. It is distinct from end-gluing at a fixed datum. |
| Interior end-breaking of the homotopy family | `end-breaking-equation-continuity` requires full derivatives in `(x,sigma)`, where `sigma` varies the homotopy datum near a finite `tau0`. Fixed-data state-C1 continuity does not discharge this extra derivative. |

The blueprint's final targets are topological collars and compact one-manifolds with boundary. The cited obligations do not replace them with a claim of smooth extension in reciprocal-neck coordinates. The later manuscript's explicit compact-open topology and continuous phase normalization (2870–2914) are consistent context; that phase shift derivative is not a derivative of the gluing equation in its neck.

This review adds a precise distinction among the spatial derivative used for energy, the finite gluing-neck parameter used for continuous corrections, and the homotopy datum parameter used for parametric regularity. It does not repeat the prior endpoint-convention check. The accompanying JSON binds the exact manuscript, original action, current contract, formal predicate sources and selected blueprint statements. Parallel action statuses may have advanced since this frozen snapshot.

## Exact consumer boundary

The generic `continuousAt_symm_sliceZero` theorem (`TrineCoherentCorrections/Newton.lean`, 65–85), used at `StageCoherentCorrections/Continuity.lean`, 321–327, confirms the relevant regularity order. It asks for joint C0 of the pulled equation at the actual base zero, continuity of the finite-dimensional phase functional, inverse-gauge boundedness, and its inverse/quadratic/strict-ball hypotheses. It asks for no neck derivative, no continuity of the right inverse itself, and no infinite-neck limit.

One attachment condition must remain explicit: the final theorem only exports an existential positive radius around zero at each base. The selected correction must lie strictly inside a suitable such ball, or a consumer must supply continuity at that regional state directly. Exponential decay alone does not imply membership in balls with otherwise unspecified base-dependent radii. The equation peer identified the exact Banach-model identity and domain valid at every regional state as the available route, but no such final-choice regional adapter is claimed implemented here. This is a downstream attachment requirement, not a manuscript contradiction.

The separate consumer review is `checkpoint18-finite-neck-consumer-regularity-review-830f.json`, SHA256 `aff1f37756e4337c8f43c3c127754191fd31bf0199a00291da99ecd4485e65ea`. It also checks the topological local-fullness route and the separate infinity obligations.
