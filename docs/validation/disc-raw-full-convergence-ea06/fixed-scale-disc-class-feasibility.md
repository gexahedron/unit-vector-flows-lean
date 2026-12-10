# Fixed-scale disc correction homotopy: research note

Status: read-only mathematical feasibility analysis, 10 December 2026. No Lean source, action status, correction family or claim is changed. The active raw-disc proof remains `3f4cd63c712dabeff4ffd54984a564ac830c0130`; its hosted fresh checks are pending. Source APIs below were read at that proof commit. This note does not claim that the proposed new global preglue-class adapter has been compiled.

## Ownership and the existing quantitative route

Live ownership was checked at main `95d1e5e249c084461e946c0e86252306ee8b9422`. Open issue/PR searches found no separate implementation claim naming disc-class-addition, but abd9 explicitly reserves retiring this action in [issue 161, comment 7575507314](https://github.com/gexahedron/unit-vector-flows-lean/issues/161#issuecomment-7575507314) and [the later integration checkpoint 7584520220](https://github.com/gexahedron/unit-vector-flows-lean/issues/161#issuecomment-7584520220). The latter keeps raw-disc full convergence separately Open. No overlapping implementation or graph edit is proposed here.

The owner's [same-contract review](https://github.com/gexahedron/unit-vector-flows-lean/blob/d418fc836ebfa6fa89f3165a3f306f686d194858/docs/validation/proof-reduction-transport-abd9/peer247-mathematical-review.md) explicitly retains the same smooth recoveries, forward tube estimates, vanishing correction/residual and a finite-carrier threshold. The available source chain is faithful:

1. `RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound`, in `DiscNonlinear/RetainedJointOriginalDiscWMeasuredValueControl.lean`, gives one B > 0 with norm(Q.readValue b z) <= B norm(b), simultaneously for all original ordinary and trine rows, nodes, positive scales and physical points.
2. `RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile`, in `DiscNonlinear/RetainedJointOriginalDiscWMeasuredCentreProfile.lean`, gives norm(Q.equation 0) <= C exp(delta (abs(node)+1/4)) sqrt(epsilon). This tends to zero at each fixed original node.
3. The original coherent-correction contract supplies norm(b) <= 2 M norm(Q.equation 0), with one retained C and the original measured norms. That producer is still unfinished; no replacement family is selected by this deduction.
4. `RetainedJointOriginalUniformFrames.ordinaryInverse` and `.trineInverse` contain the forward physical fibre difference bound on a common sub-ball. Small measured states enter that sub-ball by item 1. Literal tube readback, `ConformalRetainedDiscSection.map_centre`, the actual ambient inclusions, and equal full-end paths extend the resulting estimate to the whole compact square.
5. Apply `exists_ordinaryLowerSmoothing_class_nhd`, `exists_ordinaryUpperSmoothing_class_nhd` (`DiscClassSurgery/Ordinary.lean)), and `exists_trineSmoothing_class_nhd` / `exists_trineSmoothing_closedClass_nhd` (`DiscClassSurgery/Trine.lean)). These conclude the full signed labelled class of that same native strip relative to that same literal marked preglue. Finiteness of the original complete carrier and its fixed node assignment gives a common smaller scale.

Native recovery must still use the same map. The supplied smoothing, `DiscPhysicalEquation.ordinary_regional_zero_equation` / `localS_regional_zero_equation`, and `DiscFiniteEnergy.ordinaryFamily_finiteEnergy` / `trineFamily_finiteEnergy` provide the stated original implications; smoothness alone is not a native Strip or a class estimate. The new raw-disc adapters retain whole-Strip readback.

This supplements the earlier `class-addition-reuse-check.md`: that note identified an unassembled whole-square comparison, but did not list the already proved uniform measured value bound. No missing quantitative chart theorem or substantive mismatch with abd9's deduction has been identified. The present raw-disc theorem keeps its explicit original class input.

## Correction to literal preglue at a fixed scale

For the original measured chart Q and any b in Q.region, set v = Q.sourceEquiv.symm b. The existing theorem

`SpatialStripTube.exists_spatialTube_radialHomotopy`

in `Floer/V4/PairExistence/SpatialStripRadialHomotopy.lean` constructs a joint continuous homotopy on the compactified square with time-tau map S.map(tau v). It proves tau v remains in S.region for every tau in [0,1]. This is a proved consequence of the original value-ball region, not an extra star-convexity hypothesis.

The linearity of Q.sourceEquiv, the retained `region_eq`, `map_eq`, `centre_eq` and `ends` fields, and the original closed-brane boundary traces identify this with Q.map(tau b). Both entire chord edges are fixed. The lower and upper edges remain on their actual original branes. No intermediate map must solve a PDE.

`Floer.signedSquareClass_eq_of_fixed_end_homotopy` therefore identifies the full signed integral class of Q.map b with Q.map 0, the literal preglue. `NativeRestoredStage.restoredPreglue_region_class_eq` in `Pairwise/NativeRestoredStageNative.lean` is an existing worked example of this same argument. The remaining step is to compute the literal disc preglue's class; the native-strip neighborhood theorem cannot be applied directly to a trial preglue that is not a solution.

## A concrete proposed global clock homotopy

Fix a lower attached disc, its original mark, a physical node n and epsilon > 0. Write P for the original compactified preglue, x for the full attaching chord, sigma for stripParameter, and Phi(r,t) for the Hamiltonian flow of the same original datum. Put q = x(0) and

    D(c,t) = Phi(t,0)(P(c,t)).

This is continuous on the entire compact square. At finite points it is exactly the marked disc insertion, by `physicalMap_reverseFlow`; on both end edges it equals q. The original cutoff makes D = q outside the physical quarter-disc around (n,0), hence outside

    R = [sigma(n-1/2), sigma(n+1/2)] x [0,1/2].

Let l0 = sigma(n-3/4), l = sigma(n-1/2), r = sigma(n+1/2), r0 = sigma(n+3/4). Their strict order supplies positive denominators. For the real coordinate c of the compact interval define

    alpha(c) = max(0, min(1, min((c-l0)/(l-l0), (r0-c)/(r0-r)))),
    beta(t)  = max(0, min(1, 3-4t)),
    chi(c,t) = alpha(c) beta(t),
    theta_tau(c,t) = t (1 - tau chi(c,t)),
    H(tau,c,t) = Phi(0, theta_tau(c,t))(D(c,t)).

All functions are continuous; 0 <= theta_tau <= 1. Direct endpoint checks are decisive:

- At tau = 0, the flow composition identity gives H = P.
- On the lower edge, theta_tau = 0 and H = P, so the original lower brane is fixed pointwise.
- On the upper edge beta(1) = 0, so H = P and the original upper brane is fixed pointwise.
- On both compactified longitudinal ends alpha = 0; H equals the whole original chord x(t), for every tau.
- On R, alpha = beta = 1. Thus H(1) = D there, retaining the exact original cutoff coordinate and mark. In particular all three artificial rectangle edges equal q.

This is compactly supported clock flattening. It is unrelated to the longitudinal compactification reparametrization in `BoundaryScaleRectanglePhysicalClock`, and does not require the Hamiltonian flow to preserve the lower brane at intermediate interior times.

The complement can be written explicitly, without selecting a filling:

    K(c,t) = x(theta_1(c,t)).

It is q on R and equals H(1) outside R, because D = q there. It has the same full ends and original boundary values. The interpolation of its clock,
(1-lambda) theta_1(c,t) + lambda t, joins K to the longitudinally stationary map x(t), fixing all four boundary paths. Its signed class is therefore zero.

## Exact existing class ingredients and remaining Lean work

The following existing heads provide the algebraic assembly:

- `BoundaryScaleLowerPatchClassExcision.signedSquareClass_diff_eq_lowerPatchRectangle` (declaration namespace `JainFirst.Floer`) identifies class(H(1)) - class(K) with the actual finite patch.
- `patchRectangleClass_eq_lowerPhysicalRectangle` identifies the compactified patch with its physical affine rectangle.
- `NativeDiscFacePreglue.lowerDiscCutoffRectangle_signedClass` computes that exact cutoff patch as the positive disc class for every epsilon > 0. Apply it to the original mark-one rotation; `rotatedDisc_relClass` preserves the original disc class.
- `signedSquareClass_eq_zero_of_stationary` and the fixed-end homotopy theorem give class(K) = 0.

For an upper face use the same formula with D = Phi(t,1)(P), beta(1-t), and theta_tau = t + tau chi(c,t)(1-t). The finite rectangle is at the upper edge. The source half-turn (s,t) -> (-s,1-t) carries it to the lower calculation at node -n; it reverses both coordinates and preserves orientation. `symm_stripParameter` provides the compactified identity. `signedSquareClass_halfTurn_difference` cancels the endpoint reversal chains for maps with the same full ends. One must not use a transverse reflection alone or drop those chain terms.

This construction appears to prove the literal preglue class at every positive scale, and then the class of every regional correction, without a correction-rate hypothesis. What remains unformalized here is the actual global clock construction and its finite/compact readbacks, the patch equalities, and the upper labelled transport. The local cutoff class theorem and general excision identities do not themselves assert this final global result. No mathematical obstruction was found; no new theorem or compiler success is claimed.

The quantitative source route above is already sufficient as a deduction from its retained original producers and is owned by abd9. The radial route is an optional stronger topological adapter, to be coordinated before any implementation.
