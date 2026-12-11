# Original measured disc inverse: quantitative review

Snapshot: `gexahedron/unit-vector-flows-lean`, main
`a1f74cbc2ea4fdb5ff84fa174f6b5d8f3de3525d`, inspected 11 December 2026.
This is a source review and mathematical calculation, not a compiled local-S
inverse-obstruction theorem and not an obligation-count reduction.

## 1. Findings and their exact status

1. **Established in the repository:** the original measured ordinary-disc row
   has no right inverse bounded uniformly as the disc scale tends to zero.
   This statement is about the retained row and its specified norms; it does
   not say that the derivative is not surjective or that geometric disc gluing
   is impossible.
2. **Plausible local-S extension, with unproved adapters:** the same generic
   long-neck dual-test theorem can be applied to the retained local-trine row
   once actual coefficient freezing and actual boundary-plane freezing are
   supplied. The necessary source data exist, but those two families of
   hypotheses have not been assembled. An independent source reviewer is
   examining this extension. Ordinary-disc pruning alone does not establish
   either the extension or the validity of the remaining uniform inverse.
3. **Rigorous quantitative simplification of the Newton requirement:** in the
   original measured norms, existing residual and nonlinear estimates already
   make a scale-dependent inverse bound sufficient for construction of small
   corrections. The sufficient condition is
   `M(epsilon)^2 sqrt(epsilon) -> 0`. A polylogarithmic loss is harmless;
   a power loss `O(epsilon^(-alpha))` is harmless for `alpha < 1/4`.
4. **No complete repair yet:** no such actual inverse upper bound has been
   located, and a scale-dependent inverse does not by itself prove the
   existing uniform small-value uniqueness and collar-coverage contracts.
   Their direct absorption argument acquires a shrinking value tolerance.

No active action should be retired or marked proved on these findings alone.

## 2. What the existing inverse obstruction actually says

Source:
`JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean`,
theorem `ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face`.

For a retained `W`, an actual ordinary face, the original positive stage
weight, `W.PhysicalDomains`, and a nonempty dart set, fix any proposed bound
`B >= 0`. At node zero and scales `epsilon = exp(-3R)`, for all sufficiently
large `R`, there is no continuous linear map from the actual measured target
to the actual `FaceConformalW1p` source which is a right inverse of
`Q.derivative` and has norm at most `B`.

A uniformly bounded inverse of a restriction to a closed subspace also
contradicts this conclusion: compose it with the norm-nonincreasing
submodule inclusion. Choosing a position/scale normalization cannot evade
this argument while retaining the same target and the inherited source norm.
It also cannot evade it by being scale dependent. Surjectivity with an
unbounded inverse is not excluded.

The compiled theorem is specifically ordinary. The active action
`face-pregluing--disc-slice-inverse` now quantifies only over local
`S = F.data aL`; a trine instantiation is required before this theorem can
refute that action. The existing independent review
`docs/validation/continuation-recovered-index-9cb29c/disc-norm-review.md`
likewise concerns the original ordinary row.

## 3. Exact generic theorem and quantitative lower bound

Source:
`DiscSpliceCutoffLongNeckMeasuredRow.lean`, theorem
`measuredDiscRow_no_bounded_inverse_of_native_neck`.
All shortened filenames in this section are under
`JainFirst/Unconditional/DiscNonlinear/`.

Let `Q` be any actual `ConformalRetainedDiscSection` at node zero and scale
`epsilon = exp(-3R)`. Its source and target are exactly
`FaceConformalW1p side 0 epsilon delta Q.native.chart.planes` and
`Lp E 4 (faceConformalMeasure side 0 epsilon)`.
The theorem asks for:

- An actual almost-everywhere row identity
  `D_R d = jet_s(d) + J_R jet_t(d) + Z_R jet_value(d)`.
- A fixed real complex structure `J0`, so `J0 (J0 v) = -v`.
- A fixed covector `ell` and vector `v` with `ell(v) > 0`.
- On the physical middle half-annulus,
  `||J_R - J0|| <= eta_R` and `||Z_R|| <= eta_R`.
- On both angular edges of that same half-annulus, for every vector `w` in
  the **actual** boundary plane, `|ell(J0 w)| <= eta_R ||w||`.

Writing

`C = 4 (||ell|| + (2/pi + 4) + (1 + ||J0||)||ell||)`,

`D = 2 exp(delta) (1 + ||J0||)||v||`,

the theorem excludes every inverse with norm at most `B` whenever

`4 pi C D (1/R + eta_R) B < ell(v) pi/6`.

Consequently, whenever the displayed hypotheses hold, every actual right
inverse must satisfy

`||Q_R|| >= ell(v) / (24 C D (1/R + eta_R))`.

If the still-to-be-proved coefficient and trace adapters give
`eta_R <= A exp(-R)`, this is an order-`R` lower bound, hence an
order-`|log epsilon|` lower bound. If they give only `eta_R -> 0`, the
conclusion is still nonexistence of a uniform bound, but not the logarithmic
rate. **A lower bound never supplies the required upper bound.**

The dual test is already constructed on the original measured target.
`DiscSpliceCutoffLongNeckNativeBump.lean` and the proof of the generic row
theorem retain the original completed source readback, both boundary traces,
the physical conformal measure and the weight. No norm replacement or
unproved uniform equivalence is used in this generic theorem.

## 4. Candidate local-S instantiation: exact source chain and missing steps

Fix an actual retained local trine face `b`, its original chord `x`, side,
and original datum `F.data aL`. Take
`Q_R = W.trineMeasured x side b 0 (exp(-3R)) hpos`.

| Ingredient | Existing source | Remaining adapter |
|---|---|---|
| One genuine transport family selected before scale | `RetainedTrineDiscActualTransport.lean`: `RetainedTrineDiscActualTransport.fixedLift`, its smoothness and `matrix_readback` | No replacement transport may be chosen. |
| Fixed finite features for the literal preglue | `CompletedTrineFacePositiveScaleFeatures.lean`: `jointPositiveScaleTrineFeatures_eq_actual`; `CompletedTrineFaceNativeFeatureJets.lean`: `nativeTrineFeatureReadout` | Identify the neck limit of these exact features, not an arbitrary model. |
| One coefficient model before scale | `CompletedTrineFaceFixedMidpoint.lean`: `preglue_spatial_midpoint_eq_original_chord` | Explicitly rewrite the `f`-dependence in the trine ambient coefficient formulas using the fixed midpoint. This is not yet a named row-freezing theorem. |
| Feature and scaled-jet freezing | `DiscSpliceCutoffLongNeckFeatureJets.lean`: `exists_discMiddleAnnulus_fixed_feature_freeze` | Instantiate on the actual fixed trine readout; show the limiting input lies in the same coefficient domain using the retained compact range/open neighborhood. |
| Smooth genuinely scaled finite coefficients | `CompletedTrineFaceScaledCoefficients.lean`: `contDiffOn_scaledTrineFacePrincipal`, `contDiffOn_scaledTrineFaceZeroth`, and their exact readbacks | Prove local-S analogues of `nativeDiscScaledSpatial_zeroJet_fibreDerivative` and `nativeDiscScaledSpatial_frozen_slots_near` from `DiscSpliceCutoffLongNeckCoeffLimit.lean`. The zero-order coefficient is zero for every vertical variable when scale and spatial jets vanish. |
| Exact actual derivative | `CompletedTrineFaceMeasuredScaledFiniteDerivative.lean`: `trine_measured_derivative_ae_scaled_finite_coefficients` | Supply the exact `W.trine` plane/tube/readback/domain fields and rewrite to the fixed model. |
| Actual frozen principal symbol | `CompletedTrineFaceIdentification.lean`: `completedTrineFaceResidualPrincipal_eq_pair` is valid for an arbitrary off-shell preglue and supplied actual tube | Apply at an exterior point `(node+1, sideTime)` of a fixed positive-scale reference preglue. The finite principal ignores scale and source-jet slots. It is the actual frame-conjugate almost-complex structure, so its square is minus the identity. No compatibility or Lagrangian argument is required for this step. |
| Frozen plane and covector | `TrineSpatialCompactTubeChart.lean`: `trineSpatialPlanes_finrank` gives dimension three in the six-dimensional fibre | Since `J0` is invertible, `J0 Lambda0` is a proper subspace. Choose a nonzero continuous covector annihilating it, and an arbitrary vector `v` on which the covector is positive. The generic row theorem does not require `v` in `Lambda0`; a new Lagrangian proof is unnecessary. |
| Actual two-edge trace defect | `CompletedTrineFacePositiveScaleAxisFrame.lean`: `jointPositiveScaleTrineAxisFrame_eq_actual`, `jointPositiveScaleTrineAxisFrame_range_and_injective`, `jointPositiveScaleTrineAxisFrame_eq_exterior` | The explicit smooth finite Gram-frame formula gives the actual planes as ranges, and the exterior frame is injective. Feature freezing and a uniformly bounded inverse on its three-dimensional range yield the trace estimate. This wrapper remains uncompiled; finrank alone would not give continuity. No new geometric plane construction is needed. |

The feature-freezing theorem supplies `O(exp(-R))` inputs. Smooth finite
coefficient functions on a retained neighborhood should transfer that rate,
but an explicit local derivative bound is required if the logarithmic lower
bound, rather than only failure of uniformity, is to be claimed. The proposed
trace adapter likewise requires an actual finite smooth projection formula
or the finite Gram-frame argument just recorded. These are source-review
tasks, not already accepted theorem applications. The independent reviewer
identified the off-shell principal bridge and the direct annihilator
construction above, removing the unnecessary Lagrangian-covector detour.

One small exact readback is also needed: `fixedLift i (t,1)=1` follows by
evaluating `matrix_readback` at `(node+1,t)`, where
`matrix_identity_off_cutoff` and the exterior disc-coordinate identity
apply. The structure does not currently store this identity as a named field.

More explicitly, after returning from the auxiliary fixed Hilbert readout to
the original fibre, write the actual boundary-axis frame as `A(F_R)` and its
exterior limit as `A0`. Injectivity of `A0` in finite dimension gives
`||A0 c|| >= m0 ||c||` for some `m0>0`. For
`||A(F_R)-A0|| <= m0/2`, an actual plane vector `w=A(F_R)c` obeys
`||c|| <= (2/m0)||w||`, and therefore

`|ell(J0 w)| <= (2 ||ell o J0||/m0) ||A(F_R)-A0|| ||w||`.

The axis-frame function is already smooth in the fixed primary features, so
the feature estimate gives the required vanishing defect. Both angular
edges correspond to the same physical attaching side by
`discNeckLogPolar_angular_edges`; a second distinct limiting plane does not
have to be annihilated. The independent source reviewer found no missing
geometric hypothesis in this route, while explicitly retaining the need
to formalize and check the specialization.

## 5. Existing estimates make uniformity unnecessary for Newton existence

Two facts already hold for the same retained measured `W`.

**Centre residual.** In
`RetainedJointOriginalDiscWMeasuredCentreProfile.lean`, theorem
`RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile`
produces the literal same-row bound

`||F_epsilon(0)|| <= C exp(delta (|node| + 1/4)) sqrt(epsilon)`.

After fixing the finite assignment of attaching nodes, take the finite
maximum of the exponential factors. Thus there is one `A` with
`e_epsilon := ||F_epsilon(0)|| <= A sqrt(epsilon)` over the carrier.
The order of quantifiers is the original one: node assignment first,
constants second, scale last. No uniformity over unbounded nodes is used.

**Fixed source ball and quadratic remainder.** In
`RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean`, theorem
`exists_actual_uniform_measured_quadratic_remainder_on_source_ball` produces
one `rho0 > 0` and one `L > 0`, before face, node and scale, such that the
closed `rho0`-ball lies in the actual coordinate region and

`||N_epsilon(u) - N_epsilon(v)||
 <= L (||u|| + ||v||) ||u-v||`

on that ball. Here `N_epsilon(u) = F_epsilon(u)-F_epsilon(0)-D_epsilon u`,
and the theorem's literal constant is `L = 2 K B`.
The physical value-reader bound used in this deduction is uniform in
`RetainedJointOriginalDiscWMeasuredValueControl.lean`.

Suppose the actual restriction `D_epsilon|K_epsilon` is an isomorphism and
its inverse has norm at most `M_epsilon`. Put

`r_epsilon = 2 M_epsilon e_epsilon`.

On the closed `r_epsilon`-ball in `K_epsilon`, consider

`T_epsilon(u) = -Q_epsilon F_epsilon(0) - Q_epsilon N_epsilon(u)`.

If `r_epsilon <= rho0` and
`4 L M_epsilon^2 e_epsilon <= 1/2`, its Lipschitz constant is at most
`1/2`. Since `N_epsilon(0)=0`,

`||T_epsilon(u)|| <= M_epsilon e_epsilon +
                    L M_epsilon r_epsilon^2 <= r_epsilon`.

Banach's fixed-point theorem yields a unique zero on that ball, with
`||x_epsilon|| <= 2 M_epsilon e_epsilon`.
These are computations in the original norms. In particular:

- `M_epsilon = O((1+|log epsilon|)^q)` works for every fixed finite `q`.
- `M_epsilon = O(epsilon^(-alpha))` works whenever `alpha < 1/4`.
- With `epsilon = exp(-3R)`, a bound `M_R = O(exp(gamma R))` works for
  `gamma < 3/4`; any polynomial in `R` works.
- At the critical exponent `alpha=1/4`, the existing residual estimate
  alone gives no vanishing contraction product.

Using `max(1,M_epsilon)` if necessary, the condition
`M_epsilon^2 sqrt(epsilon) -> 0` also implies the smaller requirement
`M_epsilon sqrt(epsilon) -> 0`, so the corrections tend to zero in the
actual source norm and remain in its fixed coordinate region. Existing
same-regional-zero readback, regularity and finite-energy results can then
be applied without an inverse-uniformity premise. Continuity in positive
scale still requires the retained family identifications and continuous
operator/inverse construction; it is not supplied merely by pointwise
contraction.

This is a weaker requirement for the **existence construction**, not a
completed replacement for the full inverse/correction/coverage contract.

## 6. The downstream obstruction to declaring the repair complete

The original `collar-coverage--disc-value-uniqueness` asks for **one positive
value tolerance** over the complete small-scale family, and applies to an
arbitrary regional sliced zero `y`. It does not assume that `y` is in the
Newton source ball.

The already proved actual value-dependent estimate is in
`RetainedJointOriginalDiscWMeasuredRemainder.lean`, theorem
`exists_actual_uniform_measured_value_remainder`. Setting its second
argument to zero gives

`||N_epsilon(y)|| <= 2 K ||V_epsilon y|| ||y||`.

For a sliced zero, the inverse gives only

`||y|| <= M_epsilon e_epsilon +
         2 K M_epsilon ||V_epsilon y|| ||y||`.

The immediate absorption therefore requires
`||V_epsilon y|| <= 1/(4 K M_epsilon)` and then proves
`||y|| <= 2 M_epsilon e_epsilon`.
If `M_epsilon` grows, this tolerance shrinks. Mere convergence of the
physical coordinate values to zero does not imply this inequality:
for example, `M_epsilon = |log epsilon|` and
`||V_epsilon y|| = |log epsilon|^(-1/2)` have a divergent product.

Possible genuine repairs are distinct mathematical tasks:

1. Prove a quantitative rate for the normalized nearby **solutions**, strong
   enough that `M_epsilon ||V_epsilon y|| -> 0`, and carry that exact rate
   through the existing coverage inputs.
2. Establish a sharper inverse/remainder composition estimate exploiting
   the long-neck constant mode, so that the nonlinear absorption constant
   stays uniform even though the full inverse norm grows.
3. Use a consistent alternative gluing norm and reprove all actual-source,
   physical-value, readback and coverage transfers with their precise
   constants. A norm change cannot be hidden behind a restricted inverse.

No one of these has been established by the sources inspected here.
Likewise, a shrinking Newton radius gives uniqueness only on that radius,
not on the original uniform `rho`-ball of the retired correction-family
contract. It would be misleading to replace the uniform inverse action by
an inverse-growth statement while silently strengthening another action's
coverage premises.

## 7. Honest workload accounting

The proposed local-S obstruction needs actual coefficient freezing, frozen
compatibility/covector and actual plane-trace freezing. These adapters should
not be presented as a completed local-S theorem before they are proved and
reviewed. A repaired gluing proof still needs the actual normalized inverse
with an upper growth bound, the physical position/scale normalization,
positive-scale continuity, and a valid uniform or quantitative uniqueness
argument that recovers arbitrary approaching native strips.

The Newton requirement can be weakened without changing any norm, and its
precise admissible inverse growth is now clear. This prevents pursuing an
unnecessarily strong analytic estimate. It does **not** presently eliminate
an open obligation, and it does not justify a numerical reduction in the
active registry.
