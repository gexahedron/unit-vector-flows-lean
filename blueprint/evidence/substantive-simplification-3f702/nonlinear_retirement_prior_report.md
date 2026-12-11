# Independent referee: the two additional nonlinear cuts

Base5540b7a7cd6707adc3952da36af914702e7d9579. Scope is **§7 only** of `/private/tmp/homotopy-gluing-b3c/frozen-source-addendum.md`; no acceptance of its other new arguments is implied. I independently read the active original node contracts, the named coefficient/readout constructions and their proof bodies. No compilation, canonical edit, Git mutation or subagent was used.

## Verdict

**ESTABLISHED WITH CORRECTIONS as two inlined mathematical deductions from the unchanged, still-Open uniform-frame constructions.** Retire the composition and end-breaking nonlinear-remainder actions, retain/substitute their original prerequisites. Net two Open obligations removed, zero new adapters, with no Lean-status promotion for a new exported application theorem.

The current uniform-frame evidence genuinely already binds the common natural readout, original compact feature set, true source first-jet bounds and same restored physical section. The argument does **not** hold for arbitrary tubes satisfying only numerical frame bounds. No stronger coefficient package should be inserted as a new hypothesis of that producer. Rather, the explicit finite-clock construction below derives its required smooth coefficients and constants from its existing readout and actual literal H formula.

Corrections that must enter the integration mathematics:

1. `relativeScale(T)=smoothTransition(T)*exp(-T)` (`NativeRelativeContinuationScale.lean:25–29`), not exp(-T) on all nonnegative T. Append both gate and scale to the bounded features, or take an originally allowed composition threshold at least1 and state this explicitly. Do not silently use the false global equality.
2. For the end term B use the **fibre Hadamard factor** of the actual zeroth coefficient, not f/v. Its C2 bounds require sufficient higher derivatives of f; these exist because the common readout and coefficient maps are C-infinity. Mention this rather than assuming a bare C2 bound on f implies a C2 bound on B.
3. Keep the original nonzero offset e_R. The parameter-only term is `c_R(sigma)=w(s)[f_R(sigma,0)-f_R(0,0)]`, with w=exp(delta|s|). State its L4 Hessian estimate using the fixed physical window. It is not a second freely selected offset and is not discarded.
4. Apply the estimate to the **literal original** equations on their original ball. If a smaller coefficient-domain radius r is used, it is an analytic restriction of the same original readout/map, not a reselected frame/tube/source. Agreement of smooth-core physical readouts plus original continuity/density, or the all-completed-state offset expansion below, identifies the same F there.

## Original contracts really supply the geometric inputs

Composition uniform frames already require one positive tube radius and jet bound before the neck, and current evidence explicitly requires `exists_uniformCompactNativeTube_natural` before every neck and C, the original compact feature set, actual spliced transports and same planar shear. End-breaking uniform frames explicitly fix

```
T_(R,sigma)=relativeMovingTube W forward S_R tau0 (tau0+sigma)
```

with 0<eta≤min(1/2,tau0/2), the original sigma-zero FramedSectionAt, unchanged source, trace planes, radius, reader, region and exp(delta|s|) convention. It requires the generic original-readout coefficients and relative section plus the **original nonzero centre residual**. These are current binding evidence choices, not assumptions newly invented by §7.

`ContinuationEquationContinuity/FramesNaturality.lean:95–113` constructs the common smooth natural readout at fixed compact actual frame features. Its body at163–193 proves the vertical derivative at0 is the actual frame matrix, proves it injective, then invokes `exists_compact_fiberDerivative_radius` and chooses one common positive radius. Thus uniform near-fibre injectivity follows from actual compact geometry; no uniform inverse/Fredholm hypothesis is added.

For the coefficient domain, `ContinuationBreakingFrames/UniformTube.lean:357–372`, `exists_uniformCoefficientDomain`, takes a compact jet set whose zero-fibre readout derivative is injective and readout lies in the ambient open domain. The proof uses the open coefficient domain and generalized tube lemma to give one open U containing the compact jet set and one r>0 with `U×ball0r` inside that domain. This is precisely what is needed; pointwise inverse bounds were not silently promoted to uniform bounds.

The original genuine jet bounds place all backgrounds in `K_feature × closedBall0Lambda`. Appending finitely many uniformly bounded clock values and first source derivatives preserves compactness. `MovingSections.lean:173–233` already gives the exact construction pattern: common KFeat/KJ, actual vertical injectivity, uniform coefficient domain, smooth principal/zeroth functions, original readout and true-jet `FixedCoefficients` fields. Its proof is inspected as reusable finite-dimensional machinery, not incorrectly applied as an all-H theorem.

## Composition: the fixed-coefficient construction is complete

Let q be the original common natural physical readout, with its original compact feature set and first source jets, and let T≥0 be the original physical composition neck. No reparametrization of state maps or original weighted norm is made.

Choose once the bounded smooth scalar clock `b=continuationBoundedLength1`. Its exact values and inequalities are in `HamiltonianImageContinuationWeightedClock.lean:68–112`: b(r)=r on[-1,1], b(r)≤-1 for r≤-1, and b(r)≥1 for r≥1; it is constant outside[-2,2]. Therefore for **every** original perturbation parameter, physical target and time t,

```
K.perturbation a ((r,t),y)=K.perturbation a ((b(r),t),y).
```

Proof: on[-1,1] the arguments agree; on r≤-1 both longitudinal arguments are≤0 and both perturbations vanish; on r≥1 both are≥1 and both vanish. The vanishing statements are `MovingData.lean:158–173` and hold for every target. Hence target gradients also agree; this is equality of smooth Hamiltonian functions, not a map reparametrization or an unsupported pointwise gradient estimate.

Append to the old feature: t,b(s+T),b(s-T), the original round-trip shear clock, g(T)=smoothTransition(T), and epsilon(T)=relativeScale(T). Their ranges have compact closure, uniformly in T. The source derivatives of b(s±T) are bounded by the fixed compact-transition derivative of b, because translating its argument changes neither the derivative range nor its bound. Derivatives of the round-trip clock are differences of two translates of the fixed smooth transition derivative (`MovingClock.lean:42–56`); all needed finite source jets are uniformly bounded. g and epsilon are constant in s,t and lie in[0,1] for T≥0. Their source derivatives are zero. Existing original feature bounds are unchanged.

With these features, the literal H Hamiltonian is

```
H_A(t,y)-g*[K1.perturbation(bplus+epsilon*c1)((a_plus,t),y)
          +K2.perturbation(bminus+epsilon*c2)((a_minus,t),y)].
```

This is exactly `MovingRelative.lean:191–207`, with a_plus=b(s+T),a_minus=b(s-T). The selected relative c* is fixed. The affine parameter paths bplus+epsilon*c1 and bminus+epsilon*c2 have compact images of epsilon∈[0,1]; no compactness of an infinite-dimensional Hilbert ball is used. J_H=J_A exactly (`MovingRelative.lean:108–110`), so the principal structure depends only on t and the actual target.

The old readout ignores added equation slots. The actual shear is still read through the original bounded clock, including its **true first source derivative** in the background. The native coefficient formulas `NativeSelectedContinuationSectionCoefficients.lean:75–88` are explicit: principal is the smooth left inverse of the vertical readout derivative composed with J and that derivative; zeroth includes BOTH horizontal source derivatives of the same readout and the actual Hamiltonian vector field. At90–119 their body proves smoothness on the actual injective/readout domain. The same chain-rule proof works with the displayed finite-feature Hamiltonian; there is no unbounded s,T entry left.

On the fixed compact jet set and a smaller closed fibre ball inside its common open domain, these C-infinity maps and their fibre Hadamard factor have finite derivative bounds. `LocalHadamardFactor.lean:50–71` proves the latter smoothness; no centre equation is assumed. The coefficient fields are therefore the existing ones on the same tubes, and fixed before T. The actual section retains its e_T offset.

Consequently `ContinuationBreakingNonlinear/Core.lean:116–142` (fibre Lipschitz bound at the same FramedSectionAt) or152–174 (`exists_fixedRemainderConstants`) gives one original-source radius rho>0 and K≥0 before T. The latter theorem supplies exactly the closed-ball inclusion and original Frechet-remainder estimate, not just pointwise smallness. Its proof at162–173 derives fibre Lipschitz constants by compactness, invokes the genuine Sobolev reader bound and applies the same-equation quadratic estimate. Finite many b permit the already allowed common minima/maxima. No original inverse, correction, continuity, class or convergence input is consumed.

## End breaking: actual sigma support and original product norm

Fix the original configuration e, tau0>0 and eta≤min(1/2,tau0/2). Fix R but retain its actual S_R and original source X_R. `MovingTube.lean:87–100` proves the sigma tube has the **same** value reader, radius, core and region by rfl. At153–160 it is exactly S_R on the fixed physical tails |s|≥|tau0|+2, for every completed state. The stronger neighborhood identity for every target is `MovingFreeze.lean:48–59`; its proof is an actual source-neighborhood statement.

`moving_gaugeZeroth_local_tails`, same file72–98, proves full zeroth-coefficient equality at every fibre value and actual nearby neck, allowing both relative parameters; it uses both true source derivatives of the gauge. Thus it is legitimate to differentiate this equality in sigma and fibre on the admitted open interval. The principal equality on the same tails follows directly from the all-target neighborhood identity, unchanged inverse frame and J_H=J_A. It is not an assertion that only centre residuals agree.

Put L=|tau0|+3. Every positive-order sigma derivative of either actual coefficient vanishes outside |s|≤L, independently of R. The varying physical H windows are contained in this fixed interval for all admitted sigma, and the relative shear is also identity there. No support around ±R and no exp(delta R) weight factor enters.

Let V_R be the original physical value reader and A0,As,At the original already-weighted raw jet projections. The latter are `StripSpatialSection.lean:37–38` and `StripNonlinearSection.lean:37–44`: fixed L4 projections composed with the completed source subtype inclusion. Their norms are bounded independently of trace planes/R. `SpatialStripUniformValue.lean:31–53` gives C_delta>0 with ||V_R||≤C_delta uniformly over every moving trace space at the original nonnegative weight. This is the original growing-jet norm; no weighted translation is declared an isometry.

Writing f_R(sigma,z,v) for the actual zeroth coefficient, define B_R by its fibre Hadamard factor and P_R as the actual principal coefficient. The exact original equation is

```
F_R(x,sigma)=e_R+As x+P_R(sigma,V_Rx)At x
                  +B_R(sigma,V_Rx)A0 x+c_R(sigma),
c_R(sigma)(z)=exp(delta|s|)[f_R(sigma,z,0)-f_R(0,z,0)].
```

This equality holds for all completed regional states. `SpatialStripOffsetEquation.lean:56–85` in `Floer/V4/PairExistence/` proves the fixed-reference all-state offset expansion without hzero; `Analysis/RelativeJetSection.lean:87–95` adds the original principal/zeroth differences. The relative cutoff equals1 on the fixed inner window and the full coefficient difference vanishes outside it, exactly the algebra of `Native/SpatialRelativeWeakEquation.lean:94–103`, now retaining e_R. This justifies the formula rather than assuming the preglue solves an equation.

Common finite features and original true jet bounds give uniform first/second (sigma,v) derivatives of P_R,B_R on a compact smaller sigma interval and closed fibre ball. The sigma derivatives of the actual literal H/gauge formula are bounded there because tau0 is fixed and its interval is compact. This involves no derivative in the gluing neck R.

Since c_R and its derivatives have fixed support,

```
||D²c_R(sigma)||_L4 ≤ C_f ||exp(delta|s|)1_(|s|≤L)||_L4
                    ≤ C_f exp(delta L)(2L)^(1/4).
```

The open-strip width is1. This constant is independent of R. Smooth dominated differentiation of this finite-window formula gives the actual Banach derivatives; mere pointwise smoothness on an infinite strip would not suffice.

Choose rho>0 with rho<eta/2 and C_delta*rho<r/2, in the same original X_R×Real product norm. Both coordinate projections have norm≤1 (for the canonical max product norm). The closed product rho-ball lies in the **unchanged** joint region and the positive actual tau interval. Let C_A bound the raw-slot norms, C1,C2 bound coefficient derivatives and C3 the c_R Hessian. For h,k in the original product source,

```
D²[P_R(sigma,V_Rx)At x](h,k)
 = DP_R[k_sigma,V_Rk_x]At h_x
  +DP_R[h_sigma,V_Rh_x]At k_x
  +D²P_R[(h_sigma,V_Rh_x),(k_sigma,V_Rk_x)]At x.
```

Its L4 norm is bounded by

```
[2C1(1+C_delta)C_A+C2(1+C_delta)^2 C_A*rho] ||h|| ||k||.
```

The B_R*A0 term is identical; As is linear, e_R constant, and c_R contributes C3||h||||k||. All constants are independent of R. This controls the **joint** Hessian including sigma-sigma and mixed terms; applying a state-only theorem to X_R×Real would not establish it.

Integration along segments in the convex original ball gives ||DF_R(p)-DF_R(0)||≤D||p||, and `StripGluingNewton.lean:40–59`, `quadratic_estimate_of_derivative_bound`, returns precisely

```
||N_R(p)-N_R(q)|| ≤ D (||p||+||q||)||p-q||.
```

The finite original e carrier permits common constants if a consumer requires them. This proof supplies every original condition, including closed-ball inclusion, the actual centre derivative and nonzero offset. It does not use or solve a gluing inverse, physical phase, source gauge, nonlinear correction, native coordinate coverage or high-jet convergence.

## Integration/accounting

Retire only these two duplicate mathematical actions:

* `continuation-homotopies--composition-nonlinear-remainder`;
* `continuation-homotopies--end-breaking-nonlinear-remainder`.

At **each** original consumer substitute the removed action's three original needs, retaining their exact selected witnesses:

| Removed action | Direct consumers at baseline5540 |
| --- | --- |
| Composition remainder | composition-physical-jets; composition-value-uniqueness |
| End remainder | end-breaking-physical-jets; end-breaking-value-uniqueness |

For composition substitute composition-preglue,composition-preglue-error,composition-uniform-frames. For end breaking substitute end-breaking-preglue,end-breaking-preglue-error,end-breaking-uniform-frames. The original Open frame constructions and all their old ancestry remain; natural readout/compact true-jet/exact residual bindings must be copied into the integration evidence, not weakened to bare bounds. Archive the full removed records and source references. Preserve frozen positions and rebuild actual blueprint under its ordinary status/structure policy.

The two estimates are consequences of the unchanged required construction, not new accepted native formalization. Net Open change is−2, new geometric/native adapters0. No other §7+ claim is consumed. Original-contract snapshots and consumer replacements are in `original-contracts.json`; inspected source/proposal hashes are in `source-bindings.json`.

