# Original H small-value uniqueness from the quasilinear residual

Base: 5540b7a7cd6707adc3952da36af914702e7d9579. UNDER REVIEW. Proposed retirements: continuation-homotopies--composition-value-uniqueness and continuation-homotopies--end-breaking-value-uniqueness. Proposed replacement Open cost: ZERO; net decrease2. No source/canonical edits or builds performed. This is a complete mathematical deduction from the actual original compact-coefficient/readout and sliced-inverse contracts, with exact source components. It must not be justified by the source-norm quadratic remainder alone.

## Decision and boundary

Both original conclusions follow by value-form absorption in the ORIGINAL sources. The end proof uses the product source X_R x R, its ORIGINAL product norm, the ACTUAL sigma of the unknown zero, and inverse range ker(lambda_R) x R. The parameter column remains the complete derivative of the original restored equation, including the derivative of the frame applied to its nonzero centre residual. Nothing is set to sigma0 or to a solution centre.

The required uniform compact coefficients are precisely the same actual finite-dimensional coefficient construction used for the nonlinear-remainder deduction in frozen-source-addendum.md section7. They are derived from the CURRENT binding common natural readout/compact feature choice in the uniform-frame producers, the literal translatedData formula and the canonical relativeMovingTube. No new geometric premise or new uniform estimate is being requested of a narrower predecessor. If that common actual coefficient/readout attachment is not retained, neither this deduction nor the prior nonlinear deduction should be credited from bare numerical frame bounds.

## 1. Original spaces, reader and coefficients

Fix one original composition pair b, or end-breaking configuration e=(v,w,tau0), with all the already selected graph/stage, A, opposite members, complete end/chord paths, relative parameter c*, original positive weight delta and coefficient character unchanged. In the end case fix an admitted ORIGINAL physical neck R.

Use the ORIGINAL state source X_R=StripW1p(delta,planes_R,4), target Y_R=StripLp(4), state region O_R, sigma interval (-eta_e,eta_e), actual restored equation F_R and actual centre offset e_R=F_R(0,0). For composition omit the sigma factor and set e_T=F_T(0). No weighted norm is recentered.

Let

- V_R:X_R -> BCF(Point,fibre) be the ORIGINAL physical continuous-value reader fullBoundedValue;
- A0_R,As_R,At_R be the ORIGINAL weighted raw value, longitudinal-derivative and transverse-derivative readers into Y_R;
- w(s,t)=exp(delta*abs(s)).

The original source is the closed subspace of its triple weighted raw-jet L4 carrier. Its component readers therefore have norms at most a fixed original source constant (equal to1 in the displayed triple-max norm). In particular all three are bounded by C_A||x|| with C_A independent of R. The physical/raw value identity is V_R x = w^(-1) A0_R x almost everywhere. These are the maintained StripW1p reader identities, not an asserted invariance under translation.

For end breaking, the sigma tube is exactly

  T_(R,sigma)=relativeMovingTube W forward S_R tau0(tau0+sigma).

Its source, value, core, region and radius are unchanged (MovingTube.lean:87-99). The coefficient maps on the original background B_R(z) and fibre ball are

  P_R(sigma,B,v) = actual continuationPrincipalInFrame of H_(tau0+sigma),
  f_R(sigma,B,v) = actual continuationZerothResidualInFrame of H_(tau0+sigma).

They are the SAME maps from moving_coefficients_of_retained_readout (MovingCoefficients.lean:74); that theorem takes arbitrary nonsolution-centred readouts. All old offsets and native identities are retained. The canonical joint equation is spatialRelativeSection plus e_R (current980c frame contract), not an independently chosen section.

For composition, at EACH T use its SAME actual P_T,f_T read by the common actual compact coefficient packet. The generic state-only theorems below quantify arbitrary K; K may be H_T under that universal binder. No fixed-K BreakingFrameFamily is substituted for the H family.

## 2. Exact formula for every regional completed state

Define the fibre Hadamard coefficient

  B_R(sigma,B,v)=integral_(t=0..1) D_v f_R(sigma,B,t v) dt.

Analysis/LocalHadamardFactor.lean:36 fiberHadamardFactor_eq_integral and :74 sub_eq_fiberHadamardFactor_apply prove the exact identity

  f_R(sigma,B,v)-f_R(sigma,B,0)=B_R(sigma,B,v) v.

The base value need NOT vanish. The fibre ball is the original convex open tube ball. :50 contDiffOn_fiberHadamardFactor proves smoothness on that genuine open domain, including the sigma parameter in B. No extension through the boundary of the domain is used.

Define the original parameter-centre contribution as an element of the SAME Y_R:

  c_R(sigma)(z)
    = w(z)[f_R(sigma,B_R(z),0)-f_R(0,B_R(z),0)].       (1)

It is supported in the fixed ORIGINAL physical window |s|<=L_e=|tau0|+3, independent of R, by Moving.lean:146 moving_coefficient_freeze and MovingFreeze.lean:48 all-state identity tails. Its L4 realization is exactly the existing relative-window-weight construction. c_R(0)=0. This definition keeps c* fixed and varies only the actual geometric parameter tau0+sigma.

For EVERY x in O_R and admitted sigma, the original restored section has the following identity in Y_R:

  F_R(x,sigma)=e_R+As_R x
    + P_R(sigma,B_R,V_R x) At_R x
    + B_R(sigma,B_R,V_R x) A0_R x+c_R(sigma).          (2)

Proof, including the potentially dangerous nonzero offset:

1. SpatialStripOffsetEquation.lean:56 spatialOffsetSection_ae gives the original reference restored section as

     e_R+spatialSection_0(x)
       =As_R x+P_R(0,B_R,V_R x)At_R x+w f_R(0,B_R,V_R x)

   almost everywhere, for EVERY completed regional x. Its centre premise is the original offset identity; no hzero is used.
2. Analysis/RelativeJetSection.lean:87 adds the actual principal difference times At_R x and the actual zeroth difference times the original cut-window weight. Exact ALL-STATE freezing removes that cutoff, since the difference vanishes outside |s|<=L_e. This yields

     F_R(x,sigma)=As_R x+P_R(sigma,B_R,V_R x)At_R x
                        +w f_R(sigma,B_R,V_R x)

   almost everywhere. This is the offset-aware formula proved in frozen-source-addendum.md section2.
3. Subtract/add f_R(sigma,B_R,0), and apply the exact Hadamard identity and w V_R x=A0_R x. Split w f_R(sigma,B_R,0) as the ORIGINAL e_R plus (1). This is (2).

Every operation is in the original Y_R. Equation (2) is not restricted to smooth-core states, to a source-norm ball, to zeros, or to the selected correction C. Large weighted derivatives are allowed: they are exactly the L4 slots on its right side.

For composition the identical proof with no sigma/c term gives

  F_T(x)=e_T+As_T x+P_T(B_T,V_T x)At_T x+B_T(B_T,V_T x)A0_T x. (3)

This also follows directly from ContinuationBreakingValueUniqueness/Core.lean:235 norm_spatial_offset_remainder_le_value; that theorem allows a nonsolution centre and uses the ACTUAL derivative of the retained equation.

## 3. Global regional fibre domain and uniform constants

Choose finite numbers r1>0 and s1>0 with closedBall(0,r1) strictly inside the ORIGINAL fibre ball and [-s1,s1] strictly inside the ORIGINAL sigma interval. These are fixed before R; for composition there is no s1. The original common compact background/feature packet and smooth P_R,f_R imply uniform derivative bounds on

  original compact background set x [-s1,s1] x closedBall(0,r1).

The readout and actual equation coefficients are the ones already fixed by the uniform-frame producer. The elementary finite-feature construction in the nonlinear deduction keeps the selected c* fixed, uses bounded shifted continuation-source clocks and relativeScale(T) in [0,1] for composition; for end breaking it uses the original finite sigma interval and compact-support gauge. Thus it gives one Lipschitz constant L>=0, independent of the gluing neck, such that for every actual background value B_R(z), |sigma|<=s1 and ||v||<=r1,

  ||P_R(sigma,B_R(z),v)-P_R(0,B_R(z),0)||
       <= L (|sigma|+||v||),
  ||B_R(sigma,B_R(z),v)-B_R(0,B_R(z),0)||
       <= L (|sigma|+||v||).                         (4)

This uses mean value along the segment (t sigma,t v), which remains in the genuine product interval/fibre domain. Smoothness of the Hadamard coefficient was proved with sigma among its parameters. No bound on ||x|| is used to get (4).

For an arbitrary regional x with ||V_R x||_infinity<=nu<=r1/2, ALL its values lie in that same smaller ball. Its raw derivatives can be arbitrarily large, but remain in the original L4 source. That is precisely the global regional domain needed for value uniqueness. We do not apply a theorem whose sole domain is an original small SOURCE-NORM ball.

The parameter centre term c_R is C-infinity in sigma as a map into Y_R: its BCF coefficient superposition is smooth and then applied to the FIXED original L4 window, via Analysis/RelativeJetSection.applyWeightedCoefficient. The same compact derivative bounds and exact fixed support give ||c_R''(sigma)||<=C_c for |sigma|<=s1, uniformly in R. Explicitly one may take a finite pointwise second-derivative bound times

  exp(delta L_e) * volume([-L_e,L_e] x [0,1])^(1/4).

This is the ORIGINAL weighted window norm, bounded independently of R. There is NO exp(delta R) factor, and no use of weighted translation as an isometry. Because all sigma dependence is frozen outside that window for every admitted sigma, all its sigma derivatives are also supported there.

Taylor's formula in the original Banach target therefore gives

  ||c_R(sigma)-c_R'(0)sigma|| <= (C_c/2)|sigma|^2.    (5)

The derivative c_R'(0) is NOT merely a Hamiltonian derivative with the old frame held fixed. It includes the actual inverse-frame/shear derivative multiplying the generally nonzero preglue residual. Keeping f_R as the full ACTUAL zeroth coefficient makes (1),(5) retain that term automatically. SpatialRelativeSection.lean:161 parameter_at_center has no hzero premise and gives exactly this original compact-window parameter column.

## 4. The actual derivative and value-form remainder

The original equation is genuinely C-infinity by spatialRelativeSection_contDiffOn plus the ORIGINAL nonzero offset (and state-only spatialSection_smooth for composition). Differentiating (2) at the ORIGINAL origin gives its actual centre derivative

  D_R(x,sigma)=As_R x+P_R(0,B_R,0)At_R x
                +B_R(0,B_R,0)A0_R x+c_R'(0)sigma.    (6)

For the products involving At_R x and A0_R x, parameter/state derivatives of their coefficients multiply zero at x=0, so no additional terms occur in (6). The c_R'(0) column is retained. This is the SAME derivative inverted by the original sliced uniform-inverse action, not an auxiliary native operator or a derivative in a different norm.

Let p=(x,sigma), v=||V_R x||_infinity and s=|sigma|. The original remainder N_R(p)=F_R(p)-e_R-D_R p is EXACTLY

  [P_R(sigma,B_R,V_R x)-P_R(0,B_R,0)]At_R x
   +[B_R(sigma,B_R,V_R x)-B_R(0,B_R,0)]A0_R x
   +c_R(sigma)-c_R'(0)sigma.                         (7)

By (4), coefficient multiplication L-infinity x L4 -> L4, the original raw-reader bound and (5),

  ||N_R(p)|| <= 2 C_A L(v+s)||x||+(C_c/2)s^2
             <= K(v+s)||p||,                        (8)

where K=2 C_A L+C_c/2 is independent of R. The last inequality uses ONLY the ORIGINAL product norm inequalities ||x||<=||p|| and |sigma|<=||p||. It does not renorm the product or change M.

Equation (8) holds for EVERY original regional p whose values and sigma are in the displayed smaller finite-dimensional ranges. It makes no source-norm assumption on p. Thus it is strictly the value-form estimate required by the original action; it is not inferred from ||N(p)||<=C||p||^2.

For composition (3) gives the same estimate with s=0:

  ||N_T(x)|| <= K ||V_T x||_infinity ||x||.           (9)

The existing state-only Core.lean:168/235 theorem proves exactly this estimate directly, and Core.lean:273 framed_section_remainder_le_value is universal in the actual K and centre. Its compact-Lipschitz input is the same packet above; no fixed-K gluing-family wrapper is invoked.

For an explicit product physical reader, define

  Vhat_R(x,sigma)(z)=(V_R x(z),sigma).

It is bounded linear into BCF(Point,fibre x R), by constantParameterFeature and the original V_R. Its norm at p is max(v,s), using the ORIGINAL product max norm. Equation (8) implies

  ||N_R(p)|| <= (2K)||Vhat_R p||_infinity ||p||.       (10)

The two original premises v<=nu and s<=nu are precisely ||Vhat_R p||<=nu. This is the requested generic product-source reader; it neither changes sigma nor adds a phase on w.

## 5. Absorption in the exact original inverse range

Composition: let Q_T be the ORIGINAL inverse of D_T on the full state source. Then D_T Q_T=id, ||Q_T||<=M and Q_T.range=X_T. Every unknown regional zero y is in that exact range.

End breaking: let H_R=ker(lambda_R) x R with its inherited ORIGINAL product norm. Let Q_R:Y_R->X_R x R be the original inverse of D_R|H_R composed with its isometric inclusion. Then

  D_R Q_R=id, ||Q_R||<=M, Q_R.range=H_R.

These are immediate identities of the SAME original restricted isomorphism. The unknown p=(y,sigma) belongs to this range by the original phase-kernel premise. sigma is retained as its actual second coordinate. No source gauge, chart change or kernel exchange occurs.

Choose nu>0 below r1/2,s1/2 (end) and with

  2M(2K)nu<=1

for end breaking, or 2MKnu<=1 for composition. The harmless factor2 comes from v+s<=2nu. All constants are chosen before the gluing neck, with only original finite-carrier minima/maxima if a common choice is desired.

Apply the genuinely generic abstract theorem

  Polygon.Close.norm_le_of_zero_mem_range

in Unconditional/Polygon/Close/SliceValueClose.lean:72, with E=X_R x R, F=Y_R, actual f=F_R, actual D=D_R, original Q=Q_R, A=M and kappa=2K for end breaking. This theorem has NO fixed-K, manifold, state-only or spatial-source restriction. Equivalently Core.lean:95 norm_le_two_inverse_centre_of_value_remainder gives the slightly sharper projected-defect bound.

For every such regional zero,

  ||p||<=2||Q_R e_R||<=2M||e_R||.                   (11)

The composition instance gives exactly the original requested conclusion ||y||<=2M||F_T(0)||. The end instance gives (11) for the ENTIRE pair (y,sigma), in its original norm; its requested equality conclusion follows next.

## 6. Enter the SAME original Newton ball; identify the SAME C

Let r_C>0 be the ORIGINAL radius of the once-selected correction family C, and x_C (or p_C=(x_C,sigma_C)) its ORIGINAL selected zero. The pointwise Newton conclusion already gives uniqueness in the ORIGINAL ball closedBall(0,r_C) intersect Q.range, for the ACTUAL same F. It does not depend on strong-source or native continuity.

The original residual bound and original uniform frame/target readback imply e_neck->0 in the SAME original Y. Choose N1>=the existing C threshold so

  2M||e_neck||<=r_C

for every admitted later neck. This increases the threshold only; it does not select a new inverse, state, radius, datum, phase, weight or parameter. If desired, the same projected-defect decay follows from the selected C's norm decay and Core.lean:76 norm_inverse_centre_le_of_quadratic, without a bound on D's norm.

Equation (11) places every unknown small-valued regional zero in that exact original Newton ball. The abstract theorem

  Polygon.Close.eq_of_zero_mem_range_of_remainder_value

(SliceValueClose.lean:91) now gives equality with the SAME original C, using its original huniq predicate. This can equally be applied directly after (8)/(10). No new Newton zero is constructed.

For end breaking equality is the PAIR equality

  (y,sigma)=(x_(e,R),sigma_(e,R)).

Thus tau0+sigma is exactly the selected correction's actual homotopy time. It is not replaced by tau0 or adjusted during normalization. Both signs of end attachment use this identical argument on their original source, original phase kernel and original same selected v,w.

## 7. Original quantifiers, consumer rewrite, net cost

The composition result is per original complete pair b with one positive nu_b and late threshold; its constants are independent of T. The end result is per original complete e with one positive nu_e and late threshold; its constants are independent of R. Both original finite carriers may be combined by minima/maxima AFTER the unchanged selected data, weight and c* are fixed, exactly as their original contracts permit. There is no uniformity before all unbounded nodes, no finite sample, and no reselection of graph/stage/end/chord/coefficient witnesses.

Retire the two original value-uniqueness applications with ZERO replacement Open actions if this proof is independently accepted. Their surviving consumer cylindrical-comparison--identify-end-complexes must retain the original actual uniform frames/coefficient formulas, original uniform inverses, pointwise coherent C, original residual decay and original Newton-radius uniqueness. Preserve the original nonlinear-remainder input for that Newton ball (whether still an Open supplier or independently retired by its separate direct compact-coefficient deduction). Do not reintroduce the discarded global equation/source continuity; nothing in this proof uses it.

The weighted coordinate membership, full-strip closeness, original all-state phase construction, physical jet convergence, native topology, proper-ray and two-sided coverage conclusions remain unchanged. No native strip or energy/index/class attachment is used to manufacture the absorption estimate; the unknown zero's original algebraic regional/phase premises suffice.

## 8. Source acceptance and honest limitation

This note does not claim a fresh Lean implementation or all-H-family compiler acceptance. The reusable abstract absorption theorem already allows the product source; the actual value estimate has been derived explicitly from the unchanged original equation and its actual common compact coefficient data. It is a mathematical direct-application candidate, not an assertion that the generic fixed-K family constructor already realizes H.

The only integration failure condition identified is omission of the currently binding actual compact coefficient/readout witness. If the original frame action is rewritten as merely a numerical r0/Lambda bound on unrelated per-neck tubes, the uniform (4)/(5) would no longer follow and both value actions must stay Open. With the CURRENT same-readout and canonical-relative-section construction retained, no new geometric premise remains.
