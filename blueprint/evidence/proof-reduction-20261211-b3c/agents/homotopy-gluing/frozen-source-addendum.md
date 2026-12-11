# Frozen-source refinements: full functional-analytic audit

Base and scope: 5540b7a7cd6707adc3952da36af914702e7d9579, original 52-Open frontier. UNDER REVIEW. No Lean compilation or source/canonical edit has been performed. This note gives a mathematical deduction with explicit source components; it does not claim that a new exported end-to-end Lean theorem has been accepted. Keep the conservative two-adapter integration until a fresh independent referee checks this addendum.

## Verdict proposed for independent review

The frozen-source HG2 and HG3 hypotheses can be derived from the UNCHANGED exact physical readout, coefficient, nonzero-offset, relativeMovingTube and phase contracts already binding on the original uniform-frame producers. No new geometric premise or global neck-continuity requirement is needed. The key missing-looking ingredients are (a) an offset-aware expansion on EVERY completed regional state, and (b) a compact-support superposition argument for the phase observation. Both are proved below. Native recovery is for EVERY local IFT zero, not only the old selected correction.

If accepted, the two newly charged local adapters can be removed: the six original global neck/frame/source/equation continuity refinements are replaced by direct deductions (net6 rather than net4). The separately proposed HG1 composition preglue remains subject to its own review. No inverse, original residual estimate, native coordinate membership, full-strip closeness, original phase construction, jet convergence, class/index/energy-convergence or proper-ray obligation is claimed solved here.

The nonlinear applications are assessed separately near the end. Their proof has an explicit common-coefficient attachment criterion; a generic theorem head alone is not credited.

## 1. Exact retained inputs, with no arbitrary-family substitution

At each original gluing neck a freeze the ACTUAL previously chosen sigma-zero spatial tube S_a and its original trace planes, weight delta>0, completion X_a=StripW1p(delta,planes_a,4), target Y_a=StripLp(4), open region O_a, radius, value reader V_a, compactified map reader and original nonzero offset e_a. The source norm is the original growing-jet norm; the physical multiplier is exp(delta*abs(s)). No translation or recentering of this norm is used.

The full current uniform-frame evidence binds the construction to one smooth natural finite-dimensional physical readout with compact feature set and bounded first feature jets, chosen before the correction family. This was the explicit original witness choice in 0afad-final/native-continuity-review.md and is repeated in both current frame records. At homotopy end breaking the source is FIXED in sigma by the literal constructor

  T_(a,sigma) = relativeMovingTube W forward S_a tau0 (tau0+sigma).

Its value/core/region/radius are the old ones, definitionally; MovingTube.lean:87-99. Its physical map is the exact original relative shear of S_a.map(x), :106-118. The producer's joint equation is precisely the original relative section plus e_a, as explicitly recorded in 980c/end-breaking-energy-review.md, section "The restored nonsolution section ...". This is not a new selected tube or an assumption that an arbitrary tube equals it.

For composition the original S_(b,a) is also frozen literally. We use its same arbitrary-readout local H extension for |tau-a|<1. This is auxiliary ONLY in the continuity proof. We do not replace the original neck-varying equations or their selected zeros. Later native-coordinate and value-uniqueness reconstruction identifies the auxiliary local solutions with those exact original zeros.

Existing sources:

- MovingCoefficients.lean:74 moving_coefficients_of_retained_readout: arbitrary base S, smooth readout, bounded source clock, actual first-jet background/domain -> smooth actual H principal/zeroth coefficients on the WHOLE original fibre ball. No solution-centre premise.
- Moving.lean:142-155 moving_coefficient_freeze: actual H tails + coefficient readback -> zeroth coefficient frozen for abs(s)>=abs(reference neck)+3, for EVERY fibre value in the original ball. This theorem's included input is hFnative; u/hMap is not an input.
- Native/SpatialRelativeSection.lean:81 spatialRelativeSection_contDiffOn: C-infinity in the ORIGINAL Banach source and parameter on region x parameter, with no centre equation.
- :94 spatialRelativeSection_reference: at the reference parameter, the same completed spatial section.
- Moving.lean:161 moving_section_realizes and MovingZero.lean conveniences DO require a native centre. They are NOT used at the preglue. The offset expansion below replaces exactly that unavailable convenience.

## 2. Offset-aware relative formula on every completed regional state

This algebraic lemma is independent of graph geometry, index, solution smoothness, chosen correction or parameter-section atlas.

Let S be the retained tube; B(z) its original bounded first-jet background; p0 the reference parameter; G(p,B,v), f(p,B,v) its smooth principal/zeroth coefficient maps. Let e in Y be the ORIGINAL offset, satisfying

  e(z)=w(z) f(p0,B(z),0) almost everywhere,
  w(z)=exp(delta*abs(s)).

Write xi=Vx, Ds(x)(z)=(x.val z).2.1, Dt(x)(z)=(x.val z).2.2. These are the original weighted raw derivative slots; xi(z)=w(z)^(-1)(x.val z).1 almost everywhere. Let chi_L be the accepted relative cutoff, equal to1 for abs(s)<=L. Assume the existing all-state freeze f(p,B(z),v)=f(p0,B(z),v) for abs(s)>=L.

Define

  E(x,p)=e + S.spatialRelativeSection(B,U,p0,G,f,L)(x,p).

For EVERY x in O and admitted p,

  E(x,p)(z)
    = Ds(x)(z) + G(p,B(z),xi(z)) Dt(x)(z)
        + w(z) f(p,B(z),xi(z))                 (1)

almost everywhere on the original open strip.

Proof with exact source components:

1. SpatialStripOffsetEquation.lean:56 spatialOffsetSection_ae gives, with NO hzero,

     e+spatialSection_p0(x)
       = Ds x + G(p0,B,xi) Dt x + w f(p0,B,xi).

   Its only centre premise is the original e identity. It already handles completed states and the fibre-Hadamard subtraction exactly.
2. Analysis/RelativeJetSection.lean:87 relativeJetSection_ae adds

     [G(p,B,xi)-G(p0,B,xi)] Dt x
       + w chi_L [f(p,B,xi)-f(p0,B,xi)].

   Every term belongs to the SAME original Y; the compact-window weight is the existing memLp_relativeWindowWeight, not a recentered norm.
3. For abs(s)<=L the cutoff is1. For abs(s)>=L the bracket is0 by the existing ALL-STATE freeze. Therefore the cutoff term is exactly w[f(p,B,xi)-f(p0,B,xi)]. Add and cancel. This is (1).

This is literally the proof of SpatialRelativeWeakEquation.lean:53 with its hzero base replaced by the already proved offset formula. No new estimate is required. In particular e is never set to0.

If E(x,p)=0, multiply (1) by w^(-1)>0. SpatialStripWeakCR.lean:49,57 and the original source's weak-derivative identity yield

  coordinateWeakDerivative x (1,0)
    + G(p,B,xi) coordinateWeakDerivative x (0,1)
    + f(p,B,xi)=0                              (2)

almost everywhere. This is precisely SpatialStripOffsetEquation.lean:94's multiplication argument, with the parameter frozen at its ACTUAL value p. No smooth-core premise is used.

At p=p0, (1) agrees with the original restored F_a(x) on the ENTIRE original open region. The actual coefficients there agree with its retained coefficients by their native identities in the SAME tube; relativeMovingTube at its reference parameter is that tube, including its inverse frame. Thus E(x,p0)=F_a(x) in the ORIGINAL Y for all x in O. Equality on this open region identifies the derivatives at x_a exactly; there is no chart-transport adapter.

## 3. C-infinity of the original frozen equations

For composition, take p0=(a,c*) and freeze c*. MovingCoefficients supplies G,f after appending the existing bounded source clock continuationBoundedLength(abs(a)+2) to the old finite features (readout ignores this extra clock). At fixed a this is a bounded smooth feature with compact closed range. The original source, tube, region, radius and e_a do not change. The coefficient constructor has exactly the original H_(tau,c*) native readbacks for relativeMovingTube(S_a,a,tau). The freeze radius is abs(a)+3. Define E_a by Section2. SpatialRelativeSection_contDiffOn plus addition of the CONSTANT ORIGINAL e_a makes E_a C-infinity near (x_a,a). Reference equality is F_(b,a). There is no common source ball across a and no continuity assertion about F_(b,tau).

For end breaking this is not even a new auxiliary definition: the current frame producer already specifies

  F_(e,a)(x,sigma)
    = e_a + spatialRelativeSection_a(x,tau0+sigma,c*).

The same theorem makes it C-infinity on its original joint open region. Addition of the generally nonzero e_a preserves every derivative. This derives C1; it is NOT inferred from the quadratic-difference bound. The correction p_a is strictly inside the original Newton ball, so all these derivatives are ordinary Frechet derivatives at an interior point of the SAME original completion.

## 4. Every local completed zero is an ACTUAL native H strip

This statement quantifies arbitrary x in the original region (and admitted actual sigma/tau) with the relevant offset-aware equation zero. It does NOT quantify only the selected C or use its jet convergence.

### 4a. Original traces and complete chord faces

relativeMovingTube_chords, _upper and _lower_iff (MovingTube.lean:124-151) preserve both complete end paths pointwise and carry the regional lower side onto the exact original H_tau track; the upper side is unchanged. The all-state map is continuous on the compactified square. The actual endpoint-corner values therefore remain the original ones. FramedSectionAt.full_chord_limits (SmoothRecovery/Ends.lean:51) uses only continuity and exact faces, so uniform convergence along the ENTIRE time interval follows for these same maps.

### 4b. Interior regularity for every zero

By Section2 the completed state has the original weak derivative and solves the coefficient equation (2). The coefficients are smooth in z and fibre, and their principal square is minus identity because they are the actual continuationPrincipalInFrame of H_tau in the actual gauged tube. This is the identity proved in NativeSelectedContinuationZeroChartsInterior.lean:40. Apply TauCeti.contDiffOn_of_isWeakCauchyRiemannOn exactly as in ContinuationSmoothRecovery/Interior.lean:51-132. That proof uses only the weak equation, actual principal identity, smooth coefficients, regional fibre membership and positive/nonnegative weight. It has NO native-centre or selected-C premise. It gives smooth coordinate xi and literal physical map on the interior.

### 4c. Closed-strip boundary regularity for the round-trip track

Use the generic actual-boundary theorem NativeSelectedContinuationZeroChartsFixedBoundary.lean:49 continuation_completed_physicallySmooth_at_track_edge and :69 fixed_edge. Their inputs are the arbitrary tube/state, actual coefficient weak equation, geometric track graph and traces. They do not require a fixed-K all-nine paper selector or a centre solution.

The actual lower graph at this fixed H_tau is

  g_tau(s,q)=planarGaugeMotion W (compactClock forward tau (stripParameter s)) (j_lower q).

MovingTracks.lean:98 supplies smoothness of that clock in physical s. NativeSelectedContinuationZeroChartsMovingTrack.lean:69 movingTrackGraph_isSmoothEmbedding applies to ANY smooth clock, so applies to this round-trip clock verbatim. Each slice is the original lower embedding for profile(forward,tau,stripParameter s); profile_eq_shear and lowerTrack_eq_support identify it with the original track, and lowerSlice_isLagrangian gives its Lagrangian property. The upper embedding is the same fixed original one. Thus all generic boundary inputs are already the original H geometry, not an extra moving-totally-real premise.

This proves the literal gauged physical map smooth on the whole CLOSED strip for EVERY completed zero in the local region.

### 4d. Actual pointwise physical equation

Inverse relative shear, with its fixed finite parameters, shows S_a.map(x) smooth on the closed strip. Existing ContinuationBreakingZeroReadback.mem_core_of_smooth (Generic.lean) applies to the ORIGINAL sigma-zero FramedSectionAt; it needs this smoothness, not its reference equation. Thus x is in the old core. relativeMovingTube_core is literal equality, so x is also in the actual gauged tube's core.

Use the smooth-core coefficient/frame identity (frame_continuationResidual_eq_coefficients) with the ACTUAL parameter p and the coefficient identities. Section2's restored equation gives actual weighted framed physical residual0 almost everywhere. The actual smooth residual is continuous on the open strip; measure full support promotes this to zero everywhere, exactly the argument in MovingZero.lean:70-126 (but using the offset-aware identity instead of the false hzero convenience). The frame is an isomorphism and w>0. This is the original H_tau equation; no reference equation is substituted.

### 4e. Finite energy for EVERY such zero

Let g=relativeMovingTube(S_a,reference,tau).map(x) and f=S_a.map(x). Both are smooth by the preceding argument and inverse gauge. The ORIGINAL preglue centre U_a has longitudinal ambient derivative in L2: for composition use the literal exterior formulas, component original end-rate estimates, and PreglueLp.lean:83,91; for end breaking use its accepted actual negative/positive preglue certificate and :133/:152 with the SAME original w,v and complete chord. This argument concerns the retained U_a at the reference parameter, not a new preglue.

ContinuationFiniteEnergy/FramedEnergy.lean:58 framedSection_physicalLongitudinal_memLp_two applies to EVERY regional x whose original physical S_a.map(x) is smooth. It assumes neither x zero nor a PDE for f nor selected-C membership. The original delta>0 and original preglue L2 therefore give the ambient longitudinal derivative of f in L2.

For tau in the original local interval, the relative gauge is IDENTICALLY the identity on both physical source tails |s|>=|reference neck|+3 for ALL target points and ALL states (MovingFreeze.lean:48 and MovingTube.lean:153). Hence g=f there. Smoothness bounds the intervening compact middle; PreglueLp.lean:91 memLp_two_longitudinal_of_exterior gives the derivative of g in L2. No weighted translation is used.

Finally translatedData_sameComplexStructure (MovingRelative.lean:108) identifies the ACTUAL J_Htau with J_A, independent of s. The actual equation says continuationDensity(H_tau,g)=omega(v,J_A v), v=partial_s g. The same compactified g has compact image. Smooth J_A and the original ambient two-form bound on [0,1] times that compact image imply

  |continuationDensity(H_tau,g)| <= B ||partial_s(incl o g)||^2

for some finite B for THIS map. This is exactly the already reviewed 963e composition-energy and 980c end-energy deduction. Squared L2 is integrable; density measurability and domination prove the ORIGINAL energy field. No uniform energy bound or energy-convergence theorem is claimed.

The map, full end paths, actual boundary labels, closed-strip smoothness, actual pointwise equation and actual density integrability now fill every field of ContinuationStrip(H_tau,original tracks,original full ends), Floer/ContinuationCore.lean:75-87. This is universal local-zero recovery, not an inference that a convenient native-centre theorem applies at U_a.

## 5. Compact physical phase is jointly Banach smooth

Freeze e,a, the original reference phase Phi, reference augmented chart C, original smooth compact cutoff beta and covector ell, and old anchor a0. Its exact original definition is NativeTrinePhysicalPhaseSlicesPhysical.lean:73. At p_a=(x_a,sigma_a) and r=a, the original phase action gives domain membership and Phi(shift_a T_(a,sigma_a).map(x_a))=lambda_a(x_a)=0, with the SAME exact pullback for every original x,sigma.

Let K=tsupport beta. It is compact inside the OPEN physical strip. Let V_a x be the original bounded value reader. After the horizontal measure-preserving change of variable w=z+(r,0), the phase observation is

  Psi(r,x,sigma)
    = integral beta(z+(r,0)) * ell( C.symm(
         z+(r-a0,0), T_(a,sigma).tube(z,V_a x(z)) ).2 ) dz.       (3)

The phase integral is legitimate on a compact support; the horizontal shift preserves the ORIGINAL strip measure (the source lemma used in PhysicalPullback.lean's hshift).

Here is the domain argument that makes (3) a genuine C-infinity Banach map rather than formal differentiation of a W1,4 translate.

1. At (a,p_a), the inverse tuple is in the OPEN C.target on all z in K-(a,0), by the exact original phase domain. Its graph is compact. By continuity, choose a small compact thickening K0 of K-(a,0), still in the open strip, on which that target membership still holds at (a,p_a).
2. Shrink the ordinary real r interval, sigma interval and original Banach source ball about x_a. The original bounded-linear V_a controls sup changes. Compactness of K0 and finite-dimensional continuity retain inverse-target membership uniformly for every z in K0. Make r's interval small enough that EVERY shifted support K-(r,0) lies in K0. The domain is an OPEN neighborhood of (a,p_a); no common neighborhood in a is needed.
3. On K0, the finite-dimensional kernel

     H(r,sigma,z,v)=beta(z+(r,0))*ell(C.symm(
          z+(r-a0,0),T_(a,sigma).tube(z,v)).2)

   is smooth on the actual open inverse-chart domain. The tube/shear is jointly smooth in its finite-dimensional sigma,z,v entries, from the SAME natural readout/relative gauge; on K0 the source is interior. No arbitrary extension outside the inverse domain is used.
4. Restrict V_a to K0, a bounded linear map X_a -> BCF(K0,fibre). The feature map

     (r,x,sigma) -> [z -> (r,sigma,z,V_a x(z))]

   is affine bounded between the actual Banach spaces. Its closed range at each point is compact and contained in H's OPEN domain. Analysis/BoundedOpenComposition.lean:70 contDiffOn_boundedOpenComposition proves C-infinity of its superposition in the BCF sup norm.
5. Integration over K0 is a bounded linear functional: ||integral h||<=volume(K0)||h||_infinity, and volume(K0)<infinity. Its composition with that superposition is C-infinity. Since beta vanishes outside K0 for all admitted r, this is EXACTLY (3), the ORIGINAL physical phase, not a new cutoff phase.

No derivative of x with respect to z was taken. The parameter r moves the smooth kernel after change of variables, not the general W1,4 representative in sup norm. At r=a the all-state/all-sigma exact pullback identifies Psi(a,x,sigma)=lambda_a(x), so D_(x,sigma)Psi=(lambda_a,0) at p_a. No continuity of lambda_R in R or any source gauges is required.

## 6. Original IFT zeros and exact continuity of C

The original nonlinear difference estimate and actual C-infinity equation imply, for q in its interior ball,

  ||DN(q)|| <= 2K ||q||.

Proof: differentiate N(q+th)-N(q), divide by |t|, and use K(||q+th||+||q||)||h||, then let t->0. For a common sufficiently late original threshold, 2MK||q_a||<1/2 by the SAME selected correction's exponential original-norm decay. Neumann inversion gives the original derivative at q_a invertible on the original prescribed slice (or full source in composition). This does not infer C1 from the difference bound; C-infinity was proved in Section3.

Composition: E_(b,a)(x,tau) is C-infinity, E(x_a,a)=0, and D_x E(x_a,a)=DF_(b,a)(x_a) by exact reference equality. Its fixed-source inverse gives a local IFT branch x(tau). Section4 recovers EVERY zero of that branch as an actual native H_(tau,c*) strip h(tau), through the SAME original g_(b,a).

End breaking: F_(e,a)(x,sigma) is the original C-infinity joint equation. Let L=DF_(e,a)(p_a), l(x,sigma)=lambda_a(x), H=ker l. Its restriction L|H is invertible by Neumann. Because lambda_a is nonzero, pick e0 with l(e0)=1. The augmented map (L,l) has explicit bounded inverse

  (y,t) -> (L|H)^(-1)(y-t L e0)+t e0.

Thus the C-infinity map

  (r,x,sigma) -> (F_(e,a)(x,sigma),Psi(r,x,sigma))

has invertible derivative in (x,sigma) at (a,p_a). Parameterized IFT gives (x(r),sigma(r)); Section4 gives native h(r), with ACTUAL time tau0+sigma(r). No derivative of the gluing family with respect to R is used, and no nonzero r-derivative of phase is needed.

In BOTH cases h is continuous in the actual product (time,c*,compactified physical map) native topology. The fixed tube map is continuous on its entire region (SpatialStripMapTopology.lean:90 continuousOn_map). The finite-parameter shear is jointly continuous on the full compactified square; its exact uniform finite-source tails extend continuity across both chord faces, using PreglueCompactification.lean:30 if needed. RelativeHomotopyChartCover/NativeCarrier.lean:10-14,41-52 defines the actual native topology as precisely that product/subspace compact-open topology. No derivative/index chart comparison is needed.

Now choose the ORIGINAL finite-carrier common threshold so correction displacement is smaller than the original coordinate radius and original value-uniqueness tolerance. Literal U and relative shear are physically C0-continuous in neck/sigma. Shrink each LOCAL IFT interval about a so h is within the same coordinate radius of its ORIGINAL moving-neck preglue. The unchanged native-coordinate actions put h in the ORIGINAL source and region for its ACTUAL neck/parameter. The actual residual readback gives a zero; in the end case Psi=0 and the ORIGINAL exact all-state phase pullback give lambda_r(y)=0. The unchanged value-uniqueness action then gives the ORIGINAL state equality, and for end breaking the PAIR equality including sigma. Hence h is exactly g_C locally. This proves raw continuity of the SAME once-selected C.

The strong-source and derivative-continuity refinements remain unproved and are simply unconsumed. No global continuity requirement is relocated into a new bundled node. The already required proper-ray action and two-sided every-tail coverage deductions stay unchanged.

## 7. Nonlinear remainder applications: exact sufficient structure and deduction

The generic source theorem ContinuationBreakingNonlinear/Core.lean:152 exists_fixedRemainderConstants is universally quantified over K, tracks, ends and centre, but requires ONE actual FixedCoefficients A across the family. It is legitimate for composition if that A is constructed from the already required common natural readout and actual H data; it is not legitimate merely because the numerical frame bounds have been named.

A complete mathematical construction of the needed finite feature is available from the ORIGINAL literal H formula. Append to the original common compact frame/readout feature:

- the width t;
- bounded longitudinal clocks for s+tau and s-tau, equal to those arguments on the ORIGINAL perturbation support (the continuation perturbations vanish on the exact collars);
- the original round-trip shear clock and, in its background, its true source first derivative;
- epsilon=relativeScale(tau)=exp(-tau) in [0,1] on the admitted ray.

The fixed relative parameter c* is NOT treated as an extra unbounded variable: the actual affine families are epsilon -> K1.data(bplus+epsilon*c*.1) and K2 analogously. Their epsilon range is compact and they are smooth. All other original data and c* are fixed. The actual J_H=J_A is independent of tau,s. The exact translatedData Hamiltonian formula (MovingRelative.lean:191-207) then depends smoothly on these finite entries and the physical target. The two shifted perturbations are evaluated at bounded clocks without changing values, because their source support and collar-zero laws are exact. These clocks and all required first source jets have uniform bounds independent of tau.

The readout itself ignores the added equation-clock slots. Its radius, physical tube, vertical injection, actual frameFeature and original source norm are unchanged. The old compact feature set times these bounded finite feature carriers is compact. The background set is that compact feature set times a closed first-jet ball. Smooth actual principal and zeroth coefficients are constructed by the same native finite-readout chain-rule formula as MovingCoefficients.lean, with the displayed literal H formula. Injectivity of the SAME readout's vertical derivative on the original ball and compactness on a smaller CLOSED fibre ball make its inverse coefficient domain open and give finite derivative bounds. This is finite-dimensional compactness, not a new right-inverse/Fredholm estimate. It supplies every FixedCoefficients field at Interfaces.lean:105-152. Every section's native readbacks and nonzero offset are the original ones. Consequently exists_fixedRemainderConstants applies unchanged to the original F_(b,tau), with rho,K before tau (and then finite maxima/minima before b).

For end breaking the state-plus-sigma derivative needs a direct product-source estimate; the state-only generic theorem is NOT itself applied to X x R. With original C-infinity compact readout, all sigma derivatives are bounded on its ORIGINAL compact sigma interval. ALL sigma dependence of the actual H coefficients/gauge is supported in the fixed physical window |s|<=L_e=|tau0|+3, independent of R. This is the exact all-target/all-state identity-tail theorem, not an inferred estimate. In particular its weighted window norm is bounded by exp(delta L_e) times a fixed finite-measure factor; there is no exp(delta R) factor.

Here is the explicit uniform Banach estimate. Let A0,As,At be the original weighted raw-value and derivative CLMs, whose norms are at most a fixed original source constant; let V be the physical value reader, with the existing uniform Sobolev bound ||V||<=C_delta independent of trace planes. After fibre Hadamard subtraction, the ORIGINAL joint equation has the form

  F_R(x,sigma)= e_R+As x
      + P_R(sigma,Vx) At x
      + B_R(sigma,Vx) A0 x + c_R(sigma),           (4)

where c_R(0)=0 and c_R is the original compact-window centre-coefficient difference. P_R,B_R are the actual smooth coefficient/Hadamard maps evaluated on the original bounded backgrounds. All their first and second fibre/sigma derivatives are bounded by constants C1,C2 on the compact background x closed(sigma interval) x closed(fibre ball). The compact-window c_R has ||D^2 c_R||<=C3 uniformly in R, by the same bound and the ORIGINAL weighted window measure. e_R is retained and has zero derivatives.

For h,k in the ORIGINAL product norm, the second derivative of the P term is

  DP_R[k_sigma,V k_x] At h_x
   +DP_R[h_sigma,V h_x] At k_x
   +D^2P_R[(h_sigma,V h_x),(k_sigma,V k_x)] At x.

Its norm is at most

  [2 C1(1+C_delta) C_At
     + C2(1+C_delta)^2 C_At rho] ||h|| ||k||.

The B term has the same bound with A0. The c term contributes C3||h||||k||. All constants are independent of R; they depend on the SAME fixed e,readout,weight and sigma interval. Choose rho>0 below the unchanged tube-radius/Sobolev bound and half the original sigma interval; the ORIGINAL closed product rho-ball lies in the same joint region. On it ||D^2F_R||<=D uniformly. The fundamental theorem along segments yields ||DF_R(p)-DF_R(0)||<=D||p|| and then

  ||N_R(p)-N_R(q)|| <= D (||p||+||q||)||p-q||.

This is precisely the original joint remainder conclusion, with the original centre offset and parameter column. It uses no source gauge, neck continuity or derivative of R-dependent features. Fixed e constants become common only by the original finite configuration carrier. StripGluingNewton.lean:40 supplies the final derivative-bound-to-quadratic implication.

Assessment: the analytic deduction above does not introduce a new geometric premise when the already required frame producer is implemented with its CURRENT common natural readout, original compact feature set and literal relative section. The finite-clock coefficient attachment must be explicit in any integration evidence; if those binding witness choices are omitted and the producer is reduced to bare numerical frame bounds, neither nonlinear retirement is justified. No all-nine fixed-K theorem is claimed to cover H automatically. A fresh referee should check (4), compact support and every original norm before counting additional nonlinear cuts.

## 8. Required integration boundaries

- Keep both actual uniform-frame constructions OPEN with their original natural readout, compact features, actual coefficients/nonzero offsets, exact H readbacks and uniform bounds. This note does not build them.
- Keep both uniform inverse constructions OPEN. These need geometric splicing and actual source/target/parameter-column realization.
- Keep original physical phase construction OPEN, including exact all-state/all-sigma pullback. Only its unused source-gauge dual-continuity refinement may be pruned.
- Keep native coordinates and whole-strip closeness OPEN. They remain essential in identifying the frozen IFT branch with the SAME C.
- Keep physical jets OPEN; no local closed-strip smoothness/finite-energy proof is mistaken for convergence of all jets at infinite neck.
- Keep class/index/energy convergence and the compactification topology OPEN, and keep both exact directions of the existing proper-ray/coverage route.
- Do not use any native-centre convenience theorem at a preglue. Do not set e_a=0. Do not infer joint smoothness from a quadratic bound. Do not infer native membership from smooth-core readback alone.

This addendum supplies the previously paid LOCAL hypotheses by explicit algebra, compact-support superposition, universal weak regularity and pointwise energy. It does not move the original global source continuity to another node. All conclusions remain UNDER REVIEW pending independent verification.
