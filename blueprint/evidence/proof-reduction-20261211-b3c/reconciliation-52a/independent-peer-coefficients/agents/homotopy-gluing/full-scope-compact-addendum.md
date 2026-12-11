# Full-scope addendum: compact and moving relative homotopies

Status: UNDER REVIEW. Read-only source/mathematical audit at base5540b7a7cd6707adc3952da36af914702e7d9579. No compilation, canonical edits, source edits or external models. This extends the earlier gluing, nonlinear, frozen-source continuity and small-value arguments to EVERY original compact A->B->A relative problem retained by parameter-data, as well as the previously audited moving-cylinder branch.

## 1. Scope correction and retained problem tags

Do not interpret the repeated moving-cylinder assumptions in the current H-node prose as permission to discard the compact isolated-end comparison homotopies. For each original compact problem tag q retain its own original compact target M_q, form, fixed lower/upper embeddings j_(q,0),j_(q,1), ordered endpoint data A_q,B_q, original full chord carriers, selected forward/reverse families Qf_q,Qr_q, selected parameters bf_q,br_q, one relative parameter c*_q, original common weight and coefficient character. The actual compact homotopy is

  H_(q,T)=selectedCompactRelativeData Qf_q Qr_q bf_q br_q T c*_q.

Its relative parameter is ONE original Hilbert parameter, not the pair used by the moving family. All arguments below are per original tag. Original finiteness of the required tag/configuration sets permits only the same finite maxima/minima after the selections. No new family, endpoint or weight is selected. This is not a claim that the nine fixed-K PaperContinuation constructors already instantiate these relative H gluing families.

The full compact relatives are genuine current source objects. NativeRelativeContinuationCompactRelative.lean:41 defines selectedCompactRelativeData; :60 proves both complete exact A tails; :72 and :81 prove joint smoothness of its Hamiltonian and WHOLE actual almost-complex structure; :123/:134 give exact selected forward/reverse compact-window readbacks. It is false in general that J_H=J_A throughout the strip. Only its middle structure equals J_B (:144), while its central relative Hamiltonian difference tends to0 (:154). The deductions below do not assume any stronger equality.

## 2. Composition preglue in the compact branch

The fixed analytic boundary branes for this compact tag are L0=range(j0), L1=range(j1). They are the same original branes for A, B and their comparison solutions. Let z be the ORIGINAL complete middle chord of B matched by u1,u2. Choose its chord-flow coordinates ONCE from B and z, using ContinuationBreakingPreglue/EndCoordinates.lean:100 nonempty_chordFlowCoordinates_of_nondegeneratePair. Its actual original chord flow and inverse retain the whole time-dependent chord. If the original B is zero-Hamiltonian, the existing zeroHCoordinates specialization is also available, but this proof does not need to assume that extra specialization.

Let C_z be those same coordinates, and define the literal physical splice

  U_(b,T)(s,t)=C_z.flow t (chartPreglue C_z.chart
                  (C_z.straight u1.map)(C_z.straight u2.map) T (s,t)).

The actual flow/back identities make this EXACTLY u1(s+T,t) for s<=-1 and u2(s-T,t) for s>=1. All whole end faces remain the original outer chord paths. Straightening sends the ORIGINAL shared middle chord to its chord-start point and moves the upper boundary to the inverse time-one flow of L1, while the lower stays L0; these are the precise ChordFlowCoordinates fields, not replacement labels. Splice.lean:248/:259 prove uniform straightened end convergence from the matching full faces.

StripGluingSmooth.lean:66 gives eventual buffered-neck target containment and :166 smoothness including both seams. Its fixed-boundary preservation theorem :182 now applies directly to the TWO whole straightened component boundaries (unlike the moving branch, which needed a neck-only boundary argument). Flow back by C_z preserves both original physical branes. Thus the original literal chart constructor has every required compact preglue property. H's varying J and relative Hamiltonian do not affect smoothness or fixed-boundary membership of this nonsolution preglue. Take a maximum over the ORIGINAL finite pair carrier before b. No residual estimate or solution claim is inferred from this construction.

## 3. Compact end preglue, both attaching signs

For fixed original tau0>0 and c*, selectedCompactRelativeData_ends supplies exact A coefficients on s<=-tau0 and s>=tau0+1. The boundaries are the original fixed branes everywhere. Therefore HomotopyEndBreakingPreglue/Generic.lean:51/61 NegativeExactTail/PositiveExactTail apply to this ACTUAL compact H_tau0 with cutoff T=tau0, and the same original A-chord flow coordinates. Its :251/:444 exists_negativeBreakingPreglueAt_of_tail / positive theorem retain the original central w, same autonomous representative v, complete matched chord and literal physical shifts. Those generic declarations are not restricted to the moving target.

This is the compact direct application of the already genuine arbitrary-tail preglue theorem. It does not invoke the moving-only wrapper paperHomotopyEndBreakingPreglues. The positive and negative original certificates supply their exact central/beyond formulas, source windows and full end paths. The original source references and retained objects are preserved.

## 4. Correct compact finite-feature packet, including varying J

Composition uniformity in T uses the ORIGINAL compact relative formula, not the moving translatedData formula. NativeRelativeContinuationCompact.lean:85/90 defines compactSplice/compactRoundTrip by two compatible Cayley interpolations. NativeRelativeContinuationCompactCore.lean:188-218 defines blendStructure/blend and proves smooth compatibility. Its exact ingredients are:

  J_f(s+T,t,m), J_r(s-T,t,m), J_A(t,m),
  beta(s), beta(T),
  h_f(s+T,t,m), h_r(s-T,t,m), h_A(t,m),
  epsilon(T) Qf.perturbation(c*)(s,t,m),

where beta is the original smoothTransition and epsilon=relativeScale(T). The inner compatible blend uses beta(s); the outer contraction uses beta(T). On the admitted large composition ray beta(T)=1, but retaining that original bounded scalar is harmless. No arithmetic average of almost-complex structures replaces the actual Cayley path.

The selected Kf/Kr are exactly autonomous on their original collars s<=0 and s>=1. Thus their coefficients and structures can be evaluated at the already defined bounded source clocks q_+=boundedLength1(s+T), q_-=boundedLength1(s-T), without changing them. The central perturbation has fixed original compact source support, so a separate bounded central clock q0 suffices there. Include the ORIGINAL finite feature tuple

  (t,q_+,q_-,q0,beta(s),beta(T),epsilon(T))

alongside the original compact tube/frame features. Each scalar and its needed physical first source jets has bounds independent of T. Translation changes the argument of a bounded smooth clock, not its derivative bounds. On T>=1, epsilon=exp(-T), and all derivatives needed in this finite-dimensional scalar are bounded. The selected c* is frozen; one does not bound an independently varying Hilbert parameter.

On these compact scalar ranges and the compact original target, the selected coefficient/structure functions are smooth. Compatible Cayley interpolation remains smooth on this actual compact family of original compatible structures; the original compatibility theorem supplies its domain. Thus the actual full J_H and Hamiltonian vector field, with all needed target derivatives, have finite uniform bounds as smooth functions of these finite features. Append these slots to the ORIGINAL common natural readout (which ignores equation-only slots). Its physical tube, radius, state source, actual frame, inverse frame and native readbacks remain unchanged. The same compact-feature/closed first-jet ball construction yields the actual FixedCoefficients fields used by the nonlinear deduction. This is the compact alternative to the earlier moving-only J_A feature formula.

For compact end breaking, tau=tau0+sigma stays in the ORIGINAL fixed small positive interval, and R is the independent physical attachment neck. Exact tails are uniform in that parameter interval; the existing compact bounded-clock coefficient theorem below packages them. All sigma derivatives are bounded on the original compact sigma range, compact feature/background, finite source cap and compact target. Constants are independent of R. No e^(delta R) loss is introduced: sigma dependence is supported in a physical source cap about the unshifted central w, independent of R.

These are the uniform finite-dimensional inputs for BOTH original nonlinear actions and BOTH value-uniqueness applications. They do not prove the actual geometric uniform-frame construction; it remains a full original Open producer. Bare r0/Lambda bounds on unrelated per-neck tubes would still be insufficient.

## 5. Compact frozen source: exact arbitrary-readout theorem

The precise compact analogue of the arbitrary moving coefficient constructor is

  NativeRelativeContinuationSectionCompactCoefficients.lean:302
    compact_coefficients_of_retained_readout.

It takes an ARBITRARY supplied SpatialStripTube S, smooth retained finite readout, actual first-jet background/domain, bounded source clock and smooth ambient normalization. There is NO native-centre or hMap premise. It returns G,F smooth jointly in the original geometric/Hilbert parameter and original fibre, with actual principal/zeroth readbacks on the WHOLE original fibre ball for

  selectedCompactRelativeData Qf Qr bf br p.1 p.2.

The target is compact sphere product; its original ambient embedding/normalization supplies the constructor's i/normalize hypotheses. The geometric readout and domain remain the original frame's. Adding the bounded clock is only product-feature bookkeeping at one fixed finite reference parameter.

SectionCompact.lean:156 compact_coefficient_freeze depends only on the actual zeroth native readback hFnative. For every admitted parameter, EVERY state fibre value in the original ball, and |s|>=|reference tau|+2, the coefficient is exactly the original reference coefficient. Its proof uses compact_exact_local_tails, not a native centre. SectionCompact.lean:173 compact_section_realizes DOES require a native centre, so it is NOT used at the preglue.

Fixed compact boundaries allow the initial compact frame witness to choose T_(R,sigma)=S_R for all sigma, BEFORE C is selected. The physical tube and trace planes are literally independent of sigma. Only its actual residual changes with H_(tau0+sigma). This is an implementation of the original existential fixed-source frame construction; it is not equality between independently selected tubes, nor an additional geometric hypothesis. An already selected different tube could not be silently replaced.

Define the actual compact joint/frozen section by

  E_a(x,tau)=original e_a+spatialRelativeSection_a(x,tau,c*).

Native/SpatialRelativeSection.lean:81 proves C-infinity without a centre equation. The original offset addition preserves derivatives. Its :94 reference equality and the actual same-tube coefficient identities identify E_a(x,reference tau)=ORIGINAL F_a(x) on the whole open original region. The offset-aware expansion in frozen-source-addendum.md section2 applies verbatim; compact_coefficient_freeze removes the cutoff at EVERY completed regional state. Neither J independence nor a relative shear is used in that algebra.

## 6. Every compact local IFT zero is native, including finite energy

Let x be ANY original regional completed zero of this compact actual joint/frozen section, at its ACTUAL admitted tau. It is not assumed to be the selected C or a smooth-core state.

- The offset-aware completed formula gives the actual coefficient weak CR equation in the ORIGINAL weighted raw-jet slots. This is exactly the earlier proof using SpatialStripOffsetEquation.lean:56 and RelativeJetSection.lean:87, with the original nonzero e retained.
- The actual principal coefficient squares to minus identity, because it is the full J_Htau in the SAME frame. Smoothness of BOTH J_H and Hamiltonian is supplied by CompactRelative.lean:72/81. The generic interior weak bootstrap applies to these actual coefficients.
- Both boundary labels are the original fixed Lagrangian embeddings. ContinuationSmoothRecovery/Boundary.lean:fixed and the lower-level continuation_completed_physicallySmooth_at_fixed_edge apply to the same arbitrary tube/state/weak equation. There is no moving track graph or planar gauge. This gives physical smoothness on the entire CLOSED strip for every such zero.
- Original full end paths and boundary corners are already true for EVERY regional tube map; no equation is needed for them. The same compactified square supplies uniform full-time end limits.
- The SAME tube's smooth inverse-readout theorem gives core membership from physical smoothness without a reference equation. Actual coefficient/physical residual identities then promote the restored zero to the actual pointwise H_tau PDE. The native-centre convenience theorem is never invoked at U_a.

Finite energy needs a compact alternative to the moving J_H=J_A argument:

1. The ORIGINAL preglue centre U_a has ambient longitudinal derivative in L2. For composition use its literal two shifted exterior maps and the existing component L2/readout sources, then PreglueLp.lean:83/91. For end breaking use its original negative/positive preglue certificate and :133/:152. Every full chord is retained; no constant-path substitution is made.
2. If a native compact H_tau0 input component needs its L2 input without a normalized0/1 collar theorem, there are two exact routes. Its original full end-rate supplier plus continuation_centre_memLp_longitudinal_two applies at arbitrary finite tails. Alternatively, exact A tails compress the ACTUAL J_Htau0 to a finite source cap; on that cap times [0,1] times compact M, compatibility gives a positive minimum of omega(v,Jv) on the ambient-unit tangent bundle. Exact tails give the same bound outside. Its already given actual native finite energy and PDE then imply L2 of its longitudinal derivative. This changes neither the original weight nor the source and works equally for Kf/Kr. In zero-dimensional cases the derivative vanishes and the assertion is immediate.
3. FramedEnergy.lean:58 framedSection_physicalLongitudinal_memLp_two applies to EVERY regional x whose literal S_a.map(x) is smooth, irrespective of its PDE or zero status. Original delta>0 and centre L2 therefore give the ambient derivative of g=S_a.map(x) in L2. In the compact branch g is already the actual physical map for all tau; no inverse-gauge step or exterior shear comparison is required.
4. Fix the ACTUAL tau of this zero. CompactRelative.lean:60 gives exact A tails on s<=-tau and s>=tau+1. On a finite intervening source cap, J_Htau(s,t,m) is smooth on a compact set [-L,L]x[0,1]xM. It therefore has a finite ambient operator bound. On both tails it is exactly J_A(t,m), also bounded on [0,1]xM. Hence its ACTUAL full structure is bounded on the WHOLE strip; it is not identified with J_A in the middle.
5. The actual PDE gives density(H_tau,g)=omega(v,J_Htau(s,t,g)v), v=partial_s g. The original smooth form and the preceding actual-J bound yield |density|<=B||partial_s(incl o g)||^2 for this map. Squared L2 is integrable; density measurability and domination prove the exact original finiteEnergy field. The same argument can be uniform over a fixed local tau interval by using one common exact-tail cap, but no such uniform energy bound is needed for native membership.

These steps fill EVERY ContinuationStrip field for EVERY local completed zero: same map, actual datum/time/c*, original fixed branes, whole end paths, closed-strip smoothness, pointwise PDE and actual density integrability. This is the needed local-IFT recovery and does not assume a compiled all-compact-H gluing wrapper exists.

## 7. Frozen continuity and value uniqueness, full compact branch

Composition: freeze the ACTUAL original S_(b,a), construct its compact auxiliary E_(b,a)(x,tau) from section5, with exact reference equality to F_(b,a). Original pointwise inverse/remainder and correction decay give Neumann invertibility at the SAME original correction x_(b,a). Fixed-source IFT gives a local source branch. Section6 recovers every branch zero as a native compact H_(tau,c*) strip. Original compact native-coordinate membership and original small-value uniqueness then identify it with the original C at the ACTUAL tau. Only physical C0 continuity of the literal preglue and fixed source reader is used; its varying J is already inside E.

End breaking: freeze ORIGINAL F_(e,a)(x,sigma), with the compact constant tube S_a and actual H_(tau0+sigma). The compact physical phase is built from the SAME original v/reference chart and test. The compact-support BCF superposition proof of phase smoothness in the external recentering r, x and sigma still applies. Here the tube does not depend on sigma, which only simplifies it. The exact all-state phase pullback gives (lambda_a,0), and the unchanged original sliced inverse yields augmented Neumann invertibility. The local IFT branch has actual unknown time tau0+sigma(r); section6 supplies native membership for EVERY branch zero. Original coordinates, exact phase and value uniqueness give the SAME PAIR equality with C. No source gauge across R is needed.

Both native topologies retain the actual geometric parameter, original relative parameter and compactified map. The compact branch uses its original SINGLE relative parameter type; the product/subspace native-continuity argument is otherwise identical. No all-orders infinite-neck jet conclusion is inferred from finite-neck local continuity.

Value uniqueness: the exact quasilinear formula from value-uniqueness-addendum.md remains valid, with the compact actual P_sigma and f_sigma. In the compact branch these coefficients include the actual sigma derivative of J_H as well as the Hamiltonian derivative; they are not frozen to J_A or to J at tau0. The centre forcing c_R(sigma) is supported on |s|<=|tau0|+2 by compact_coefficient_freeze. Joint compact coefficient/Hadamard bounds give

  ||N_R(x,sigma)||<=K(||V_R x||+|sigma|)||(x,sigma)||

for EVERY regional state with small values and actual small sigma, regardless of source norm. Its complete c_R'(0) column includes original frame/residual derivatives. The ORIGINAL inverse range ker(lambda_R)xR and abstract SliceValueClose on that ORIGINAL product source absorb and enter the SAME original Newton ball, giving PAIR equality with C. Composition is the state-only version. Thus no extra value-uniqueness premise appears in the compact branch.

Nonlinear remainder: section4's actual finite features give the same uniform state-only generic theorem for compact composition. The original compact end residual has the same product-source formula and fixed weighted-window support used in the Hessian proof of frozen-source-addendum.md section7. Parameter derivatives of J_H are INCLUDED in P_sigma,B_sigma,c_R and are bounded by the original compact smooth coefficient packet; the identical Hessian bound proves the original joint remainder. No moving-shear identity is imported.

## 8. Recovered index/derivative transport is a separate surviving task

This addendum proves construction of literal preglues, analytic value/remainder deductions, local completed-zero native recovery and continuity of the SAME physical/native curve. It does NOT identify the derivative in an independently retained native/Fredholm chart with the gluing-tube derivative at the corrected zero. It does not identify coefficient-labelled polygon classes with the collared/capped geometric class used by the actual-index identity.

Therefore do NOT delete a paid composition-recovered-native-regularity or end-breaking-recovered-native-phase-regularity action if its full ledger contract/consumers now require that fixed-map derivative/index transport. The frozen-source proof shows it is unnecessary ONLY for obtaining continuity; it does not discharge its independent recovered-index use. Preserve cylindrical-comparison--actual-index-attachment and every exact original recovered-index/chain-index obligation unless the separate index audit proves them. No net Open count is asserted by this addendum until the full required-scope ledger assigns those consumers.

## 9. Integration conclusions and unchanged work

For each original compact tag, the earlier preglue, compact-coefficient nonlinear, fixed-source continuity and small-value deductions have a full fixed-boundary compact alternative with its actual varying compatible J. The compact arbitrary-readout and all-state-freeze source theorems are exact, and all-local-zero finite energy uses compact source-middle bounds plus exact tails. The moving branch keeps its previously audited relative shear and J_H=J_A property ONLY where that exact theorem applies.

Both branches still require the genuine original frame geometry, actual inverse/splicing estimate, exact original phase construction, weighted native coordinates, global closeness, physical-jet convergence, full class/index/energy convergence, native topology and proper-ray/two-sided collar route. No external generic fixed-K constructor is counted as a realization of these missing H producers. Retain all original source/parameter/weight/coefficient witnesses and quantifiers; the tag ledger must preserve compact cases even if old graph prose repeatedly described only the moving branch.
