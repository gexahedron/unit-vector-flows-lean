# Homotopy gluing reduction audit

Base: 5540b7a7cd6707adc3952da36af914702e7d9579; 52 Open / 660 active nodes.
Status: UNDER REVIEW. Read-only mathematical/source audit; no Lean compilation, source edits, canonical metadata edits, commits, pushes, or external-model calls.

## Proposed reductions and honest costs

| Candidate | Retire Open | New Open | Net decrease | Qualification |
|---|---:|---:|---:|---|
| HG1: literal composition preglue | 1 | 0 | 1 | Direct local applications reconstructed below; an independent referee must decide whether this is acceptable as an inlined application. No named all-composition theorem is claimed to exist. |
| HG2: local native branch instead of composition frame continuity | 3 | 1 | 2 | Pay explicitly for the recovered fixed-neck native derivative transport/invertibility. |
| HG3: local phase-native branch instead of end frame continuity | 3 | 1 | 2 | Pay explicitly for augmented native derivative transport/invertibility at recovered end maps. |

HG2 and HG3 together give 52 -> 48 Open after charging both adapters. With HG1, 52 -> 47. These are prospective counts, not accepted or integrated results. The two local derivative statements are separate actions; this report does not combine them into a bundled node. The uniform inverse, actual nonlinear remainder, physical jets, weighted coordinates, whole-strip closeness, original native topology, class/index/energy attachments and actual coverage all remain owed as before.

## HG1: exact literal composition preglue

Original action: continuation-homotopies--composition-preglue.
Consumers: composition-preglue-error, composition-nonlinear-remainder, composition-neck-continuous-frames. If HG2 is also adopted, the last consumer is pruned rather than rewritten.

Fix the original selected graph/stage, A, opposite selected members K1/K2, relative parameter c*, original weight delta and complete matched chord z. Use the actual centered zero-Hamiltonian chord coordinates at the INTERMEDIATE end. A concrete existing choice is HomotopyEndBreakingPreglue.coordinates hQ W s p b (!forward) Kminus he z (Main.lean:119-129), after only the existing equality of the positive K1 track and negative K2 track. This coordinate is selected from the original A and full z, not from either solution or either neck. EndCoordinates.lean:123-140 defines the actual zero-H coordinates with identity flow/back and preserves the complete chord by chord_eq; no new stationary path replaces z.

For b=(u1,u2), define on the physical strip

  U_(b,T)(s,t) = chartPreglue C_z.chart (stripMap u1.map) (stripMap u2.map) T (s,t).

Complete it with the original outer complete chord faces. For every b, smoothness and matching full faces imply uniform end convergence to z(0), including t=0,1. StripGluingSmooth.lean:66 eventually_commonChart_preglue_mem_target gives source/target containment on the BUFFERED neck [-2,2] x [0,1]. Its :166 eventually_contMDiffOn_chartPreglue gives smoothness on the entire closed strip, including both seams.

Do NOT apply eventually_chartPreglue_boundary globally: u1 and u2 have moving lower boundaries. Instead use the local lemma ContinuationBreakingPreglue/Coordinates.lean:462 chartPreglue_neck_mem. For |s|<=1 and T>=3, s+T>=1 and s-T<=0. The actual K1 positive collar and K2 negative collar are exactly the same intermediate fixed lower brane; NativeCylindricalSelectedComparisonInterfaces.lean:71-89 supplies those exact equalities. Thus the local chart lemma applies to that lower brane and to the unchanged fixed upper brane. NativeRelativeContinuationMovingTracks.lean:240-244 identifies that same lower brane with H_T's actual middle track.

For s<=-1 use StripGluingPreglue.lean:160 chartPreglue_left and MovingTracks.lean:226-230 lowerTrack_left. For s>=1 use :165 chartPreglue_right and MovingTracks.lean:233-237 lowerTrack_right. Hence the exterior equalities are literally u1(s+T,t) and u2(s-T,t), on the stipulated +/-1 windows. End faces are exactly the original outer paths, by the same formulas. The relative perturbation changes the equation only; its boundary does not change this construction. No residual estimate or solution claim is made.

Take a maximum of the finitely many original b thresholds and 3, before b. The original complete finite carrier is retained, not replaced by a finite sample. Its existing finiteness is the one already assumed in the old action. Keep every original prerequisite explicitly in each surviving consumer.

Raw generic smoothness signature:

  eventually_contMDiffOn_chartPreglue (psi : PartialDiffeomorph ...)
    (ha : a in psi.source) (hzero : psi a = 0)
    (hu : ContMDiffOn ... u (univ x [0,1]))
    (hv : ContMDiffOn ... v (univ x [0,1]))
    (hlimu : Tendsto u (atTop x principal [0,1]) (nhds a))
    (hlimv : Tendsto v (atBot x principal [0,1]) (nhds a)) :
    eventually T, ContMDiffOn ... (chartPreglue psi u v T) (univ x [0,1]).

The local neck-only boundary lemma's precise input is both maps' source membership and splice target membership only for s in [-1,1], plus their boundary membership at the shifted neck points; its conclusion is boundary membership only on that neck. This is exactly what is available here.

## HG2: composition continuity through the original native section

Retire:

- continuation-homotopies--composition-neck-continuous-frames;
- continuation-homotopies--composition-source-identifications;
- continuation-homotopies--composition-equation-continuity.

Replace by ONE Open action, tentative id composition-recovered-native-regularity:

  For the same once-selected original finite composition family C, there is N such that for every b and a>=N, the state derivative of the original retained H_(a,c*) native parameter-section chart at g_(b,a), at fixed a and c*, is a bounded isomorphism at the ORIGINAL weight/completion and actual target. Identify it with the derivative of the original gluing equation F_(b,a) at x_(b,a) through actual bounded source/target coordinate changes.

This action does not assume native regularity, curve continuity, coverage or a new regular datum. Its paid work is the fixed-map derivative/source/target identification. The inverse in the gluing tube itself is elementary from the unchanged estimates: if D=DF(0), ||D^-1||<=M and ||DN(x)||<=2K||x||, choose the original common threshold with 2MK||x||<1/2. Then DF(x) is invertible by Neumann. The quadratic-difference estimate gives this derivative bound by differentiating at the already smooth regional correction, not by assuming continuity of inverses in a. No neck-dependent source gauge appears.

The full original parameter-sections action already supplies a jointly smooth H section, parameter tangent, same weighted completion, and local native zero correspondence (including the physical readout and atlas). Keep it unchanged and explicit. At each fixed corrected native map g_(b,a), the replacement action plus that section lets the parameterized IFT produce a local native branch h(tau) through g_(b,a), with h's time readout exactly tau, c* fixed, and the same complete outer chords and coefficient labels.

Only C0 continuity of the LITERAL preglue family is needed to compare this local branch to the original C. It follows directly from ContinuationEquationContinuity/PreglueJoint.lean:44 continuousOn_chartPreglue_varying, compact-shift continuity, and PreglueCompactification.lean:30 continuous_parametric_compactifyStrip; the latter retains actual full chord faces and arbitrary continuous cut positions. It does not involve any transport matrix or its derivative.

Let r_b,C_b be the original composition-coordinate constants and nu_b the original small-value uniqueness tolerance. The original Newton bound tends to zero and the fixed natural physical readout gives uniform physical displacement tending to zero. Increase the common N once, using the FINITE original carrier, so g_(b,tau) is within epsilon_b of U_(b,tau), with epsilon_b<min(r_b/4,nu_b/(4(C_b+1))). At a>=N, shrink the LOCAL h neighborhood; h(tau) and U_(b,tau) stay within 2epsilon_b. Original composition-coordinates at its ACTUAL tau gives a state y_tau in the ORIGINAL gluing source/region with ||value y_tau||<=C_b*2epsilon_b<nu_b. Original physical residual readback gives F_(b,tau)(y_tau)=0. Original value uniqueness yields y_tau=x_(b,tau), hence h(tau)=g_(b,tau). This proves local native/physical continuity of the same selected C, without transporting C's source across tau.

Consumer rewrites:

1. composition-physical-jets and composition-value-uniqueness drop composition-equation-continuity as an input. Preserve pointwise coherent zero existence, strict small radius, exponential original-norm bound, original native recovery/smoothness/equation and all frame/inverse/remainder readbacks. Jets as tau->infinity need pointwise norm decay, not finite-neck source continuity. The value-uniqueness proof is likewise pointwise absorption/uniqueness.
2. cylindrical-comparison--identify-end-complexes gets the new recovered-native-regularity action, the unchanged parameter-sections action, and the same coordinate/value-uniqueness inputs already used for coverage. Its original physical continuity requirement is supplied by the preceding local-branch deduction.
3. Source-identifications then has no consumer; neck-continuous-frames then has no consumer. Archive their full old records and sources. Do not mark their stronger source/frame conclusions proved.

Do not claim the old coherent correction's source-norm continuity was proved by this route. It becomes unnecessary to the chosen COMPLETE proof. The actual once-selected Newton family and every state/map/bound is kept; only an unused strong-source refinement is pruned.

## HG3: end-breaking continuity through a native phase equation

Retire the analogous three end-breaking actions:

- end-breaking-neck-continuous-frames;
- end-breaking-source-identifications;
- end-breaking-equation-continuity.

Replace by ONE separate Open action, tentative id end-breaking-recovered-native-phase-regularity:

  For the same original C, fixed e and every sufficiently late a, in the original H-native parameter-section chart centered at (tau_(e,a),g_(e,a)), the augmented derivative (native residual, original physical phase at physical neck a), with respect to state and ACTUAL homotopy parameter, is a bounded isomorphism. Supply the actual fixed-map source/target comparison to the original gluing derivative restricted to ker lambda_a x R.

This is a fixed-a statement. It does not ask for continuous choices of those isomorphisms or any common fixed-source ball across a. It preserves c*, the original complete chords, original weight, tau_(e,a)=tau0+sigma_(e,a), the same autonomous representative, same phase and same C.

In the original gluing source, Neumann perturbation of the original joint slice inverse makes DF_(e,a)(x_a,sigma_a)|ker lambda_a x R invertible once the ORIGINAL correction is sufficiently small. The original all-state/all-sigma phase pullback says the derivative of that same physical phase is exactly (lambda_a,0). Since lambda_a is nonzero, the augmented operator (DF,lambda_a) is then invertible on X_a x R. The paid adapter transports this exact operator to the original native section; no actual-index attachment is silently inferred.

For r near a use the external observation

  (r, native point z) -> Phi(physical recentering at r of z.map).

It is smooth locally because Phi is the integral of the original fixed compactly supported smooth inverse-chart test and the native parameter-section readout is smooth. The inverse-chart domain is open, so shrink the local native neighborhood; every original full chord and boundary condition remains fixed as prescribed. Apply the parameterized IFT to (native residual, Phi_r). The augmented invertibility at r=a produces one local native branch h(r) through the SAME raw point g_a, with ACTUAL homotopy time tau(h(r)) as an unknown rather than resetting it.

The literal end preglue and relativeMovingTube shear are C0-continuous in (r,sigma), by the generic preglue compactification formulas plus sectionGaugePhysicalMap/relativeMovingTube_map. This is physical C0 only, not a continuity assertion about the varying frames or source gauges. Original corrections are uniformly close to their centers on a late common ray. For h(r) close enough to g_a, original end-breaking-coordinates at (r,sigma=tau(h(r))-tau0) gives y_r in the SAME original tube. Exact original phase pullback gives lambda_r(y_r)=0; the actual native equation gives F_(e,r)(y_r,sigma)=0, retaining its original nonzero centre offset. The coordinate value bound and smallness of sigma allow end-breaking-value-uniqueness. It gives the PAIR equality

  (y_r,sigma) = (x_(e,r),sigma_(e,r)),

hence h(r)=g_(e,r) with the actual parameter unchanged. Thus the original raw curve is locally continuous.

Consumer rewrites:

1. end-breaking-physical-jets and end-breaking-value-uniqueness drop end-breaking-equation-continuity; preserve all their pointwise Newton/native-recovery contracts.
2. end-breaking-phase-slice retains the same Phi, normalized compact covector, nonzero lambda_R, exact pullback for EVERY original state and sigma, and fixed autonomous representative. Its dual-norm continuity under source gauges is an UNUSED refinement and is dropped, rather than strengthened or moved elsewhere. Change prerequisites from neck/source continuity to the unchanged original uniform-frame and preglue geometry used for the fixed physical phase. The missing exact all-state phase construction remains Open. No new native phase hypothesis is inserted into it.
3. cylindrical-comparison--identify-end-complexes gets the new recovered-native-phase-regularity action and unchanged parameter-sections. Its raw continuity clause follows by the local branch argument. The same quantitative coordinate/value-uniqueness proof still supplies every-tail coverage.

No raw injectivity is asserted. Keep generic-topology--proper-ray OPEN and all its exact cofinal-tail, pointwise physical-neck readback and properness requirements. The new argument supplies the original raw continuous curve needed by that action; it does not replace the required injective collar. Its exact old/new tail coverage argument from 0afad-final is unchanged, so both inclusion directions, actual-parameter recovery and every scale/tail bound survive.

## Existing generic source-gauge route: useful, not credited

ContinuationEquationContinuity/MovingSourceGauge.lean:64 nonempty_sourceGauge_ofMovingTrace is generic in the whole neck family; unlike BreakingFrameFamily, it does not fix K. It consumes actual compact trace geometry and full feature jets. FramesProjectionProfiles.lean:184 sourceGaugeFromFeatureJets has these relevant inputs:

  f : A -> C(Square,X), smooth strip pullbacks;
  one compact K containing all f values;
  one uniform first-derivative bound;
  uniform convergence of featureJet(f(a')) to featureJet(f(a)) at EVERY base;
  smooth side projectors whose fixed spaces are EXACTLY the original planes.

It constructs all six forward/inverse coefficient profiles of ContinuousWeightedSourceGaugeFamily, base identity, and original weighted source isomorphisms. This would retire the two source-identification applications with zero new actions only if full original feature-jet attachment is already established. The H neck-continuity prose explicitly mentions maps, transport matrices and first jets of the straightened core; it is not visibly an assertion of continuity of first derivatives of the matrices. That missing attachment is not silently assumed. HG2/HG3 avoid this issue altogether by not needing a neck source gauge.

## Five required perspectives and additional structural route

1. Existing all-nine realizations: audited, no blanket H specialization. PaperContinuation has eight compact constructors plus selectedMoving (NativeSelectedContinuationRegularityPaper.lean:63-82), and no H round-trip constructor. BreakingFrames/Paper.lean:786-802 uses Kf.family.data c and a single movingLowerTrack. MovingSections.lean:143-194 fixes movingProfile and continuationPhysicalReadout. These are not H_tau/sigma tubes.
2. Ordinary two-factor proof reuse: HG1 reuses exact chart, neck and compactification lemmas with the original moving windows, rather than substituting a fixed-K all-paper theorem. H end-breaking preglue is already genuinely realized in HomotopyEndBreakingPreglue/Main.lean:195; it is not new progress here.
3. Unconsumed refinements: HG2/HG3 discard strong neck frame/source continuity only after replacing its sole native-continuity use by local native branches. Required inverse/remainder/residual/coordinates estimates remain unchanged; no estimate is dropped merely because it is hard.
4. Topological collar coverage: prior 0afad-final already retired both coverage assemblies. Keep its exact raw-tail reconstruction and sequential bad-set argument. HG3 supplies raw continuity for the original proper-ray route, and does not infer a collar from one image inclusion or local jets alone.
5. Fixed selection and finite configurations: all maxima/minima are taken over the ORIGINAL finite b/e carrier after the same datum, c*, delta and coefficient selection. The new native derivative adapters are local at a fixed late map; they require no new uniform source ball or continuous chart selector across a.
6. Own structural route: native local branch + quantitative value uniqueness replaces cross-neck source geometry. The paid local derivative comparison is materially weaker than the three pruned global neck-continuity actions, and it is not hidden in parameter-sections.

## Rejected further shortcuts

- composition-uniform-inverse is genuine moving round-trip linear gluing. The regular K1/K2 operators do not establish it without splicing, weighted norm transport and same-source derivative readback. End-breaking additionally needs the ACTUAL parameter column; keep both inverses Open.
- ContinuationBreakingNonlinear/Core.lean:152 exists_fixedRemainderConstants is genuinely universal in K, tracks, ends and centre, for ONE actual FixedCoefficients A. It could remove composition-nonlinear-remainder if the future H frame constructor supplies such an A. But the current relative-family attachment has not been constructed; bounded frame/jet prose alone does not instantiate it. End-breaking requires joint state-plus-sigma control. No nonlinear action is credited here.
- ContinuationBreakingValueUniqueness/Family.lean:54-76,102-173 is state-only fixed-K and does not supply end joint-sigma absorption. Keep both H value-uniqueness actions Open. The local branch deductions CONSUME them.
- The end physical phase must remain independent of sigma on its fixed compact support. The exact relativeMovingTube identity region chosen in the original frame action supplies the intended geometry, but is not itself the missing all-state phase theorem.
- Weighted composition residual cannot ignore exp(delta*abs(s)) on translated windows; it costs exp(delta*T). The shifted perturbation decays exp(-T), so a direct residual application needs an already retained delta<1 or a justified faster relative scale. No reselecting delta is allowed. No residual action is retired.
- C0 closeness alone gives neither weighted coordinate membership nor spatial jets. The existing coordinate and physical-jet actions remain.
- Local native-chart smoothness, derivative coordinate invariance and target/source norm transport cannot be read off solely from a zero-set homeomorphism. They are exactly why HG2/HG3 each pay an explicit local derivative adapter.

## Validation performed

Read the complete relevant original Open contracts/consumers from base-frontier.json; read 0afad-final coverage/native-continuity, 7cbd coherent-corrections, 980c energy/shared-jet and 920f weight/additional-search records. Read actual generic theorems and their assumptions. No proof status is changed, and no new compiler or axiom acceptance is claimed. Parent should send HG1 and the local-branch replacement routes to an independent mathematical referee before integration.

## HG3 refinement: freeze the original R=a equation directly

The following avoids the native-chart derivative comparison in HG3's conservative formulation. At a fixed original late a, retain the ORIGINAL F_(e,a):X_a x (-eta,eta)->Y_a and ORIGINAL T_(e,a,sigma); these already vary the ACTUAL H parameter sigma and have fixed state source X_a. Define

  A(r,x,sigma) = (F_(e,a)(x,sigma), Phi(shift_r T_(e,a,sigma)(x))).

Here r is external. At r=a and the original correction p_a, exact all-state/all-sigma phase pullback gives the derivative of the last coordinate as (lambda_a,0). Pointwise Neumann perturbation makes DF_(e,a)(p_a) restricted to ker lambda_a x R invertible. Therefore the derivative of A in (x,sigma) is invertible. A parameterized IFT yields local (x(r),sigma(r)); full actual residual and the original pointwise native recovery give native h(r), with its ACTUAL tau=tau0+sigma(r). Original coordinate/value-uniqueness reconstruction in the r-dependent tube then proves h(r)=g_(e,r) exactly as above.

The only candidate adapter now needed is local Banach C1 smoothness of A near (a,p_a), including the compact physical phase observation. This is a fixed-a compact-support calculus statement, not a continuity theorem for the family F_(e,R), its sources, its frames, or its inverse family. The original tube is kept literally. The joint equation's source differentiability is the original restored residual construction; its original quantitative joint remainder and inverse estimates remain charged Open.

For phase-observation smoothness, do NOT differentiate translation of a general W1,4 representative in the sup norm. Change variables in the compact phase integral, so r moves the smooth compact cutoff and inverse-chart kernel while the state value is read at the UNCHANGED source coordinate. The Sobolev value map is bounded linear into BCF, and the original tube/shear readout is smooth finite dimensional. On one compact shifted support and one small BCF neighborhood, the reference inverse-chart domain stays open. Standard bounded smooth composition followed by the bounded compact integration functional gives joint C1 (indeed C-infinity). This uses no additional spatial derivative of the completed state. The original all-state exact pullback is used only at r=a to identify the derivative.

One may replace end-breaking-recovered-native-phase-regularity by ONE action end-breaking-frozen-phase-implicit-regularity asserting this local augmented IFT hypothesis at every sufficiently late original correction. Its net accounting remains retire3/add1/save2. It is materially more direct than transporting between independently framed native charts and avoids that chart-invariance adapter. Do not combine both paid adapters: they are alternative implementations of the same route.

## HG2 refinement: local auxiliary residual in the frozen original preglue tube

There is likewise a concrete alternative to HG2's native-chart derivative comparison. At each fixed b,a retain the original S_(b,a), X_(b,a), background, completed target and nonzero offset e_(b,a)=F_(b,a)(0). Append to the original finite smooth feature the bounded source clock (continuationBoundedLength (|a|+2) s,t); its readout ignores that added clock, so the physical tube is unchanged. At this FIXED a, no estimate uniform in a is needed.

NativeRelativeContinuationSectionMovingCoefficients.lean:74 moving_coefficients_of_retained_readout constructs actual H coefficients around ANY supplied smooth physical readout, with the original radius/source. It does not assume the centre is a solution. NativeRelativeContinuationSectionMoving.lean:142-155 moving_coefficient_freeze likewise depends only on the actual native coefficient readback and original H tails, not on u or hMap. Native/SpatialRelativeSection.lean:81 spatialRelativeSection_contDiffOn proves joint completed-source/parameter smoothness independently of a centre equation. Its :94 spatialRelativeSection_reference is equality with the original reference parameter section.

Define the auxiliary local H equation as spatialRelativeSection plus the ORIGINAL nonzero reference offset e_(b,a). The residual difference is supported in the original bounded physical source window |s|<=|a|+3 because the H data and gauge agree exactly on both tails. At tau=a this is the SAME F_(b,a), on the same region and original norm. NativeRelativeContinuationSectionMovingTube.lean:99 leaves the region literally unchanged under the relative shear.

The paid local adapter is precisely the offset-aware physical residual and weak-native-zero readback for this auxiliary equation at a nonsolution preglue centre. Do not apply moving_section_realizes (Moving.lean:161) or spatialRelativeSection_smoothCore (:119) as exported: they have native-centre/hzero premises. Their coefficient construction, smoothness and freeze lemmas have no such premise, but the offset-aware residual/weak equation must be supplied explicitly. This is ONE local extension statement, with exact reference equality and residual readback, not a reconstruction of any cross-neck source gauge. Local IFT at the ORIGINAL correction x_(b,a), using its Neumann-invertible derivative, produces the same h(tau) used in HG2's coordinate/value-uniqueness identification.

One may replace composition-recovered-native-regularity by ONE action composition-frozen-offset-native-section, with the same retire3/add1/save2 accounting. As with HG3's refinement, these are ALTERNATIVE paid adapters and must not both be added.
