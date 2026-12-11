# Independent audit: homotopy recovery jets by a frozen parameter coordinate

Status: promising shared reduction with an explicit UNFINISHED finite-product adapter. Both original physical-jets actions stay Open and contribute zero retirements in this session. No new compiled homotopy-jet declaration is claimed. This supersedes the provisional conclusion in external-review.md that the existing fixed-equation jet theorem could not handle the varying H parameter. Source baseline: bb4df67 (the current working changes to FiniteWeightedBoundary are unrelated).

## Decision and exact actions

The existing local project has substantially more than the external TauCeti first-derivative result. Its C0-to-all-jets theorem applies to an arbitrary fixed horizontal graph structure with a tame vertical block, fixed closed Lagrangian boundary labels, and equations that need hold only eventually on each compact window. The same project already implements the exact smooth family of gauged H structures, and the conversion of a varying real parameter into a constant holomorphic coordinate. The only missing join is to reorder the two auxiliary planes. This is finite-product calculus, not a new gradient estimate or elliptic estimate.

This gives a direct mathematical proof of:

- continuation-homotopies--end-breaking-physical-jets, on the same sigma-dependent recoveries and the original autonomous translation;
- continuation-homotopies--composition-physical-jets, on the two original windows and at the exact finite-neck affine parameters.

The proofs retain the original decay rate, correction states, source norms, weight, branes, selected K members, c*, and the whole supplied sequence. They do not consume the open global H extraction/equation-passage action. They do not require finite energy to upgrade local values to local jets (finite energy is separately needed to make the physical recovery a native strip).

Qualification: there is not yet a named Lean declaration for the finite-product join or an H-carrier application. The root review correctly treats this as real adapter work, even though no new analytic estimate is needed. The two actions are NOT deleted or promoted. Implementing, compiling and independently auditing this shared join, then its two original-carrier applications, is required before claiming a completed reduction. The detailed argument below is a reusable development plan, not acceptance evidence.

## 1. Exact existing analytic theorem

JainFirst/Unconditional/ContinuationJets/C0Smooth.lean, graph_readout_jets_of_locallyUniformly:

For a nondegenerate smooth two-form omega on a finite-dimensional boundaryless metric manifold M, a smooth almost complex structure J on R2_source x M, horizontal identity

  (J(p)(a,v)).source = j_std a,

and vertical tameness

  omega_x(v, (J(p)(0,v)).physical) > 0 for v != 0,

fixed closed Lagrangian embeddings j0 and j1, an isometric smooth immersion into a finite-dimensional normed space, and smooth P from the graph target to any output manifold, the theorem gives convergence of EVERY within-closed-strip chart derivative of P(w_n) from:

1. w_n smooth on the closed strip;
2. continuous limit w_0 and locally uniform convergence there;
3. eventually, on every compact source set, the J equation on its interior-strip part and the two fixed source-line x Lagrangian labels on its boundary parts.

There is no gradient, higher derivative, energy, confinement, or subsequence premise. The proof derives compact images from locally uniform values, derives gradient bounds by C0 rescaling, and then applies its existing closed-boundary elliptic bootstrap. It does NOT require w_n.source(z) = z. (Our eventual application does have exactly this identity.)

The conclusion uses the original physical target's extChartAt and every k in Nat. It is not convergence of only graph coordinates, first derivatives, or some changed source chart.

## 2. Existing exact smooth family and gauges

Use the existing native M, model I and form omega:

  M = CobordismFixedBoundaryAmbient (F -> UnitSphere)
  omega = nativeLiftedCollarForm.prod (sphereProductForm F).

The physical embedding iota = cobordismFixedBoundary_fullAmbientInclusion F is the original isometric smooth immersion into Y = ((C x (Vec3 x Vec3)) x (F -> Vec3)). Its product with two copies of the identity is again an isometric smooth immersion. No compactness or completeness of all of M is needed.

From ContinuationHomotopySmallEnergy/GaugeFamily.lean, for the explicit smooth clock kappa(a,z):

- parameterGauge W kappa hKappa a fixes source z and maps x to planarGaugeMotion W (kappa(a,z)) x;
- parameterGauge_jointSmooth and parameterGauge_inverse_jointSmooth prove smoothness jointly in a,z,x;
- parameterGaugedStructure ... D a is the pullback of the ORIGINAL physical graph ACS of D.data a;
- parameterGaugedStructure_horizontal is the original standard rotation of the source plane;
- parameterGaugedStructure_vertical_tame proves positivity of omega for EVERY real a and every point, using the symplectic spatial derivative of the actual shear;
- gaugedGraphFamily packages the exact family as Jfam over an auxiliary parameter plane p=(a,b), ignoring b;
- gaugedGraphFamily_apply identifies its tangent endomorphism with parameterGaugedStructure at a.

From RawGraph.lean:

  v_a,u(z) = parameterStraightenedGraph ... a u z
           = (z, planarGaugeMotion W (-kappa(a,z)) (u z)).

parameterStraightenedGraph_equation accepts a raw map and its local ContinuationEquationAt. It does not require the shifted map to be a global solution of that one-way datum. The lower/upper theorems identify the original labels exactly after gauging. parameterStraightenedGraph_recover reads the physical graph back exactly.

The named smoothness wrapper there is stated at order 3. Its proof is composition with a C-infinity diffeomorphism and uses no order-specific fact. For the new adapter one should use that composition directly at infinity, or generalize the wrapper's order. Reusing the order-3 signature as if it were already an infinity theorem would be wrong.

From CompactFamilyStructure.lean:

  Jfreeze = frozenFamilyStructure Jfam on R2_parameter x (R2_source x M),
  Jfreeze(p; b,(a,v)) = (j_std b, Jfam(p) (a,v)).

frozenFamilyLift a v(z) = ((a,0),v(z)). Existing smoothness and holomorphicity lemmas prove that this lift is smooth and satisfies the single fixed Jfreeze equation when v satisfies its frozen original member. The added parameter derivative is identically zero, including at the boundary. Its density theorem also says it adds zero area; the jet argument does not need an energy comparison.

## 3. The finite-product adapter, with all geometric hypotheses proved

The current C0 jet theorem expects the SOURCE plane first, but Jfreeze has the parameter plane first. Use the smooth product reordering

  S : R2_source x (R2_parameter x M) -> R2_parameter x (R2_source x M),
  S(z,(p,x)) = (p,(z,x)).

S is a diffeomorphism with inverse the same reordering, constructed using mathlib Diffeomorph.prodAssoc, prodComm, prodCongr, or directly from coordinate projections and products. These constructors exist at the pinned mathlib version. Define Jhat = pullback S Jfreeze. Its EXACT formula is

  Jhat_(z,(p,x)) (a,(b,v))
    = ( j_std a,
        ( j_std b,
          (parameterGaugedStructure W kappa hKappa hf D p.1 (z,x) (a,v)).2 ) ).

This follows from the existing frozenFamilyStructure_apply, gaugedGraphFamily_apply, parameterGaugedStructure_horizontal and the derivative of S. It is an equality of tangent maps at the original points, not a comparison estimate. A direct ContMDiffAlmostComplexStructureFamily construction from this formula is also possible, but pullback reuses the already proved square=-identity and joint smoothness.

The physical target for the C0 theorem is now Mhat = R2_parameter x M with

  omegahat = (graphPlaneForm 1 one_ne_zero).prod omega.

Its nondegeneracy is (graphPlane_nondegenerate 1 one_ne_zero).prod hf. For a vertical tangent (b,v), the expression in the theorem is exactly

  b.1^2 + b.2^2
    + omega_x(v, (parameterGaugedStructure ... p.1 (z,x) (0,v)).2).

If v != 0, the last summand is positive by parameterGaugedStructure_vertical_tame and the first is nonnegative. If v = 0, the last summand is zero by linearity; (b,v) != 0 gives b != 0, so its squared Euclidean norm is positive. This proves global vertical tameness. No uniform tame constant, no bound on a, and no existing family estimate is assumed. The source horizontal identity is the first coordinate in the displayed formula.

For the original fixed physical embeddings j_i:N_i->M, take

  jhat_i = Prod.map (graphBoundaryLine 0) j_i : R x N_i -> R2_parameter x M.

The parameter imaginary part is zero for BOTH boundaries. graphProductLabel_isLagrangian 1 one_ne_zero 0 hf hj_i proves these are Lagrangian for omegahat; graphProductLabel_closed 0 hc_i proves their images closed. Their domain models and Mhat are boundaryless finite-dimensional product manifolds. The original source boundary lines remain source imaginary part 0 and 1, respectively. Using graphBoundaryLine 1 on the PARAMETER factor for the upper boundary would be an error.

The embedding for the full graph is

  ehat(z,(p,x)) = (z,(p,iota(x))).

It is isometric for the product max metric because each factor is isometric, and is a smooth immersion by twice applying source_graph_embedding_isImmersion (or the standard product immersion theorem). No equivalence between a Euclidean and max norm with an unproved bound is needed. The parameter area's positivity calculation is algebraic; the C0 theorem is allowed a normed-space product embedding with the max norm.

Define the actual smooth physical readback

  P(z,(p,x)) = planarGaugeMotion W (kappa(p.1,z)) x.

parameterFibreMap_smooth proves the joint smoothness after composing with projections. For a_n -> a_0, put

  what_n(z) = (z, ((a_n,0), planarGaugeMotion W (-kappa(a_n,z)) u_n(z))).

Then P o what_n = u_n pointwise, for EVERY n and z. The same identity holds for the limit. No limiting or derivative approximation is involved in the readback.

If u_n -> u_0 locally uniformly on the closed strip and a_n -> a_0, then (a_n,u_n(z)) -> (a_0,u_0(z)) locally uniformly. Apply continuous_graph_transform_locallyUniformly to the single jointly continuous map

  (z,(a,x)) |-> (z,((a,0),planarGaugeMotion W (-kappa(a,z)) x)).

The sequence and limit are continuous. That existing theorem derives a common compact carrier on every compact source set, including any finitely many early terms. Thus the enlarged targets also meet the C0 theorem's compact-image requirement; there is no compactification of the real parameter line, and no global boundedness premise is being inserted.

For each compact A, once the original u_n satisfies D.data(a_n) and the correct gauge-image boundary labels on A, RawGraph gives the gauged equation, frozenFamilyLift_holomorphic gives Jfreeze, and pullback by S gives Jhat. Smoothness of what_n is a product of the original C-infinity map with the jointly smooth gauge. The local-equation quantifier is exactly the one in graph_readout_jets_of_locallyUniformly. The graph theorem then yields every original physical chart jet through the EXACT readback P.

This entire adapter has no new analytic obligation. Its remaining formal work is: one product diffeomorphism and derivative formula; product labels/isometry/immersion; a product convergence calculation; an invocation of an existing theorem; exact raw-equation/readback simplification.

## 4. End-breaking application on the original recovered maps

Let (x_R,sigma_R) be the original coherent correction and tau_R=tau0+sigma_R. The original exponential product-norm estimate implies ||x_R||->0 and sigma_R->0; use tendsto_norm_of_exponential_bound and the bounded coordinate projections of the ORIGINAL product norm. No change of weight or source is made. In particular tau_R->tau0 with tau_R>0 from the original uniform-frame radius.

Use the canonical relativeMovingTube witness described in end-breaking-energy-review.md. At sigma=0 it is the original base frame S_R. For every completed state x,

  T_R,sigma(x) = sectionGaugePhysicalMap W forward tau0 (tau0+sigma) (S_R.map x).

The existing negative_component_values / positive_component_values (or their coherent wrappers) apply to the sigma-zero NegativeBreakingFrames / PositiveBreakingFrames and prove C0 convergence of S_R.map x_R to w on the untranslated central window and to the fixed representative v after the original z-(R,0) / z+(R,0) shift. They use the actual exponential bound, original uniform readout feature set and original Sobolev value bound.

For the actual sigma-dependent map g_R, use joint continuity of sectionGaugePhysicalMap and sigma_R->0 on compact central windows to retain the same C0 limit w. This can be done without a new global Lipschitz estimate: the base C0 theorem gives a compact image for S_R.map x_R on every compact window; joint continuity plus the convergent sigma sequence gives uniform continuity on the compact parameter x source x target carrier. The gauge at sigma=0 is identity. Alternatively its explicit compactly supported planar shear gives a uniform O(|sigma|) bound.

On the translated autonomous windows, relativeMovingTube_local_tails says the gauge equals identity for EVERY completed state outside the fixed physical source interval |s|<|tau0|+2, when |sigma|<1. For a fixed compact original z-window, z+/-R lies there for all sufficiently large R. Thus the actual shifted maps have the SAME C0 limits as the base frames, with no phase change.

Central jet upgrade:

- D = translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c*;
- exact original member equality is translatedMovingSmoothFamily_data, at a=tau_R;
- kappa = translatedClockExtended forward 0;
- kappa smooth/upper zero are the existing translatedClockExtended_* theorems;
- original lower label equality is translatedTrack_gauge_image (k=0);
- fixed straightened lower label is the original outgoing support, upper is the original fixed upper brane;
- a_R->tau0, u_R=g_R, u_0=w;
- all central equations hold globally on the open strip, not merely eventually locally.

The frozen-parameter adapter therefore proves the full central physical jet conclusion.

Autonomous end jet upgrade:

Tau_R remains in a bounded interval around tau0. The exact translatedData autonomous tail identities and translatedTrack_negative_tail / translatedTrack_positive_tail imply that every original translated compact window eventually lies in the SAME selected A equation and the SAME original endpoint branes. Apply the raw local-equation form of graph_readout_jets_of_locallyUniformly with continuationPhysicalGraphACS hf (ofStripData A), the original product physical embedding, readback Prod.snd, and u_R(z)=g_R(z-/+R). The generic EndpointJets wrapper has a single fixed D in its native-strip sequence, so it CANNOT be applied literally to varying H_tau_R. Its proof, not its fixed-D wrapper, is the exact direct substitution here. RawGraph.raw_physical_graph_equation + the exact local tail readings supplies the needed equation without manufacturing a globally autonomous native strip.

All original chart derivatives, the full sequence, both boundary lines, the unshifted w, and the fixed phase representative v are retained. The fact that the source norm contains the positive exponential weight is used only for the already established global value bound; translations of the norm are not asserted to be isometries.

## 5. Composition application: preserve the exact affine members

For the original coherent correction x_T, the exponential original weighted-norm bound gives ||x_T||->0. The uniform frame producer supplies one retained compact feature set/readout (or its explicit uniformly bounded finite-dimensional features) and the original tube. exists_readout_displacement plus SpatialStripTube.exists_uniform_spatialStripTube_value_norm proves uniform physical displacement from the literal preglue; neither bound depends on the continuation datum. The fixed-K wrapper exists_uniform_physical_displacement is not itself quantified over varying K, so for a Lean application move K under its universal binder or repeat its short proof from those two already proved generic lemmas. This is a type generalization, not a new Sobolev estimate.

The original literal preglue equals u1/u2 on the corresponding outer windows. For each fixed compact Q, after shifting by -T or +T its entire image eventually lies in that exact exterior piece. Therefore

  u_T^left(z)=g_T(z-(T,0)) -> u1(z),
  u_T^right(z)=g_T(z+(T,0)) -> u2(z)

locally uniformly on the full closed strip. No new representative or source normalization is chosen.

The crucial finite-neck data are NOT K1(bfirst) and K2(bsecond). Set

  a_T=relativeScale(T) -> 0,
  Dleft=affineSmoothFamily Kfirst bfirst c*.1,
  Dright=affineSmoothFamily Ksecond bsecond c*.2.

Their exact member equalities are affineSmoothFamily_data:

  Dleft.data(a)=Kfirst.data(bfirst+a*c*.1),
  Dright.data(a)=Ksecond.data(bsecond+a*c*.2).

TranslatedTracks.translatedData_left_source_reading says the original H_T at z+(-T,0) agrees EXACTLY with Dleft.data(a_T) at z whenever 1<=T and z.s<=2T. The right version says the same for z+(T,0) and Dright when 1-2T<=z.s. Every fixed compact Q eventually satisfies these inequalities. AgreesAt includes the entire actual pointwise equation data. Its existing equation readback transfers the original smooth recovered equation, with the original longitudinal shifts whose derivative is the identity.

Use kappa=affineClockExtended forward on the left and affineClockExtended (!forward) on the right. The clock is independent of the affine perturbation parameter, and its existing track-image and upper-zero lemmas identify exactly the original one-way boundary labels. The original lowerTrack_left/right identities supply the full shifted H boundary labels on the same eventually exact windows. The fixed straightened label remains the outgoing support, for both directions; the direction changes the clock, not the chosen physical brane carrier.

Apply the shared frozen-parameter adapter with a_T->0. The limiting exact data are Kfirst.data bfirst and Ksecond.data bsecond because affineParameter b c 0=b, and the physical limits are exactly u1/u2. The resulting P-readout is u_T^left/right for every T. This proves every physical chart derivative on the original full closed-strip compact windows.

The adapter explicitly allows equations and traces only eventually on each compact set, which is essential: a translated H_T map is generally NOT a global K1 or K2 strip. No limit equation or new native membership needs to be established first.

## 6. Adversarial checks and outstanding formal scope

- Varying almost complex structure: frozen as an ACTUAL target coordinate; no application of a fixed-equation theorem directly to J_n.
- Positivity: proved for the augmented target's vertical block by a sum of the parameter-plane square and original native positivity. No full graph taming constant supplied.
- Boundary: parameter imaginary coordinate is 0 at BOTH branes; original source t remains 0 or 1. Product Lagrangian and closedness proofs are existing.
- Target metric: original isometry, then product isometries with the original max metric. No hidden chart norm equivalence.
- Compactness: derived locally from C0, exactly as existing C0Smooth does; all early terms can be covered and discarded equations are allowed only through its eventual quantifier.
- Smoothness: need the already supplied smooth recovery; the local RawGraph wrapper stated at order 3 must be generalized or its composition proof repeated at infinity.
- C0: produced from ORIGINAL corrections and literal preglue formulas. It is not a new hypothesis to add to uniform-frames or correction producers.
- Index/rate/phase: not used by the local bootstrap. They remain exactly as supplied to produce the original coherent correction; no new index assumption or faster rate.
- Finite energy: not an input of the bootstrap. Keeping its distinct native-strip construction is legitimate; claiming the bootstrap itself proves finite energy would be false.
- Whole parameter limit: proof works for every supplied cofinal sequence. For a statement as R/T->infinity rather than sequential form, use the same first-countable sequential criterion already used for the ordinary coherent-family action. No compactness subsequence is selected.
- Source windows: left shift -T, right +T; end-breaking negative shift -R, positive +R; central unshifted. These are exact maps before any limit.
- Parameter clock at tau0: fixed straightened label is outgoing support even if the round-trip starts at the incoming curve. Original boundary equality is its gauge image; do not identify them without applying the clock.
- Upstream unfinished work: uniform frames, restored residual identity, coherent correction bounds, smooth recovery/equation and coverage remain where they are. This proof must not absorb new conditions into their statements.

## 7. Minimal source / build scope for a new adapter

A general family-jet adapter can be one module with public imports:

  JainFirst.Unconditional.ContinuationJets.C0Smooth
  JainFirst.Unconditional.ContinuationJets.CentralMoving
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph
  JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEmbedding

Most are already transitively available through CentralMoving/RawGraph; the minimal root pair is CentralMoving + CompactFamilyStructure + RawGraph. Diffeomorph product constructors are already in the dependency closure; an explicit Mathlib.Geometry.Manifold.Diffeomorph import is harmless. import-all Family/ContMDiff may be required for tangent formula simplification as in existing family files.

The actual two H application wrappers additionally import:

  ContinuationHomotopySmallEnergy.TranslatedSmoothFamily
  ContinuationHomotopySmallEnergy.TranslatedTracks
  ContinuationJets.CorrectionDecay
  NativeRelativeContinuationSectionMovingTube / MovingClock
  the exact original preglue/frame/correction interfaces.

There is no new external package, no dependency bump, and no PaperLib dependency. This does, however, require an already compatible project-artifact baseline for the C0Gradient/C0Smooth analytic subtree and the parameter-family subtree. A mathlib-only checkpoint sufficient for FiniteWeightedBoundary does not supply these project modules. I have not launched a cold project build. The current checked source declarations are already part of main, with their existing accepted audits, but I have not independently replayed their audit transcripts this session.

Suggested implementation size/split: ~150-300 lines for the generic geometric adapter (exact product ACS formula, positivity, labels, fixed theorem invocation), plus short native-family/window wrappers. The most tedious Lean work is tangent-space product coercion and explicit mfderiv of S, not mathematics. This estimate is not a build receipt or a promise of zero compiler work.


## 8. Build-cache feasibility audit (this session)

The requested new module was coordinated as JainFirst/Unconditional/ContinuationJets/ParameterFamily.lean, with separate manifest ci/lean/contributions/parameter-family-jets-980c.json. No source or manifest was created because the required native dependency baseline is unavailable locally. No cold project build was launched.

The available remote candidates are:

- successful PR232 run48515535073, source0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6, checkpoint artifact16392200265, 3,616,463,321 bytes;
- physical-jets application run48356443837, source251a6509ae5ad8a470f965a1a6faaa5f8b52b843, checkpoint artifact16311877706, 3,618,761,183 bytes.

The first uses the same ABI46bc52e7df9951794fac271d46a5013a and a reviewed workflow lineage based on main run48169698680; exact current source-recipe compatibility would still need standard Lake checking. The two producer branches cover different owned trees, so one should not assume the family checkpoint contains the later C0Smooth outputs merely because the archives have similar sizes.

The committed H accepted-s2/packet.json.gz contains61 source/log/receipt files and zero olean/IR artifacts. The committed jets115850 checked-evidence archive also has zero binary artifacts. Its all-attempts-compiler-evidence.tar.xz has224 binary outputs, about56 owned/strict modules, with193,041,146 bytes total expanded archive size; it does not contain the full native dependency closure. Such archive roots cannot replace their missing imports.

The standard tools/lean/ci.py restore function has no module-selective or streaming restore option: it validates the complete archive inventory and identity, extracts every file to a temporary stage, verifies each hash, then publishes missing cache/progress files. No alternate artifact-admission engine or bypass was written.

At inspection the shared workspace had8.7GB free and no analytic project oleans. The approved GitHub download tool returned UNKNOWN/Action failed for the3.616GB H checkpoint; the9.9MB companion evidence artifact request succeeded. No full archive was downloaded locally, no binaries copied into current build paths, and no inferred cache compatibility was asserted. The root directed preserving the adapter as genuine remaining work instead of broad checkpoint transport or a cold project rebuild.
