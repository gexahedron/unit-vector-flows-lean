# Exact equation-passage deduction for the retained homotopy

Base: `5540b7a7cd6707adc3952da36af914702e7d9579`. Mathematical/source audit only. No Lean compilation, canonical edit, new parameter selection or source/datum replacement. Status: **UNDER REVIEW**.

## Verdict and precise acceptance boundary

The full `continuation-homotopies--parameter-equation-passage` conclusion is a mathematical deduction of the existing accepted compact-family graph constructions and all-order bootstrap **when the same retained hbar is bound to the exact threshold construction already cited by `parameter-small-energy`**. No halving or reselection of hbar is required. No new independent geometric or analytic producer is introduced; the implementation adapters are stated below. Proposed additional Open reduction: **−1**, subject to independent review of this construction-prefix binding.

The public small-energy inequality alone, abstracted from its construction, is insufficient: E(ball)<hbar does not directly imply r²+E(ball)<hbar. The valid repair uses the spare margin in the ORIGINAL proof defining that same hbar. The graph below uses those same inner witnesses, not a new improved threshold. If an independently selected arbitrary hbar satisfying only the public inequality has already been installed elsewhere, without the original construction binding, this report must not be used to replace it. A search found no separate Lean definition or installed selector of hbar: the active evidence names `retained_homotopy_small_energy`, and its original proof passes through the explicit minimum construction described below. Preserve that binding explicitly in the evidence of any retirement.

All original selected families, bfirst, bsecond, the one fixed c*, full endpoints, source shifts, finite Z, target window and physical maps are unchanged. The relative Hilbert directions are not uniformly quantified over an unbounded set. The native atlas and zero correspondence in `parameter-sections` remain Open and are not used as a substitute for PDE compactness.

## 1. SAME threshold: recover the unused graph-energy margin

The accepted source chain is:

* `ContinuationHomotopySmallEnergy/SelectedGradient.lean:63`, `retained_homotopy_small_energy`, passes through `exists_original_translated_gradient` at :103, retaining its delta unchanged.
* `TranslatedGradient.lean:51`, `exists_original_translated_gradient`, constructs four exact original source-reading estimates: left affine, right affine, short-neck offset zero, short-neck offset one. At :112 it sets delta to the minimum of the four supplied thresholds. Its global native estimate chooses one of these four exact readings at each centre; no continuous choice of reading is needed.
* `TranslatedFamilyApplication.lean:51`, `exists_uniform_native_reading_gradient`, passes each threshold through unchanged from `exists_uniform_family_central_gradient` and reads the same physical mass/derivative through the exact source translation.
* `FamilyCentral.lean:110–119` chooses original graph constants delta_g>0, C_g>=0, CE>0, B>=0 and defines L=1+4CE and delta_native=delta_g/L. The graph gradient and native derivative readback used later in that SAME proof are retained.

For each original one of the four readings i, retain its original constants

    d_i = delta_g_i / L_i,     L_i = 1 + 4 CE_i,
    hbar = min_i d_i.

The same proof proves pointwise nonnegativity and graph-density domination

    0 <= g_i <= CE_i (1 + e),

where e is the literal original continuation density in that exact source reading, and g_i is the actual gauge-straightened graph density. `FamilyEnergy.lean:155` proves this domination; `FamilyCentral.lean:153–181` supplies its hypotheses for the original solved equation and actual branes.

The argument inside `ContinuationCentralSmallEnergy/GraphEnergyIntegral.lean:28` yields, BEFORE its final coarser nlinarith estimate,

    r² + integral_D g_i <= (1 + 4 CE_i) r² + CE_i integral_D e,       (1)

for D=ball(y,r) intersect closedStrip. Indeed its local `hbound` is integral g_i <= CE_i(volume(D).toReal + integral e), and `hvolR` bounds volume(D) by 4r². This is just the original proof prefix, with its exact original density and norm, not a new energy comparison hypothesis.

Because CE_i/(1+4CE_i)<1/4,

    CE_i hbar <= CE_i d_i < delta_g_i/4.                           (2)

Fix x off the ORIGINAL supplied finite Z. By the original passage premise there are rho>0 and N with E_n(ball(x,rho))<hbar for n>=N. Shrink the SOURCE neighborhood, not hbar, so its closure avoids Z. Choose ONE fixed r>0 with r<=rho/2, r<=1/4, and

    L_i r² < delta_g_i/4   for each of the four i.

For every y in ball(x,rho/2), the radius-r ball at y lies in the original radius-rho ball at x. Native density is nonnegative, so its mass is <hbar. For the reading i selected by the original global source-reading proof at y, (1) and (2) give

    r² + integral_D g_i < delta_g_i/2 < delta_g_i.

Thus the ORIGINAL graph gradient theorem applies at the same fixed r, even when original masses approach hbar from below. Its original derivative readback gives

    norm(d(iota o v_n)(y))² <= B_i² C_g_i delta_g_i / r².

Take the maximum over the same finite four readings. This gives an eventual physical first-derivative bound on the half-neighborhood of x, uniform in n and in the original neck. It uses no new threshold. The exact reading used at one point may differ from the reading at another; only their scalar maximum is taken, and no new chart family is selected.

For Euclidean discs, first choose the product-norm ball small enough to lie inside the given Euclidean disc. This uses the documented norm inclusion and changes the source radius/derivative constant only; it does not change hbar or the actual continuation mass.

The finite early n have smooth original maps. Their derivatives are bounded on each smaller compact source neighborhood, so they can be included by a finite maximum when a donor asks for an all-n rather than eventual bound.

## 2. C0 extraction on the original supplied complement

Write the original shifted physical maps as

    v_n(s,t) = stripMap(u_n.map)(s+a_n,t).

The compact confinement window is the same one already supplied by `parameter-confinement`; longitudinal source shifts do not change it. Integrating the physical ambient derivative bound from section 1 on a convex relative ball gives an eventual local Lipschitz bound for iota o v_n. Since iota is the original isometric ambient inclusion, it gives the same type of Lipschitz bound for v_n. Choose the local ball disjoint from Z. Individual continuity handles the finite prefix.

Apply the already accepted theorem

    ContinuationEndWindowPassage/CompactValues.lean:50
    exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz

with S=closedStrip, the supplied finite set Z (under the fixed real/complex coordinate equivalence), K=the original compact target window, and f_n=v_n. Its complete type returns a strictly increasing phi, one continuous g on S minus Z, membership in K and locally uniform convergence there. It does NOT re-extract or enlarge Z. The theorem already performs the required countable-window subsequence argument, so no additional diagonal extraction is needed for C0.

Choose a stable data/shift regime as in section 4 before this C0 extraction. Its parameter/source limits survive the same subsequence. The fixed-ACS bootstrap below upgrades that very C0 sequence; it extracts no further subsequence.

## 3. Fixed frozen-family target and exact native readback

Let F be one of the exact one-real-parameter smooth families identified in section 4, and let kappa(a,q) be its exact smooth boundary clock, tapered in t to be zero on the fixed upper boundary. Let

    G_a = parameterGauge W kappa a,
    zeta_a(w)(q) = G_a^{-1}(q,w(q)),
    J_g(a) = parameterGaugedStructure W kappa hf F a.

These are the ORIGINAL source graphs:

* `GaugeFamily.lean:67`, `parameterGauge`, and :88/:93 give joint smoothness of G and G^{-1}.
* `GaugeFamily.lean:132/:137` constructs the actual pullback ACS and its joint smoothness; :176 gives vertical tameness of the original physical form. :219, `gaugedGraphFamily`, is the precise smooth family interface.
* `RawGraph.lean:95/:98` defines zeta and its formula; :108 gives `G_a(zeta_a(w)(q))=(q,w(q))`; :113 gives the full homogeneous graph equation from the original native local equation; :150/:161 gives the exact fixed lower/upper labels.

Put the family parameter in a CONSTANT auxiliary real line:

    W_n(s,t) = ((alpha_n,0), zeta_{alpha_n}(w_n)(s+beta_n,t)).       (3)

Here alpha_n and beta_n are the exact original parameter/source coordinates in section 4, and w_n is the original map in that coordinate, possibly only solving F(alpha_n) on the expanding exact window. Domain translation has complex-linear derivative equal to the identity, so (3) solves ONE fixed ACS

    J_hat = frozenFamilyStructure(gaugedGraphFamily W kappa hf F)

wherever the original reading is exact. `CompactFamilyStructure.lean:42/:80` constructs that ACS and proves frozen-lift holomorphicity. Its :106 says that the auxiliary constant coordinate contributes zero density; no artificial energy is introduced. Use native smoothness of w_n and smoothness of G^{-1} for all spatial derivative orders; the public RawGraph smoothness lemma is stated at order3, but its proof is literally composition of the same globally C-infinity diffeomorphism with the native C-infinity map, so this involves no regularity theorem or additional estimate.

The two FIXED full-product boundary embeddings in the augmented target are

    jhat_0(x,y,z) = ((x,0),((y,0),j_0(z))),
    jhat_1(x,y,z) = ((x,0),((y,1),j_1(z))).

They are Lagrangian for

    Omega_hat = omega_parameter(1) + omega_source(C) + omega_physical.

Apply `ContinuationCentralSmallEnergy/GraphProductLabels.lean:25/:38` twice to obtain their Lagrangian embedding and closed-range clauses. These use the actual full lower and upper branes j_0,j_1 from the original construction; no boundary label is enlarged.

On a bounded source neighborhood V with compact closure disjoint from Z, alpha_n and beta_n lie in compact real sets. The physical maps lie in the same compact K. `FamilyReadback.lean:47/:51` gives a compact image for the actual inverse-gauge graphs, including every finite prefix. `UniformTame.lean:54`, `exists_uniform_graph_taming`, supplies one C>0 for the original graph ACS on this compact family/source/image carrier. `CompactFamilyStructure.lean:118` then tames the fixed frozen product. Let U be its open tame locus. It contains every W_n and its C0 limit on the local window. The product form is nondegenerate, and the product of the original isometric ambient inclusion with the two coordinate identities is an isometry and smooth immersion.

Physical local gradient bounds from section1, the constant derivative of the source coordinate, the zero derivative of alpha_n, and compact-bounded derivatives of the SAME smooth G^{-1} give the donor's augmented first-gradient bounds. Taking a finite maximum includes any early maps. This is a derivative estimate on an explicitly defined fixed readout; it does not introduce a native zero atlas or a separate chart-selector hypothesis.

Use the EXACT physical readback

    P((a,b),(q,m)) = (G_a(q,m)).second.                           (4)

`parameterGauge_jointSmooth` proves P smooth; b is unused. `RawGraph.lean:108` proves P(W_n(s,t))=v_n(s,t), literally, at every n. `FamilyReadback.lean:63/:68/:77` provides the corresponding smooth ambient extension and exact recovery. Consequently the C0 limit is read back to the SAME physical map g.

Apply the accepted generic theorem

    ContinuationJets/C0SmoothOpen.lean:73
    open_graph_window_smooth_readback_eventually.

Its exact input is ANY fixed smooth ACS on ANY tame open target, closed Lagrangian embeddings, an isometric smooth ambient embedding, a smooth physical readback, locally uniform values, compact-local first-gradient bounds and eventually exact local equations/traces. It returns smoothness of P(limit) up to BOTH edges and locally uniform convergence of EVERY canonical within-closed-strip chart derivative, for ALL chart centres and derivative orders, on the SAME sequence. All of these hypotheses have now been attached to (3) and (4).

One must not manufacture StripData from a merely tamed graph ACS: StripData additionally requires symplectic invariance. C0SmoothOpen is the correct donor because it has no such extra assumption. HomogeneousUpgrade is used only for the genuine autonomous StripData case below.

For the equation, use the just-proved first-chart-derivative convergence and the assumed local smooth convergence of the ORIGINAL shifted coefficients. In local coordinates, pass

    partial_s v_n + J_n(s,t,v_n)(partial_t v_n - X_Hn(s,t,v_n)) = 0

to the limit by continuity. The boundary conclusions follow either from the exact formulas below and the fixed closed graph labels, or the original actual-slice straightening convergence. This is finite-dimensional continuous algebra on the very same physical jets; no new elliptic estimate, operator identification or reverse abstract-chart construction is required. The assumed smooth data limit is precisely the equation thus obtained.

## 4. Every original parameter/source regime

Pass to a subsequence so T_n converges in [0,infinity] and relevant longitudinal offsets converge in the extended real line. This is elementary sequential compactness, not a change of data or c*. Every regime below is subsequently retained through C0 and all-jet convergence.

### Finite T and finite shift

If T_n -> T_infinity finite and a_n -> a finite, take

    F = translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c*,
    kappa = translatedClockExtended forward 0,
    alpha_n = T_n, beta_n = a_n, w_n = stripMap u_n.map.

`TranslatedSmoothFamily.lean:106/:115` makes F(alpha_n) EXACTLY H_{T_n,c*}, including its original complex structure; no approximation occurs. `TranslatedTracks.lean:44/:47/:53/:59/:179` identifies the same round-trip lower track as the actual gauge image and fixes the upper track. The graph in (3) uses source s+a_n. Its limit has alpha=T_infinity and source s+a, hence its physical equation is H_{T_infinity,c*}(s+a,t), with the correspondingly shifted actual track. Recenter by the SAME a only when calling the limit a native unshifted H strip. This is exactly the original contract's recentering convention.

The family parameter carrier may be any compact interval containing the convergent T_n. Choosing the auxiliary taming/derivative bounds on that carrier does not replace the original hbar; section1 already supplied physical gradients at all nonnegative T.

### Infinite T near the left comparison window

If T_n -> infinity and b_n=a_n+T_n -> b finite, use

    F = affineSmoothFamily Kfirst bfirst c*.first,
    kappa = affineClockExtended forward,
    alpha_n = relativeScale T_n -> 0,
    beta_n = b_n,
    w_n(r,t) = stripMap u_n.map(r-T_n,t).

`TranslatedParameters.lean:109` proves exact agreement of H at physical s with the affine member at source s+T_n whenever T_n>=1 and s<=T_n. On any fixed compact in r=s+b_n, this holds eventually because r<=2T_n. `MovingTracks.lean:226`, `lowerTrack_left`, gives the exact one-way lower profile on the same region; `TranslatedTracks.lean:65/:68/:74/:79/:189` gives its exact gauge image and fixed upper boundary. The curve w_n need NOT be a global native strip for the affine member; the C0SmoothOpen donor requires only eventually exact equations/traces on each bounded V.

`TranslatedSmoothFamily.lean:48/:56` gives F(alpha_n) EXACTLY Kfirst.data(bfirst+alpha_n*c*.first). `TranslatedParameters.lean:47` keeps alpha_n in [0,1]; the original relativeScale theorem gives alpha_n->0. Thus the fixed frozen limit is precisely the SAME selected Kfirst.data bfirst, read at source s+b. Retain the original offset b and recenter by it before calling the result a native Kfirst strip. No finite-neck member is replaced by Kfirst at alpha=0 before taking the limit.

### Infinite T near the right comparison window

If b_n=a_n-T_n -> b finite, use

    F = affineSmoothFamily Ksecond bsecond c*.second,
    kappa = affineClockExtended (!forward),
    alpha_n = relativeScale T_n -> 0,
    beta_n = b_n,
    w_n(r,t) = stripMap u_n.map(r+T_n,t).

`TranslatedParameters.lean:124` gives exact agreement when physical s>=1-T_n; on every bounded r=s+b_n this holds eventually because r>=1-2T_n. `MovingTracks.lean:233`, `lowerTrack_right`, gives the corresponding exact one-way track. The same compact-family argument produces the SAME selected Ksecond.data bsecond at source s+b and the prescribed recentering. Again c*.second is retained at finite n through the actual alpha_n.

### All shifts escaping both windows

Extract extended limits of a_n+T_n and a_n-T_n. Since their difference is 2T_n>=0, if neither stays bounded there are only the exact exterior/intermediate possibilities:

* a_n+T_n -> minus infinity: far negative exterior;
* a_n-T_n -> plus infinity: far positive exterior;
* a_n+T_n -> plus infinity AND a_n-T_n -> minus infinity: between the two windows.

If T_n is bounded, a_n->plus/minus infinity is likewise exterior. `MovingRelative.lean:112/:117` makes the coefficients EXACTLY autonomous A on each compact shifted window eventually. `ContinuationHomotopySmallEnergy/TranslatedTracks.lean:198/:208` makes both exterior lower labels the SAME starting label; `MovingTracks.lean:240` makes the middle label the SAME endpoint label over the other test curve. The upper brane remains fixed. No transition window survives in these readings.

The original retained A has zero Hamiltonian: `retainedData_hamiltonian_zero`, as used explicitly in `ContinuationCentralEquationPassage/CylindricalTailRealization.lean:289`. Once section1 supplies physical gradients and C0 is known, apply `ContinuationEndWindowPassage/HomogeneousUpgrade.lean:53`, `homogeneous_window_smooth_and_jets`, to this GENUINE autonomous StripData A and its actual fixed Lagrangian embeddings. Its hypotheses are eventually local exact homogeneous equations/traces, C0 and compact-local gradients; it introduces no new small-energy threshold. It returns all boundary jets on the same sequence. Alternatively use C0SmoothOpen with the autonomous source graph, keeping bounded local source coordinate s rather than the diverging a_n.

These cases are exhaustive. The original assumed smooth convergence of shifted data identifies each resulting exact equation with the specified limit datum. In particular no newly chosen limiting family member is substituted.

## 5. Every C0 limit and full-sequence jets

The construction first chooses a stable regime and then C0 extracts, so its produced subsequence converges in all chart derivatives without any further extraction.

The stronger phrase 'every such limit' also holds. Take ANY subsequence whose physical maps converge locally uniformly to g and whose shifted data converge to the specified datum. From every further subsequence choose a stable-regime subsubsequence as in section4. The above fixed-graph argument makes this SAME g smooth and gives all jets to g along that subsubsequence. Thus g solves the specified limiting equation and actual boundary slices. To prove jets along the original C0-convergent subsequence, argue by contradiction on a compact source/chart window, derivative order k and positive tolerance: a bad subsequence would have a stable-regime subsubsequence with uniform kth-jet convergence to the same g, a contradiction. This is the ordinary sequential criterion in the finite-dimensional tensor norm, with locally uniform convergence on compact source/chart windows. No level, native map, class or original extraction witness is replaced. The argument does not assert whole-sequence C0 convergence when that was not given.

## 6. Adapter accounting and exact consumer rewrite

New independent Open producers: **0**, provided the original hbar construction-prefix binding is preserved. Required Lean proof implementation, explicitly not yet compiled:

1. Repackage the SAME four original threshold witnesses with their already-proved sharper graph integral estimate (1), and export eventual local physical first-gradient/Lipschitz bounds at the SAME hbar. This is source-prefix reuse; no new analytic estimate or threshold is hypothesized.
2. Define the literal frozen inverse-gauge graph (3), its product labels and exact physical readback (4), apply accepted compact taming/product-label/C0SmoothOpen statements, and spell out source translations. Their geometric maps and equations are already constructed in the cited original sources.
3. Carry the elementary extended-parameter case split, finite-prefix maxima, local-window restriction, finite-dimensional residual limit, and subsequence criterion for all C0 limits. No new concentration set, native atlas, moving-boundary straightening or family selector is assumed.

These are concrete deductions of accepted statements applied to explicitly identified original maps and constants. A generic theorem conditional on an unconstructed geometry is not being counted as closure: the actual gauges, full labels, compact carriers, original equations and readback are all assigned above. No new unconditional Lean acceptance is claimed by this report.

The sole original direct consumer is `continuation-homotopies--parameter-ordered-levels`. Replace its edge from `parameter-equation-passage` by the complete old prerequisite union:

* `continuation-homotopies--parameter-small-energy`
* `continuation-homotopies--parameter-confinement`
* `continuation-analysis--parameter-data`
* `continuation-regularity`

Keep all original statements, assumptions, exact recentering, complete endpoints, original c*, weight and witnesses. Archive the complete original equation-passage record and cite this derivation; do not mark a new uncompiled theorem Formalized. This proposal is an additional net −1 Open, independent of the earlier matching/unbroken candidates.
