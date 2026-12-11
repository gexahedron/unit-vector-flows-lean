# Two homotopy preglue-closeness deductions

Base `5540b7a7cd6707adc3952da36af914702e7d9579`. Mathematical/source audit only. **UNDER REVIEW.** No builds, canonical edits, new subsequences, witness changes, weighted-norm conclusions or energy identities are claimed.

## Verdict

Both original actions can be retired as deductions on their SAME original converging sequences, preglues, phase-normalized necks and actual parameters:

* `continuation-homotopies--composition-closeness`: net −1 Open.
* `continuation-homotopies--end-breaking-preglue-closeness`: additional net −1 Open.

New independent obligations: **0**. An important interface issue is addressed rather than hidden: the arbitrary converging sequences need not carry the extraction producer's full all-tolerances exhaustion clause. Their ORIGINAL strip-level convergence already includes component spatial jets and convergence of total physical energy to the sum of those same components. This gives the required remote-window exhaustion by the accepted three-window energy argument, with no enlargement of the topology or extraction contract.

The current `parameter-convergence-topology` contract explicitly asks for convergence to be exactly the retained strip-level convergence, with prescribed parameter limits, canonically recentered component maps, energy convergence and original class attachment. Its component readings are the original all-spatial-jet readings, not a new whole-square closeness assumption. The proof below consumes these original readings and energy. It does NOT derive total energy conservation from small local masses, and it does NOT assume that every merely locally convergent sequence is close to a preglue.

## 1. Remote-window exhaustion for an arbitrary original converging sequence

Write f_n for the SAME native H_{tau_n,c*} maps and e_n for their literal continuation densities, which are nonnegative and integrable. Let c_1(n),c_2(n) be the original component centres: −tau_n,+tau_n for a composition; 0 and the original signed autonomous centre a_n for an end breaking. Their distance tends to infinity. Let e_1,e_2 be the SAME limit components' original densities and E_1,E_2 their energies.

The original component first jets give pointwise density convergence in each retained reading. This preserves the actual energy, not an artificial graph energy. On a solved equation the density is omega(partial_s f_n,J_A partial_s f_n). `NativeRelativeContinuationMovingRelative.lean:108`, `translatedData_sameComplexStructure`, makes J_A literally the same for every tau_n; the two original comparison members also have that same structure. Thus the original physical first-chart-derivative readings give convergence of these densities to the actual component densities. This is the same native density readout used in `ContinuationLimitUniqueness/EndAccounting.lean` and `ContinuationPreglueCloseness/EnergyExhaustion.lean`.

The ORIGINAL full convergence premise gives

    E(f_n) -> E_1 + E_2.

Fix a compact source window Q and eta>0. Choose one large fixed rectangle P in each component coordinate which captures each component's total energy within eta. Fatou and pointwise density readings give, eventually, mass of P+c_i(n) at least E_i−2eta. For any b with distance at least a sufficiently large L from both c_i(n), the physical window Q+b is disjoint from those two component rectangles. The two component rectangles are disjoint eventually as well. Nonnegativity and additivity of the SAME original measure give

    mass_n(Q+b) <= E(f_n) - mass_n(P+c_1(n)) - mass_n(P+c_2(n))
                  <= 5eta

for every such b simultaneously, after one n threshold. Eta is arbitrary. This proves full all-tolerances remote-window exhaustion for this original converging sequence, on the whole sequence and at its original centres. No new extraction, energy theorem or class comparison is assumed.

Exact accepted source: `ContinuationPreglueCloseness/EnergyExhaustion.lean:70`, `densityExhaustion_residualWindowMass`, implements this three-window/Fatou proof for one fixed-D wrapper, central centre0 and one escaping centre. Its proof uses only the scalar nonnegative native densities, original total integrals, readings and separation. For composition use the same finite physical-window packing with centres −tau_n,+tau_n directly; for varying H use density e_n of D_n. This dependent-family/general-centre proof bookkeeping is an explicit adapter cost, not a claim that the fixed-D theorem's printed type accepts D_n. No mathematical ingredient or geometric hypothesis changes. `integral_closedStrip_eq_openStrip` in `EndAccounting.lean` identifies the same total integrals without boundary-line loss.

## 2. Uniform full-chord control on the complete complement

The prior matching/unbroken deduction now applies to these exhaustive two-component readings. A hypothetical bad slice escaping both components has vanishing mass on each compact shifted window by section1. Pass to its side/regime and use the accepted RAW varying-datum endpoint passage (`ContinuationEndWindowPassage/PaperInterface.lean:73`, constructed on the actual cylindrical target in `SelectedTargets.lean:79`). Its small-energy premise holds eventually because those masses tend to zero; no retained threshold is changed. The limit has zero density by the same Fatou readback, hence is the constant-in-s full chord given by the accepted chord-end completion and `Floer/ContinuationZeroEnergy.lean:98`.

The actual equations and labels on these escaping windows are EXACT:

* `MovingRelative.lean:112/:117`: exact exterior and middle A coefficients.
* `ContinuationHomotopySmallEnergy/TranslatedTracks.lean:198/:208`: both exterior lower labels equal the original starting brane.
* `MovingTracks.lean:240`: the middle lower label is the original other test-curve brane.
* At a finite-neck end breaking, tau_n stays bounded, so there is one common exact exterior region for all sufficiently late n.

The original complete full-chord carriers are finite (`ContinuationCentralEquationPassage/CylindricalTailRealization.lean:250`). The continuous transverse-slice path, finite chord separation and the SAME component endpoint readings pin the chord on every long complementary interval. The two outer intervals are pinned by each original map's own endpoint limits; no uniform exponential rate is needed. This yields, for every theta>0, one L such that eventually all slices in the two outer tails are theta-close to their prescribed full outer chords, and every slice in the long gap is theta-close to the prescribed common full chord z.

For composition, the three relevant intervals are s<=−tau_n−L, −tau_n+L<=s<=tau_n−L, and s>=tau_n+L. For negative end breaking they are s<=a_n−L, a_n+L<=s<=−L and s>=L; positive breaking is the symmetric case. The middle/exterior carriers may differ by the original lower test curve; they are not identified. Only the exact common chord of the adjacent selected components is used within each gap.

All bad-subsequence extractions occur inside contradictions proving eventual controls on the ORIGINAL sequence. No final conclusion is weakened to a further subsequence.

## 3. Composition: compare to the SAME literal U_{b,tau_n}

Fix the original composition pair b=(u_1,u_2), its common full chord z and selected original chord-flow splice chart C. The original convergence relation gives tau_n->infinity and compact closed-strip convergence to u_1 at centre −tau_n and to u_2 at centre +tau_n. It fixes these centres; no full-strip translation or adjustment of tau_n is allowed or needed.

The unchanged original preglue contract gives

    U_{b,tau}(s,t)=u_1(s+tau,t)  for s<=−1,
    U_{b,tau}(s,t)=u_2(s−tau,t)  for s>=1,

with the specified common-chord chart splice only in −1<s<1. `StripGluingPreglue.lean:152/:160/:165` defines this exact chartPreglue and its exterior equalities. The preglue producer remains Open with its full original boundary and smoothness obligations; these equalities specify its already prescribed literal constructor, not a replacement preglue.

Apply the accepted metric-only theorem `ContinuationPreglueCloseness/Windows.lean:34`, `twoLevel_comparison`, to the full transverse slice paths p_n(s), centres a_n=−tau_n,b_n=+tau_n, left/right component slice paths, original outer/common chords and section2's controls. Its midpoint is exactly0. The theorem is generic in any metric space X; take X=C(ChordInterval,M). It produces uniform closeness to u_1(s+tau_n) on s<=−1, to u_2(s−tau_n) on s>=1 and to z on |s|<=1, on the SAME sequence.

For the preglue itself, `PreglueValues.lean:50`, `eventually_flowedSplice_close_chord`, accepts arbitrary compactified left/right maps sharing their FULL common chord, and EVERY supplied C. It gives uniform physical closeness of their actual chart splice to z on the entire splice window. Its proof uses the actual common-chart formula and uniform continuity near that same chord; no weighted estimate or PDE assumption enters. Apply it to the original u_1,u_2,C and the SAME tau_n.

The two exterior equalities and the triangle inequality through z on the middle give

    sup_square dist(f_n,U_{b,tau_n}) -> 0.

Both compactified infinite columns are literally the original outer complete chords, so they contribute zero distance. For each tolerance choose the fixed component-window cutoff L first and then one eventual n threshold satisfying all controls, preglue existence, tau_n>=the original tau0, and splice-chart estimates. The finite carrier of b permits a finite maximum only if a later consumer asks for one; no uniformity beyond the original statement is added.

## 4. End breaking: retain the original phase, R_n and actual sigma_n

Fix the original e=(v,w,tau0), with its already fixed autonomous representative v, actual continuation component w of H_{tau0,c*}, original splice chart C and fixed physical phase. Only v is translated; w remains at source centre0.

The accepted raw phase normalization inherited from the retired `end-breaking-slice-closeness` applies to the ORIGINAL sequence and phase. It gives R_n->infinity and a_n+R_n->0 at a negative breaking, or a_n−R_n->0 at a positive breaking, with phase domain and zero EVENTUALLY. Keep

    sigma_n = tau_n - tau0 -> 0

unchanged. No additional phase is imposed on w or sigma_n and no new subsequence is taken.

`ContinuationPreglueCloseness/Readings.lean:59/:111/:122` takes raw compactified maps and transports the SAME compact end reading to centres −R_n or +R_n by these vanishing errors. `NormalizedControl.lean:30/:65` transports all three complementary controls to those same normalized centres. These sources have no fixed continuation-equation premise. Their use is exactly the already accepted phase-normalization deduction in `proof-reduction-0afad/direct-review.md`.

Use `Windows.twoLevel_comparison` at centres (−R_n,0) or (0,+R_n). Its midpoint is the ORIGINAL splice location −R_n/2 or +R_n/2. `PreglueValues.lean:81/:103` supplies uniform proximity of the SAME original end preglue to its full common chord on that splice. The complete original preglue certificates are already Proved for H: `HomotopyEndBreakingPreglue/Main.lean:195`, `paperHomotopyEndBreakingPreglues`, retains the original chart, full component maps and both breaking signs, with a threshold at least2*tau0+4 and every later R. Exterior formulas plus the same finite partition then yield

    sup_square dist(f_n,U_{e,R_n}) -> 0.                          (A)

The printed `PreglueValues.negativePreglue_global_closeness_of_windows` / positive counterpart use one common K in their native wrapper type. Their actual proof reads only each compared map's two endpoint identities, the literal preglue exterior formulas and the middle triangle inequality. For D_n, reuse that raw proof at the original maps; do NOT assert the fixed-K wrapper is already a varying-H theorem. This is another explicit implementation adapter, requiring no new estimate.

### The SAME sigma tube is uniformly C0-close to that preglue

Current `end-breaking-uniform-frames` evidence ALREADY binds its unconstructed existential tube family to

    T_{e,R,sigma} = relativeMovingTube W forward S_R tau0(tau0+sigma),
    S_R.map(0)=U_{e,R}.

This original choice is essential; an arbitrary boundary-compatible tube would not suffice. Keep this exact choice, original radius, source norm, region, phase support and all unproved frame estimates.

`NativeRelativeContinuationSectionMovingTube.lean:113` gives the entire-square equality

    T_{e,R,sigma}(0)
      = sectionGaugePhysicalMap W forward tau0(tau0+sigma)(U_{e,R}).

The gauge displacement is uniformly small even for variable R. Set

    theta(q,sigma)=(1−t)(compactClock(tau0+sigma,s)−compactClock(tau0,s)).

`MovingClock.lean:136` is this exact `sectionGaugeClock`; :174 makes it zero for |s|>=|tau0|+2 when |sigma|<1. On the fixed remaining compact source/time/parameter region, the original finite-source clock is smooth; at sigma0 its difference is zero. Hence sup_q|theta(q,sigma)|->0 as sigma->0. At both infinite chord columns it is exactly zero (:146/:153). This argument does not assume unproved joint compactified continuity: it uses the proved common identity tails and ordinary smoothness on a fixed finite source rectangle.

The actual target action changes only the planar imaginary coordinate:

    z=x+iy  ->  x+i(y + theta(q,sigma)*d(x)),
    d(x)=incomingProfile(x)−outgoingProfile(x).

This is the literal `NativeCylindricalTestProfiles.lean:319`, `cylindricalTestComplexShear`, together with `NativeSelectedContinuationSectionGauge.lean:83` and `MovingClock.lean:237`. All sphere coordinates are fixed (`MovingClock.lean:263`). The original d is globally bounded: it is continuous with compact support by `NativeCylindricalTestProfiles.lean:187` (or use the original profile bounds). Let D be that finite bound. In the SAME physical ambient metric,

    sup_{q,target} dist(gauge_sigma(q,target),target)
        <= D * sup_q |theta(q,sigma)| -> 0.

Thus no uniform compact image of the variable preglues is needed. In particular at the ORIGINAL sigma_n and R_n,

    sup_square dist(T_{e,R_n,sigma_n}(0),U_{e,R_n}) -> 0.          (B)

Combining (A),(B) proves the complete original tube-centre closeness. Since sigma_n->0 and R_n->infinity, all original eta_e, positive-neck, preglue, phase-domain and tube thresholds hold eventually on the SAME sequence. Arbitrary early terms are not claimed to satisfy phase or tube-domain conditions; the original asymptotic consumer already uses eventual statements.

## 5. Costs, exact consumer rewrite and preserved work

Both nodes have the SAME sole current direct consumer: `cylindrical-comparison--identify-end-complexes`.

Replace their two edges by the union of ALL original direct prerequisites, deduplicated:

* `continuation-homotopies--composition-uniform-frames`
* `continuation-homotopies--end-breaking-phase-slice`
* `transverse-test-image--continuation-weight`
* `continuation-homotopies--parameter-convergence-topology`

Keep their complete original prerequisites/witness ancestry, all phase conditional clauses already inherited at the consumer, full closeness conclusions, actual tube/prelude choices, c*, weight and physical parameters. Archive both complete original records and cite the source-checked derivation. No status is promoted.

Explicit Lean implementation adapters, with no new independent Open producer:

1. Scalar dependent-D/general-centre version of the existing three-window/Fatou exhaustion proof; original energy convergence and physical first jets supply every premise.
2. Reuse the already audited varying-D near-full-chord argument for these exhaustions and the accepted arbitrary-metric `twoLevel_comparison` / literal splice-value theorem.
3. Pointwise endpoint/exterior/middle comparison for the varying-D map (the fixed-D wrapper's raw proof), and the elementary explicit shear displacement bound at the SAME sigma_n. No new geometric attachment is assumed because current original uniform-frames evidence already fixes this relativeMovingTube.

The original convergence topology, actual native atlas, energy-production theorem, preglue construction where still Open, inverse bounds, weighted coordinate membership, full restored residual, value uniqueness, collars/coverage and final end-complex identification remain unchanged obligations. Supremum closeness does not imply small weighted Sobolev norm or native zero correspondence, and no such conclusion is used here.
