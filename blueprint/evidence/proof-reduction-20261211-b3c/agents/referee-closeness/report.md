# Independent mathematical referee: homotopy preglue closeness

Base: 5540b7a7cd6707adc3952da36af914702e7d9579. Read original full action records, their sole direct consumer, the convergence-topology/equation-passage contracts and the raw source bodies cited below. No builds or canonical edits.

## Verdict

**ESTABLISHED as direct deductions on the same supplied convergence, with the full-scope qualifications below.** Retire `continuation-homotopies--composition-closeness` and `continuation-homotopies--end-breaking-preglue-closeness`: **two fewer Open actions, zero new independent mathematical obligations.** The original parameter equation-passage, topology, frames/tubes, weighted-coordinate, phase and uniqueness producers stay Open as applicable. No source-only compiler acceptance or promotion is claimed.

The author's moving-cylinder argument is sound. Its initial draft omits the compact fixed-boundary relative families included by `continuation-analysis--parameter-data`. They are covered by the same scalar/metric deduction using the **already required** `parameter-equation-passage` in the bounded-middle subcase. A raw exact-endpoint theorem cannot be cited for that subcase. The corrections in §5 are required in the final derivation and witness metadata; they do not add an Open action or strengthen the convergence contract.

## 1. Original quantifiers retained

Composition: every sequence converging to the same original pair b has the prescribed parameter limit tau_n→infinity and closed-strip component readings at **exact** centres −tau_n,+tau_n; prove uniform distance on the **whole compactified square** to its same literal U_(b,tau_n) tends to zero. No translation or change to tau_n.

End breaking: use the same e, autonomous representative, original phase, already supplied normalized R_n and **actual** sigma_n=tau_n−tau0; compare to the selected T_(e,R_n,sigma_n)(0). The central component remains at zero. An eventual phase/tube-domain assertion suffices for a limit theorem, and no assertion about an arbitrary early prefix is needed.

The convergence-topology producer defines precisely the original strip-level convergence including component derivative readings, total energy convergence and signed class attachment. This proof uses its component first jets and total energy. It neither replaces this relation by whole-square closeness nor infers class convergence from values/jets.

## 2. Same-energy exhaustion, without adding extraction premises

Let c_1(n),c_2(n) be the original component centres and e_n the actual nonnegative continuation density. The actual Floer equation gives

    e_n = omega(partial_s f_n, J_n partial_s f_n)

almost everywhere, by `ContinuationEnergy.timeDerivative_eq_complexStructure`; positivity is `ContinuationStrip.density_nonneg` (ContinuationEnergy.lean:75–93). Thus first-jet readings together with the actual coefficient readings give the **original physical densities** of the two components. For the moving cylinder J_n is literally J_A by `translatedData_sameComplexStructure`. For compact relatives use the exact selected-window coefficient equalities, or joint coefficient smoothness for finite-neck central readings; do not falsely assert globally constant J in the compact case.

Given eta>0, choose one fixed large rectangle in each component coordinate which captures its energy up to eta. The two rectangle masses are eventually at least E_i−2eta by Fatou (or by uniform first-jet/coefficient convergence on those fixed rectangles). The original total-energy convergence gives total at most E_1+E_2+eta. For any third fixed compact window translated far enough from **both** c_i(n), the three windows are disjoint, uniformly in that third centre. Nonnegative additivity in the same source measure then bounds its mass by 5eta. Eta is arbitrary.

This derives remote-window vanishing for the original full converging sequence. It does **not** require that the sequence is itself one of a selected extraction's subsequences or assume an all-tolerances exhaustion clause from that extraction.

`ContinuationPreglueCloseness/EnergyExhaustion.lean:70 densityExhaustion_residualWindowMass` implements exactly the three-window argument for a fixed-D wrapper, centre0 and one other centre. Generalizing its scalar proof to D_n and two arbitrary centres is bookkeeping with nonnegative integrable densities. It adds no estimate or geometric hypothesis. Do not claim that its printed fixed-D type directly accepts the varying H_n.

## 3. Complete chord control

In the moving family, any bad sequence of transverse slices escaping both retained component centres lies, after choosing one of its three regimes, in exact exterior or middle autonomous windows:

* `MovingRelative.translatedData_exact_tails` and `_exact_middle`, lines112/117;
* actual exterior lower labels from `ContinuationHomotopySmallEnergy/TranslatedTracks.lean:198/208`;
* middle lower label from `MovingTracks.lowerTrack_middle`, line240.

The raw `EscapingEndpointPassageAt` at `ContinuationEndWindowPassage/PaperInterface.lean:73` genuinely permits a dependent family D:Nat→ContinuationData, varying lower/upper labels and native solutions. Vanishing remote-window masses give its local small-energy hypotheses with Z empty. Its actual moving-cylinder supplier is `SelectedTargets.cylindrical_endpoint_window_passage`, line67. The resulting smooth limit has zero density on every compact source region, hence is constant in s and is the full original autonomous Hamiltonian chord. In the zero-H cylinder that path is constant in t as well. A general compact Hamiltonian endpoint need not be constant in t; retain the full chord path.

Finite complete chord carriers, not merely endpoint points, have positive separation. The continuous transverse-slice path cannot jump between disjoint small neighborhoods of those carriers on a connected complementary interval. The adjacent original component readings pin the middle interval to their common full chord; the maps' own actual endpoint limits pin the two infinite tails. There is no need for a solution-uniform exponential decay rate. All extractions here are inside contradiction arguments proving eventual uniform control on the original sequence.

The fixed-boundary compact variant is detailed in §5. It uses no new input beyond the original equation-passage producer already upstream of the convergence topology.

## 4. Literal preglue and sigma-tube comparison

Take p_n(s) to be the full transverse slice in C(ChordInterval,M). `ContinuationPreglueCloseness/Windows.lean:34 twoLevel_comparison` is a metric theorem with arbitrary centres. It consumes component-window readings, full endpoint limits and the just-derived controls on both outer intervals and the joining interval.

For composition its centres are −tau_n,+tau_n, so its midpoint is exactly zero and its exterior cutoffs are −1,+1. These are precisely the prescribed literal composition preglue formulas. `PreglueValues.eventually_flowedSplice_close_chord`, line50, controls the same chord-flow splice on the middle. It accepts arbitrary original compactified maps sharing that same full chord. The two exterior equalities, triangle inequality through the common chord and exact compactified outer faces give the claimed whole-square supremum convergence.

For end breaking, the existing raw compact-reading and complementary-control lemmas transport the original centre a_n to −R_n or +R_n using a_n+R_n→0 or a_n−R_n→0; the autonomous representative and central map are not changed. Apply the same metric theorem at (−R_n,0) or (0,+R_n). Its midpoint is the prescribed −R_n/2 or +R_n/2. The literal preglue's exterior equalities and its middle splice-value bound give distance to the original sigma-zero preglue U_(e,R_n) tending to zero. The fixed-D wrappers `negative_preglue_dist_tendsto_zero`/positive cannot be directly instantiated with D_n, but their final pointwise partition proof only uses endpoint identities and the same metric/exterior/middle formulas.

For the moving sigma tube the original uniform-frames evidence already fixes

    T_(e,R,sigma)(0) = sectionGaugePhysicalMap(tau0,tau0+sigma)(U_(e,R)).

Retain this exact existential witness choice. `MovingTube.relativeMovingTube_map`, line113, gives the equality. The clock difference is exactly `(1−t)(compactClock(tau0+sigma,s)−compactClock(tau0,s))`; it is zero on common tails |s|≥|tau0|+2 for |sigma|<1 and zero at both compactified end columns. It tends uniformly to zero on the fixed remaining compact source/time rectangle by smoothness and its zero reference value.

The target action changes only the imaginary planar coordinate by this clock times d(x)=incomingProfile(x)−outgoingProfile(x). This d is globally bounded: it is smooth and compactly supported (`NativeCylindricalTestProfiles.lean:187`); the exact shear is at line319 and `NativeSelectedContinuationSectionGauge.lean:83`. All sphere coordinates are unchanged. Hence in the physical product metric its distance from the identity is bounded uniformly in **every target point and every R** by `sup|d| sup|clock difference|`. No unproved uniform compact image of variable preglues is needed. The triangle inequality gives distance to the actual sigma_n tube centre tending to zero.

## 5. Compact fixed-boundary families: mandatory scope completion

The original parameter-data action includes the compact relative round trips A→B→A. They need a distinct coefficient sentence, not an unqualified moving-family citation:

1. `NativeRelativeContinuationCompactRelative.selectedCompactRelativeData_forward_window` and `_reverse_window` give exact selected comparison coefficients on every fixed recentered component window for all large T. For a finite-neck end-breaking central reading, `_jointSmooth_hamiltonian` and `_jointSmooth_structure` give the actual coefficient limit. The preceding density/exhaustion argument therefore applies with the original physical energies even though J is not globally J_A.
2. The two outer regions are exactly A (`selectedCompactRelativeData_ends`). In the middle, its complex structure is exactly B (`_middle_structure`), but its Hamiltonian differs from B by the original compactly supported relative perturbation scaled by relativeScale(T)→0. Consequently a bounded bad middle centre is **not** in an exact B window at each n. Do not apply `EscapingEndpointPassageAt` there.
3. If a middle bad-centre sequence is unbounded, take a signed escaping subsequence: its compact shifted windows eventually avoid the fixed relative support, so they are exactly B. If it is bounded, take a convergent subsequence b_n→b. `NativeRelativeContinuationJets.relativeData_uniform_iteratedFDeriv_difference`, line82, proves disappearance of every perturbation derivative on compact coordinate sets; the baseline is exactly B there for all large T. The actual boundary labels are fixed. Thus the original **Open** `parameter-equation-passage` applies with Z empty to this original sequence and these converging coefficients, giving a smooth B limit. Vanishing remote-window mass makes it a stationary full B chord, exactly as above. This equation-passage action is already upstream of `parameter-convergence-topology` via ordered levels; it remains owed and is not promoted or strengthened.
4. Sphere-product endpoint passage (`SelectedTargets.sphereProduct_endpoint_window_passage`, line49) permits nonzero Hamiltonians. The same original compact endpoint nondegeneracy/finite-chord data cover A and B. Use full Hamiltonian chord paths and their chord-flow splices; do not replace them with constants.
5. At a compact fixed-boundary end breaking, the still-unconstructed uniform-frame action can and should initially choose its state tube S_R independently of sigma; the boundary labels do not change with the homotopy parameter. Its actual residual still uses H_(tau0+sigma) and retains the original nonzero centre offset and all uniform bounds. Then T_(e,R,sigma)(0)=U_(e,R) identically, so the final shear comparison is unnecessary for this case. Record this as an explicit initial choice of the same existential family, not a purported equality for every arbitrary previously selected tube. The moving case retains exactly its existing relativeMovingTube choice.

These are direct deductions/initial choices within the original producers. They do not add a different equation, reselect c*, change the weight, add a convergence premise or import an unproved geometric theorem.

## 6. Exact graph rewrite and retained work

Both retired nodes have exactly one current direct consumer: `cylindrical-comparison--identify-end-complexes`.

Forward to that consumer the union of **all** original direct prerequisites:

* `continuation-homotopies--composition-uniform-frames`;
* `continuation-homotopies--end-breaking-phase-slice`;
* `transverse-test-image--continuation-weight`;
* `continuation-homotopies--parameter-convergence-topology`.

Retain their full inherited original assumptions, the actual convergence definition including signed class attachment, the literal original preglue/tube choices and normalized R/sigma equations. Add a source-reference pointer to the present derivation and the compact subcase. Since equation-passage is already an ancestor, an explicit redundant edge to it is optional bookkeeping, not a new action. Archive both full old records.

This proves only uniform distance of the original maps to the original preglue/tube centres. It proves no weighted Sobolev norm estimate, inverse-coordinate membership, native residual-zero correspondence, slice uniqueness, raw injectivity, collar or coverage statement. All those originally required producers remain explicit.
