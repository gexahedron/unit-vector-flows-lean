# Independent referee: homotopy equation passage

Base `5540b7a7cd6707adc3952da36af914702e7d9579`. Author report: `/private/tmp/homotopy-equation-passage-b3c/report.md`. I independently read the active original contracts and the raw source bodies listed in `source-bindings-and-rewrite.json`. No author code, Lean compilation, Lake, build, canonical edit, new agent or external model was used.

**Verdict: ESTABLISHED WITH CORRECTIONS, for an explicit initial realization of the original existential threshold supplier.** This permits the additional **−1 Open** deduction with zero new independent analytic or geometric adapter obligations. It does **not** prove the claim for an arbitrary already-selected public small-energy witness. The precise initial selection below is essential, not a removable wording qualification.

## The threshold binding is initial selection, not recovery from an opaque theorem

The public `retained_homotopy_small_energy` (`SelectedGradient.lean:63ff`) says only `exists delta>0, exists C>=0` with smallness `r^2 + E(ball) < delta`. It does not expose graph constants, a certificate tying delta to them, or an energy-only smallness conclusion. Even if its proof contains a particular construction, an arbitrary `Classical.choose` of its existential proposition cannot be identified with that construction or strengthened by inspecting the proof body. The author's phrases “proof defining that same hbar” and “recover” must be replaced with an explicit initial witness realization.

At this base, the active original `parameter-small-energy` record is itself existential. A raw Lean search found no named/installed hbar definition, no downstream `Classical.choose` of the theorem, and no use of `retained_homotopy_small_energy` beyond its declaration and its source wrappers/audit. In the active mathematical graph, only equation passage and bubble extraction directly consume that threshold. Both are Open; ordered extraction downstream is Open too. The records bind no concrete numerical threshold or previously selected threshold-dependent concentration set. They retain H, c*, chords, geometry and the original weight, which are all unchanged here.

Therefore this is a legitimate original proof-route choice: **after fixing the original c* and geometric data, before any source sequence, finite Z, bubble/level extraction or threshold-dependent witness, choose and retain the four constructor tuples; define hbar once as their displayed minimum; instantiate the original existential small-energy supplier with that hbar, and use it in every consumer thereafter.** This is not halving or replacing an installed threshold. It must not be presented as a theorem about every public witness. If there is a concrete selected hbar outside this audited source/contract state that lacks the certificate, this retirement is not justified for it.

The four families/readings and the public inequality remain exactly the original ones. `TranslatedGradient.lean:51ff` combines left affine, right affine and short-neck offset-zero/offset-one readings. `TranslatedFamilyApplication.lean:51ff` supplies exact original equation, mass, traces and derivative readings. In the `FamilyCentral.lean:110–119` proof construction choose, for each i, graph threshold delta_g_i>0, graph derivative constant Cg_i>=0, density bound CE_i>0 and physical readback constant B_i>=0. Set L_i=1+4CE_i, d_i=delta_g_i/L_i and hbar=min_i d_i. The original source proof constructs the required public estimate for these choices. Retaining those tuples is finite proof bookkeeping with existing existential supplier theorems; no new quantitative premise is assumed.

## The unused margin is mathematically valid

I checked `FamilyEnergy.lean:155ff` and the integral proof in `GraphEnergyIntegral.lean:28ff`. On an exact local reading, the same native density e and straightened graph density g satisfy `0 <= g <= CE_i(1+e)`. The proof's displayed integral comparison before its last coarsening gives

`r^2 + integral g <= L_i r^2 + CE_i integral e`.

Since CE_i/L_i<1/4, one has CE_i*hbar<delta_g_i/4. From the original passage premise at x choose one radius rho with eventual original mass below this hbar. Choose one smaller fixed r<=rho/2 and r<=1/4 with L_i*r^2<delta_g_i/4 for all four i. For every y in the half-radius neighborhood, its radius-r ball lies in the original ball; nonnegative native density bounds its mass by the same hbar. Whichever exact reading the original four-family proof uses at y now has

`r^2 + integral g < delta_g_i/2 < delta_g_i`.

Its original graph gradient estimate and readback give the uniform physical derivative bound claimed by the author. A finite maximum over four scalar bounds is legitimate even when the exact reading changes from point to point. Shrinking the source radius does not shrink hbar. The product-norm ball/Euclidean-disc conversion only changes the local radius and fixed constants. Smoothness bounds the finite early maps on smaller compact neighborhoods. Hence the passage premise, even with masses approaching hbar from below, gives the required eventual compact-local physical gradients. No new analytic estimate is hidden here.

The initial tuple choice is indispensable: this margin argument does not follow from the abstract public inequality alone.

## Exact graph geometry and all regimes

`CompactValues.lean:50ff` is an existing generic compact-values/Arzela–Ascoli source lemma. Its raw hypotheses are a fixed compact target, continuity, and eventual local Lipschitz bounds on the complement of the supplied finite set. The actual compact confinement and the derivative bound just proved supply them. Small convex relative balls disjoint from Z give Lipschitz bounds through the original isometric ambient inclusion. Its output uses exactly the supplied Z and one locally uniform subsequence. It does not extract a new concentration set.

The actual source graphs and their exact recovery are given by `RawGraph.lean:95–167`, with the gauge's joint smoothness in `GaugeFamily.lean`. They straighten the literal lower support to the original fixed lower brane; the tapered clock is zero on the fixed upper support. The product boundary embeddings in the augmented parameter/source/physical target are closed Lagrangian embeddings by two applications of `GraphProductLabels.lean:25ff`. They retain the full original lower/upper labels.

Put the actual real family parameter in a constant auxiliary complex coordinate, and retain the actual source coordinate inside the graph. `CompactFamilyStructure.lean:42ff/80ff/106ff` supplies one fixed frozen ACS, holomorphicity and zero extra auxiliary density. On each bounded source neighborhood, actual parameters, source coordinates and original compact image lie in a compact carrier. `UniformTame.lean:54ff`, vertical tameness from `GaugeFamily.lean:176ff`, and the open tame locus supply a tamed open target for that fixed ACS. Smoothness and compact derivative bounds of the inverse gauge give the augmented gradients from the actual physical gradients. None of these constants replace hbar.

The physical readback is the smooth map `P((a,b),(q,m)) = (G_a(q,m)).second`. `RawGraph.lean:108` proves its equality to the actual physical map for every n. Its source derivatives therefore are the original physical derivatives, by equality on source neighborhoods, not a pointwise-only replacement.

The finite-T regime uses `translatedMovingSmoothFamily` (`TranslatedSmoothFamily.lean:106ff`) with auxiliary parameter T_n and source coordinate s+a_n. This equals H_(T_n,c*) exactly, including zero/short necks. The limit has source s+a and parameter T_infinity; only afterward is the original offset used for the required native recentering.

The two infinite-neck window regimes use `affineSmoothFamily` at the **actual** parameter relativeScale(T_n), with source coordinates s+(a_n+T_n) and s+(a_n-T_n). `TranslatedParameters.lean:109ff/124ff` gives exact coefficients on the eventually expanding relevant windows, and `MovingTracks.lean:226ff/233ff` gives their exact tracks. The same c*.first/c*.second are present at every finite n; the parameter is not set to zero prematurely. Its limit is the originally selected first/second comparison member. The original bounded offset is retained and used for recentering.

If the shifts escape both windows, extended-real subsequence limits give exactly the negative exterior, middle, or positive exterior cases listed in the author report. The finite bounded-neck/escaping-shift cases are exterior too. Exact coefficients and labels are the original A over the starting or intermediate test curve (`MovingRelative.lean:112ff/117ff`, `TranslatedTracks.lean:198ff/208ff`, `MovingTracks.lean:240ff`). The actual A has zero Hamiltonian. `HomogeneousUpgrade.lean:53ff` is applicable to this genuine autonomous StripData with the already-derived gradients and exact local equation/traces. It introduces no endpoint-passage small-energy threshold. Thus there is no hidden comparison between hbar and another endpoint threshold.

## Full jets, limiting equation and every C0 limit

I checked the full type and proof of `C0SmoothOpen.lean:73ff`. It accepts a fixed smooth ACS on a tame open target, the actual closed Lagrangian embeddings, smooth original maps/readback, locally uniform values, compact-local first-gradient bounds and eventually exact local equations/traces. Its proof restricts to the tame open target and applies the genuine tamed-graph bootstrap; it does not manufacture StripData or assume symplectic invariance of the graph ACS. It returns physical smoothness and all canonical within-closed-strip chart jets, including both edges, on that same sequence.

The geometry above discharges every raw assumption from the original four suppliers and the explicit source constructions. `RawGraph`'s convenience smoothness theorem is stated at order three, but its definition is composition of the native C-infinity map with the actual C-infinity inverse gauge, so all-order input smoothness needs no new regularity result. Apply the fixed-ACS theorem on bounded source neighborhoods, then use locality to cover the full supplied complement of Z.

First jets of the original physical maps, together with the assumed smooth convergence of original shifted coefficients, pass the actual finite-dimensional Floer residual to zero. Closed fixed graph labels and the exact recovery give the original limiting boundary slices. Thus the equation is that of the specified original data limit, not a separately selected native chart equation. No analytic reverse-equation supplier remains unconstructed.

For every C0-convergent subsequence, any further subsequence admits a stable parameter/source regime subsubsequence. The same argument gives smoothness and jets to the same C0 limit. A bad compact/chart/derivative-order subsequence would then contradict this jet convergence. This proves the claimed all-jet convergence along the original C0-convergent subsequence. Auxiliary regime subsequences serve this contradiction only. The supplied finite Z, physical limit and recentering remain unchanged.

## Source provenance, exact consumer rewrite and cost

The generic compiled **source** lemmas `ContinuationEndWindowPassage/CompactValues.lean`, `ContinuationEndWindowPassage/HomogeneousUpgrade.lean`, and `ContinuationJets/C0SmoothOpen.lean` are reusable primitives. Their raw hypotheses have been discharged above. The actual geometric conclusion of the active end-window-passage action is not being assumed as a new input. Accordingly no new active endpoint-passage edge is needed merely because these source lemmas live in its source directory. C0SmoothOpen's supporting analytic core has an existing independent strict-compiler/source acceptance at `docs/validation/continuation-physical-jets-115850/analytic-core-review.md`; that acceptance explicitly leaves its original full physical-jets action Open. This audit claims no fresh compile or acceptance of that action.

Attach these generic paths and the graph/threshold source bindings to the affected consumer and campaign provenance; do not identify their reuse with closing an unrelated geometric action. The attached JSON lists all source paths and hashes. The only direct consumer of equation passage is `parameter-ordered-levels`. Replacing its edge by the four original direct suppliers gives exactly:

- `continuation-homotopies--parameter-small-energy`
- `continuation-homotopies--parameter-confinement`
- `continuation-analysis--parameter-data`
- `continuation-regularity`
- `cylindrical-continuation-energy`
- `cylindrical-comparison--actual-index-attachment`
- `continuation-analysis--parameter-fredholm`
- `continuation-analysis--parameter-sections`

All four replacement suppliers are currently Proved. Every other original producer and its status stays. An independent full surviving-ancestor comparison has zero errors for this structural rewrite. The current base has 52 Open/660 nodes; this retirement alone gives 51/659. Together with the separately refereed two homotopy retirements it contributes the additional net −1, with no new Open node.

Explicit implementation cost: retain constructor tuple/minimum certificate from the original existential supplier; sharpen its elementary integral arithmetic; carry the exact frozen graph/product labels/readback and source shifts; apply the existing generic C0/jet primitives; prove local residual passage and the sequential all-limits criterion. These are mathematical deductions proved above, not unproved uniform analytic or geometric premises. No fresh exported Lean wrapper is claimed.

**Required integration correction:** replace the author's “recover the same threshold from the theorem proof” language by initial certified joint selection before all threshold-dependent witnesses, retain it consistently in equation passage and bubble extraction, attach the actual generic-source provenance, and archive the complete original equation-passage record without promoting any unfinished action.
