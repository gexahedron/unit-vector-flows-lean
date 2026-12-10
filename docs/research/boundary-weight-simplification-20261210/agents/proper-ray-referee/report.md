# Proper-ray mathematical and dependency referee

**Verdict: PROVED T2 generic route, conditional native implementation route; zero current formalization or pruning credit.** I find no counterexample to the stated proper-ray theorem. The compact-arc, last-visit and strict-tail arguments work in the stated Hausdorff locally-real setting. They do not prove eventual injectivity of the original physical scale/neck map. The prospective two-action saving is an upper bound until the exact native interfaces below are discharged; charge each additional independent native adapter one for one.

This is my own reasoning after reading the one already-completed authorized consultation as context. I made no model, Astra or subagent consultation and ran no Lean/build/cache/download/job operation.

## 1. Complete T2 argument

Let c:[0,infinity)→X be continuous, X Hausdorff, with an open locally-real locus U containing its image. Assume c eventually leaves every compact subset. Working in U is legitimate: a compact set of U is compact in X. This avoids claiming first countability or closed-image statements at extraneous non-locally-real points outside U.

**Compact path segments contain arcs.** For a compact path h:[a,b]→U, let S be the times whose values can be joined to h(a) by an injective compact arc in h([a,b]), allowing a degenerate arc when the endpoints agree. Around any time choose a connected relative interval J whose image lies in one real chart. For s,t in J the coordinate image of h between those times is an interval; IVT gives the coordinate straight segment between the two values inside that same path image. Thus reachability propagates both ways across J. Consequently S and its complement are open in the time interval. Connectedness and a∈S give S=[a,b].

The concatenation used here is valid: for compact simple arcs from x to y and from y to z, if z lies on the first, truncate the first at z. Otherwise take the last point of the second arc lying on the first (a closed nonempty subset of its compact parameter interval, since the first arc is compact and X Hausdorff), truncate the first at that meeting point, then append the remaining suffix. The two retained pieces meet only there. Their concatenation is continuous and injective; compact-to-Hausdorff makes it an embedded compact arc. No classification of one-manifolds is needed.

**Last visits.** The visit set to each visited point is nonempty, closed and bounded: singletons are compact/closed, and compact escape bounds its visit times. It therefore has a maximum. Set t_0 to the last visit to c(0). Given t_n, let t_(n+1) be the last visit to c(t_n+1), where the +1 inside c means ONE ADDED TO t_n, not the next indexed time. Then t_(n+1)≥t_n+1, and p_n=c(t_n) differs from p_(n+1)=c(t_n+1), since p_n has no visits after t_n. Choose a compact simple arc A_n from p_n to p_(n+1) inside c([t_n,t_n+1]).

**Arc barriers.** The open interior of A_n is open in U: a continuous injective map from an open real interval into a locally-real space has open image by the local monotonicity/IVT argument already implemented in CollarGluing.lean:32. The compact arc is closed in U, so its interior is also closed relative to U minus its two endpoints. The connected future image c((t_(n+1),infinity)) misses both endpoints. Escape ensures it meets the complement of the compact arc. Hence it misses the entire arc. This proves nonadjacent arcs disjoint and adjacent arcs intersecting only in their shared endpoint.

**Concatenation and properness.** Parametrize A_n on [n,n+1] and glue. The domain intervals are locally finite, so the resulting gamma is continuous; the arc intersection statement proves injectivity. Its n-th segment is contained in c([t_n,t_n+1]), and t_n≥t_0+n, so gamma also escapes every compact set. It is proper: the preimage of a compact set is closed and bounded in the closed half-line.

**Closed rays and exact STRICT tails.** The image gamma([n,infinity)) is closed in U. For example, take any convergent sequence from that image. Its values and limit form a compact set. Escape bounds all its ray parameters; the image of the resulting bounded closed parameter interval is compact/closed and contains the limit. U is first countable, so sequential closedness is closedness. No compactness of the entire noncompact ray is asserted.

By local IVT, gamma((n,infinity)) is open in U. By closedness of the closed ray and injectivity it is closed in U minus p_n. Construction gives gamma((n,infinity))⊆c((t_n,infinity)); strictness at the first endpoint follows because an interior arc point is not p_n and therefore cannot be represented only at time t_n. The latter old tail is connected, avoids p_n by the last-visit property, and meets the open gamma-tail. The gamma-tail is clopen off p_n; hence

    gamma((n,infinity)) = c((t_n,infinity))

for every integer n≥0. Gamma restricted to the positive half-line is an open embedding. The result remains valid after any preliminary restriction/threshold shift of the original curve.

## 2. Readouts and exactly what is preserved

On n<r<n+1 choose an old time rho(r) in [t_n,t_n+1] with c(rho(r))=gamma(r); at integer n choose rho(n)=t_n. This is only a pointwise choice. It is bounded on every bounded new parameter interval and tends to infinity as r tends to infinity. Thus, for arbitrary sequences,

    r_j→infinity  iff  rho(r_j)→infinity.

The reverse implication uses the explicit bounded-on-bounded choice. There is NO continuous old-time selector assertion. Conversely, every point in each sufficiently late old tail is in every prescribed earlier new tail, by exact tail equality. On the common positive tail the inverse of the gamma embedding also gives a continuous cofinal old-to-new coordinate q with c(R)=gamma(q(R)); q need not be injective. This is the direction that may be continuous. It does not produce a continuous right inverse selecting old times.

Each new representative is literally one of the original corrections at rho(r), with its ORIGINAL physical scale, marked representative, node, source normalization, PDE solution, class and jets retained. New end coordinates are not renamed physical necks. In the disc sector equality is in the ORIGINAL strip-translation quotient; choose a literal original strip representative at each new point. In K and H the native point is an actual map, respectively the full pair (tau,map); no extra quotient is introduced. All tail coverage refers to native points, never a quotient by building images.

This distinction is essential. The original c(t)=t+2 sin(t) in the real line is continuous, proper and noninjective on every sufficiently late tail. Therefore the proposed inputs cannot prove the three OLD physical-parameter injectivity statements. They may justify replacing those requirements with cofinal native collars for the chosen count proof, preserving the old stronger records as archived Open history.

ClassFibreCollar.ofStrip (FibreCollar.lean:117) takes a pointwise strip function w, an open embedding of its quotient curve, and the same fixed-class proof. It has no continuity assumption on w or rho. Its Consumer glue is a native class-fibre point defined from the chart, not a purported continuous choice of parametrized strip representatives. The existing original_collar_criteria_of_cofinal_native_cover (Cofinal.lean:42) already accepts pointwise configuration lifts, EVERY-tail native coverage and raw forward FullConverges. It is a suitable consumer after the actual inputs are proved. Do not apply a specialized length/readout lemma that requires a homeomorphism with the OLD physical neck; the topological reparametrization supplies no such physical inverse.

## 3. Native ordering and actual dependency audit

The full active graph was inspected, including all nine original injectivity/local-fullness/collar records and their consumers. Upstream ordinary limit uniqueness, K breaking limit uniqueness, H parameter-convergence topology, native zero-chart and ordinary quotient-coverage producers have NO ancestor among those nine slots. The inventory records this check and a noncanonical, acyclic dependency sketch. No graph changes are applied.

### Disc

The three quotient-coverage inputs are already upstream: proper-stage, base-stage and local-S. The actual index-two consequences of the same original disc-class identity, fixed energy2pi and nonstationarity remain required. Take local real neighborhoods in the original native quotient at those actual points; do not assume a quotient by face/building images.

The positive-scale raw native continuity readout is genuinely owed. DiscScaleFrameFamily.map_continuous (LocalChart.lean:151) applies to continuous parameter/state families in the ORIGINAL regions. The coherent correction and source-identification readbacks must instantiate it for the same C,W and physical maps. A limit at epsilon=0 alone does not establish continuity at positive scales. This is the one additional disc-continuity slot already charged in the proposed arithmetic.

There is an actual dependency-cycle trap: the existing Open disc-collar-full-convergence action currently depends on disc-collar. It cannot be used unchanged to prove escape and then construct that collar. Retarget that EXISTING slot to raw original recovery sequences epsilon_j→0, removing its collar dependency and using raw physical jets, finite energy/class/energy readouts and the same full-building geometry/clauses. The stronger post-collar forward assertion then follows by the pointwise cofinal readout. Retain the slot and archive its old record; this is not a new proof acceptance.

The proved disc-native-convergence action is the OPPOSITE direction: FullConverges to a disc face implies native strip jets/rescalings. It cannot be cited as raw forward convergence. The proved ordinary limit-uniqueness action compares FullConverges limits, so applying it to a compact limit in the original quotient additionally needs the actual one-level/quotient-lift convergence comparison, or a separately proved direct exclusion/escape argument. The proved chain-native-convergence result converts StripConvergesWithoutBubbles to FullConverges and is useful here, but the native quotient convergence/lift and one-level input must still be checked in the original topology. Neither local-real charts alone nor CollarAssembly's eventual compactification supplies native Hausdorffness or that input for free. If this requires a new independent native adapter, charge it one for one. I have not certified that this interface is already discharged merely by its present blueprint wording.

The existing disc-coverage action already quantifies over each positive original scale bound and every approaching sequence. Retain its normalization, weighted coordinate and value-uniqueness work. Its allowance for a recorded reparametrization with an exact tending-to-zero equivalence is compatible with the rho construction above; replace the parameter interpretation explicitly, without weakening every-tail coverage to one image inclusion.

### Fixed K breaking

Native continuity of R↦g_b,R, recovered index one, original zero-chart coverage and selected regularity supply the intended real-locus application. The original physical jet and energy-convergence actions are precisely raw strip-level breaking convergence in this sector. They precede the new collar; do not cite breaking-coverage (which currently depends on collar) to prove escape. Its independent limit-uniqueness action compares a native compactified-map limit and a broken limit and has no collar ancestor.

Retain all original phase slices, weighted coordinate/closeness, converse-zero and value-uniqueness producers. The original coverage statement already says approaching b is equivalent to eventual membership in EVERY old sufficiently late tail. Exact tail equality transports that assertion. The same full breaking carrier remains finite and tagged. Class addition is the pointwise identity for the same original corrected maps, not a new selected family. The revised collar action may construct FaceCollars from the new injective ray; the old R itself is no longer asserted to be a chart. Boundary-gluing and counts consume this revised native collar and unchanged quantitative coverage.

### H end breaking

The original end-breaking contract explicitly has tau_0>0. Its physical jets assert tau_R→tau_0. Thus increasing the old threshold gives tau_R>tau_0/2>0. Apply the locally-real theorem in this positive-tau open native index-zero locus; do not treat the whole tau≥0 native space as a boundaryless real manifold. The identity face retains its separate relative-IFT/identity-collar obligation, and the composition sector retains its actual injective tau coordinate.

Raw joint continuity of (tau_R,g_R), physical jets, total-energy convergence and SAME class addition must imply convergence to the excluded tagged e in the independently retained metrizable parameter topology. Its producer does not depend on these end collars, so this ordering can be acyclic. The class-addition wording about actual collars must be read/expressed as the pointwise raw recovery identity furnished by its unchanged coherent/PDE inputs, not an assumption that the desired embedding already exists.

The joint H local-real attachment is still real work. Smoothness/Fredholmness/surjectivity of the state-plus-tau section must be connected to the ORIGINAL native topology. A fixed-tau K zero chart, abstract IFT, or a mere formal one-dimensional kernel is not alone that attachment. This was already contained in the old local-fullness task and can remain inside the revised native H collar construction. If an extra independent native chart adapter is introduced as a premise, charge it separately; do not silently assume it.

H coverage currently asserts a neighborhood, not an explicit every-tail bound. Once the old raw curve is continuous in the retained Hausdorff metric topology and converges to the excluded e, a compact finite old prefix has closed image disjoint from e. Removing that prefix from an old covering neighborhood yields a covering neighborhood for each later old tail. This is the required topological upgrade; it uses actual raw continuity and the topology already being paid for. Do not infer arbitrary-sequence coverage from properness alone. After the upgrade, exact tail equality transfers coverage to the new ray. Extension of the ray by e follows its raw forward convergence; on a trimmed closed reciprocal interval, continuity and injectivity into the retained Hausdorff topology give an embedding. The separate coverage action supplies the neighborhood property.

### Shared escape hypothesis and face separation

A usable generic escape lemma assumes that (i) every divergent old-parameter sequence has the designated RAW forward boundary limit; (ii) a compact native-interior subsequence has an interior limit in the original native topology; and (iii) the SAME convergence relation excludes coexistence of that interior limit and the boundary tag. Compact first-countable Hausdorff native sets are sequentially compact, so failure of escape would contradict (iii). Native Hausdorffness must precede the ray: do not obtain it from the eventual collar-assembly compactification. Where uniqueness is only phrased for lifted FullConverges configurations, prove the actual unary/native quotient readback needed to apply it.

Distinct faces must remain the full original finite tagged carrier. Their cofinal rays are eventually disjoint only after applying designated-limit uniqueness and full-face separation: arbitrarily late common points would give one native sequence with two designated tags. Never replace the carrier by a set of building images. No topological ray theorem produces class addition, tags, quantitative converse coordinates, physical inverses, or measured normalization rows.

## 4. Honest ledger

| Item | Charged/reused obligation |
|---|---|
| Nine old physical-injectivity/local-fullness/collar slots | Archive/replace their exact original records; do not mark the stronger statements proved |
| Three revised native collar applications | Three Open slots, retaining every original analytic/chart/class/topology attachment |
| Compact path arc, escape-from-unique-limits, exact proper ray | Three shared topological actions under the proposed conservative accounting |
| Positive-scale raw disc continuity | One additional charged action |
| Raw disc forward FullConverges | Retarget the already existing Open forward-convergence slot upstream; no credit for the proved reverse readout |
| K raw forward convergence | Derive from the existing exact jet+energy statement; retain those producer inputs |
| H raw forward topology/class readback and joint chart attachment | Must be discharged inside the revised native task or charged as additional independent adapters |
| Native ordinary quotient Hausdorff/one-level exclusion interface | Must be explicitly proved/identified; if a new independent adapter is needed, charge one |
| Every-tail converse coverage and downstream parity/weight readouts | Existing obligations remain; properness does not discharge them |

The arithmetic is therefore 9-3-3-1=2 only BEFORE extra native adapters. With a additional independent native bridges the net reduction is at most 2-a. The source contracts checked here do not justify simply setting a=0, especially for the ordinary quotient/exclusion interface. Immediate credit is ZERO. This is a valid T2 way to avoid an unnecessarily strong physical injectivity conclusion, not an accepted native collar construction or a completed blueprint edit.

The noncanonical inventory sketch preserves all old incoming mathematical prerequisites, replaces only the six physical injectivity/local-fullness slots, retains three revised native collars, and moves raw disc forward convergence earlier. Its graph is acyclic. This checks ordering only; it is not proof that the unpaid native premises have been discharged.

## Provenance

Referee /root/trine_artifact_review, own reasoning on 2026-12-10, baseline 58abe02da7f225570adffc57046f083269e20a33. Read the one already completed authorized consultation as context; no additional models/agents, Lean, provisioning, compiled reads, downloads, jobs, canonical edits, commits or pushes. Only this report and dependency-inventory.json are written. Full original nine records, exact direct consumers, source hashes and the hypothetical dependency sketch are preserved in that inventory. All other source and blueprint records remain unchanged.
