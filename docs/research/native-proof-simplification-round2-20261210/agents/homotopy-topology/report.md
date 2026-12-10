# Homotopy topology and collar reductions: independent source referee

## Provenance and acceptance boundary

Referee: `/root/simplification_referee_next`. Date: 2026-12-10. Audited source: `1d8a17ec916043f8c7684540c8d99a6339b47725`, branch `codex/native-proof-simplification-round2-20261210`, isolated checkout `/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean`.

This is a new round-two audit, not a re-review of the eight previous cuts. I inspected the exact current blueprint contracts and original source independently. I did not consult any model or subagent, compile, provision, copy caches, launch jobs, edit canonical files, commit or push. Only this own report is written. Own dependency checks were performed in memory.

**Immediate accepted net saving from this report: zero Open actions.** The mathematical arguments below identify useful reductions, but several genuinely new reusable Lean adapters are not packaged by an already accepted theorem. They must be implemented, freshly checked, exhaustively audited and independently attached before claiming those savings. Imports, source hashes and a prose argument do not discharge that work.

The best small fresh contribution is a generic locally-constant extension plus weighted-boundary theorem. It could remove one Open action after acceptance while preserving all geometric producers. The identity/regular-zero/collar adapters could subsequently support more cuts; their native attachments and acceptance are explicit below.

## Fixed selected witnesses

Throughout fix the original graph/incidence enumeration, proper stage including the empty stage, retained autonomous member A, complete ordered outer chords x,y, the same opposite comparison members K1,K2, the relative family H_(tau,c), its one selected c*, and the original positive weight delta. All state operators and norms are those of the original retained section and completion. There is no quotient of an H strip by source translation. Only the autonomous component of a tagged end breaking is quotiented, or its already fixed representative is retained with representative independence.

Composition pairs and input/output end-breaking tags remain separate even if their represented maps or weights happen to agree. No image-set replacement of the tagged carriers is allowed.

## 1. Topology: use the already selected topology, not a new collar topology

### Exact current original contracts

`parameter-convergence-topology`:
“On the set of unbroken index-zero parametric solutions with τ ≥ 0, together with the composition and interior end-breaking configurations, construct a metrizable topology extending the native topology of the unbroken solutions whose convergence to each listed point is exactly the retained strip-level convergence, with the prescribed parameter limits, canonically recentered component maps, energy convergence and original class attachment.”

Its assumptions explicitly require uniqueness of the represented limit and agreement with native topology, without assuming recovery collars or a manifold-with-boundary structure.

`parameter-boundary-topology`:
“For fixed complete endpoints, the retained compactification of the index-zero parametric moduli is a compact one-manifold with boundary exactly the identity-face solutions, composition pairs and interior end-breaking configurations. Its charts at the first two kinds are the collars of the retained identity and composition collars with composition coverage, and its charts at the third kind are the collars with coverage of continuation-homotopies--end-breaking-collar and continuation-homotopies--end-breaking-coverage.”

The latter currently depends directly on composition-coverage and end-breaking-coverage, with its other producers surviving transitively.

### A fixed-topology proof is available mathematically

Let T be the exact topology selected by parameter-convergence-topology and used by parameter-compactification. Keep its metric/Hausdorff property, native subspace identification and designated-limit uniqueness. Let M be its compact index-zero carrier, I its positive-neck unbroken part, and B the tagged union of identity solutions, composition pairs and end breakings.

The precise fixed-topology atlas theorem already exists:

`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`,
in `TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean:801`.

It asks for half-interval neighborhood homeomorphisms at B and real-open neighborhood homeomorphisms off B on the topology already supplied. It returns an atlas on that same topology with boundary exactly B. It does not choose a replacement compactification topology. The raw local-model finiteness and parity versions are at lines835 and856.

For real neighborhoods off B use the original parameter-sections native zero homeomorphisms, relative regularity, and the same-section index formula: state index zero plus one real neck direction, onto total derivative, hence a one-dimensional kernel. Section 3 describes the still-needed exact native real-chart adapter.

At an identity point the existing identity-collar conclusion is already exactly a neighborhood homeomorphism [0,epsilon) with its parameter and map readback.

At a composition/end-breaking point, the collar action gives an embedding of a half-open compactified ray, and coverage says nearby unbroken solutions lie on that collar. To obtain the theorem's actual neighborhood homeomorphism, one must also exclude other boundary tags. A safe existing prerequisite is identity-face-count, which makes the identity carrier finite for fixed x,y; composition finiteness and end-breaking finiteness come from their existing finite-count/end-block inputs. Then B is finite. T2 separates the chosen boundary tag from B minus that tag. Intersect this separation neighborhood with the coverage neighborhood. The resulting neighborhood is contained in the selected collar image. Restrict its embedding to a smaller half interval to obtain the required homeomorphism.

Adding identity-face-count here adds no new geometric obligation to the chosen final route: weighted-boundary already needs it, and I checked it does not depend on parameter-boundary-topology. It is an extra dependency attachment, not a newly inferred theorem.

### FaceCollars alternative and cycle hazard

`FaceCollars.exists_compactification` at `CollarAssembly.lean:466` requires all of:

- a Lindelof, locally real interior;
- finite tagged faces;
- interior convergence identity;
- designated face convergence iff eventual entry into EVERY selected collar tail;
- uniqueness of designated limits;
- a designated convergent strict subsequence for every interior sequence.

It constructs its own collar topology. Its hypotheses must not be inferred just from a list of limit types or rate-free convergence. In particular neither neighborhood coverage nor a continuous recovery curve alone is the tail-iff property.

One may derive tail-iff from an embedding of the compactified ray plus neighborhood coverage and its inverse-continuity, on the same T; alternatively compare the two first-countable topologies by exact sequence convergence. That comparison is another adapter, not an accepted equality of topologies by notation.

The shorter route is the fixed-topology atlas theorem above. Do not define T from collars while those collars themselves use parameter-compactification/T: that would introduce a compactification-to-collar-to-topology cycle. Leave designated-limit uniqueness in parameter-convergence-topology. Do not strengthen that producer to output collars or manifold charts.

### New proof work and status

I did not find an already packaged homotopy theorem attaching the exact embeddings/coverage/native charts to the fixed-topology atlas API. Minimal reusable helper:

`halfIntervalNeighborhood_of_embedding_coverage`:
given an embedding e:[0,a) -> M with e(0)=b, positive part in I, and a neighborhood V of b satisfying V intersect B subset {b} and V intersect I subset range(e), construct epsilon>0 and a neighborhood N of b with [0,epsilon) homeomorphic to N, using the SAME e on that restricted interval.

Its proof restricts the embedding to an open neighborhood of 0 inside e^-1(V), then chooses a smaller [0,epsilon); continuity and the embedding's inverse provide the neighborhood/image readback. The original positive collar openness and coverage must occur in T, not in another topology.

This helper, the regular-zero native real-chart readback and the actual tagged application remain fresh work. **HOLD metadata-only removal of parameter-boundary-topology.** After acceptance and native readback, its sole consumer parameter-boundary-parity can use the existing collars/coverage, original T/compactness, actual real-chart producers and identity-face-count directly. Keep all their old ancestors.

## 2. Weighted parity: complete mathematical proof, new generic source contribution

### Exact current original contract

`parameter-boundary-parity`:
“For every ordered pair (x, y) of complete chords of A, the sum, over the boundary points of the compactified parametric moduli of index-zero solutions of H from x to y, of the native weight of the collar strips at that point is zero in the chosen characteristic-two field.”

It depends on parameter-boundary-topology and parameter-weight-constancy.

`parameter-weight-constancy`:
“For fixed complete endpoints, evaluation by the retained common character of the original labelled class is locally constant on the unbroken native parametric moduli (τ,u), τ ≥ 0, with its native topology, including the relative topology at τ=0.”

Its assumptions explicitly say that values on broken configurations are attached separately by class addition. Local constancy does not already assert that boundary attachment.

### Full proof without identifying boundary terms

Assume the original compact manifold M and its selected collars from boundary-topology. Restrict the actual native weight to the positive-neck interior I. Pull it back along each selected punctured collar. That interval is connected, so local constancy makes the pullback constant. This uses `IsLocallyConstant.apply_eq_of_preconnectedSpace` from mathlib.

For composition and end-breaking boundary tags, assign the corresponding constant value to that tag. At identity points retain the already defined weight; its native relative local constancy at tau=0 makes it agree with the one-sided collar value.

These assignments agree if two collar presentations of the same tag are compared: their neighborhood images intersect in a neighborhood of that tag, and the punctured interior is dense there, so they share a positive interior point. For the selected one-collar-per-tag construction no new collar choice is needed.

Coverage now proves the extended weight W is locally constant on all of M. At boundary points the selected half interval contains a neighborhood and W is constant on it. At interior points use the original local constancy. This is the step missing from a bare appeal to “each arc has two ends.”

For any value a, the fibre {p | W(p)=a} is clopen, hence compact. Its local interval/half-interval models are restrictions of those of M, with boundary precisely the boundary points of M in that fibre. Thus its boundary has even finite cardinality by the existing unweighted theorem. The total image of W is finite by compactness, or use mathlib `IsLocallyConstant.range_finite`.

Group the finite boundary sum by W-values. Each group contributes a times an even natural number, hence zero in characteristic two. Summing these finitely many groups proves the exact original weighted parity assertion. Units can be coerced into the field only at this final sum; no topology on the field is required.

This proves parity for the NATIVE COLLAR weights. Identifying them with products of component weights or with the stationary identity weight still requires the retained class-addition, sewing-weight, autonomous-weight and identity-face-count producers in weighted-boundary. Those prerequisites must remain.

### Minimal fresh Lean lemmas

Proposed pure generic module, importing only:

`TauCeti.Geometry.Manifold.Boundary.OneDimensional`,
`Mathlib.Topology.LocallyConstant.Basic`,
and finite-sum/characteristic-two algebra.

1. `exists_unique_locallyConstant_extension_from_interior`.

For a space with the supplied half-line atlas, let U be its manifold interior. For any nonempty value type A and w:LocallyConstant U A, return a unique W:LocallyConstant M A restricting to w. Include an explicit boundary-collar readback: W(b) equals the constant of w along every supplied punctured half-collar at b. No compactness or algebra is needed for extension. The proof is the connected-punctured-neighborhood construction above, plus density for uniqueness.

For the actual application, additionally verify agreement at identity-face points where the old weight was already defined. This follows from relative native local constancy and the same collar; it is not an assumption of component class conservation.

2. `sum_boundary_locallyConstant_eq_zero`.

For a compact Hausdorff space with the supplied half-line atlas, a commutative characteristic-two field K and W:LocallyConstant M K, prove

`sum b : boundary M, W b = 0`.

The proof must include clopen-fibre half-space transport and boundary equality (or use the raw local-model version of TauCeti parity), finite boundary/image, and the finite partition-of-sum identity. A separate generic grouped-sum lemma is optional, but its proof cost is not zero merely because finite sums are available.

3. Optional native-facing corollary: combine 1 and2 and retain the actual chosen collar value readback and finite tagged boundary equivalence. This is where the hypothesis of original boundary-topology/weight-constancy is attached without replacing the carrier.

No exact compiled theorem already packages 1 or2 in the inspected source. **Current status: mathematically proved route, fresh source/audit work required; zero immediate Open saving.** Once these lemmas and the exact native corollary are accepted, parameter-boundary-parity can be removed and its sole consumer weighted-boundary can consume boundary-topology plus weight-constancy and their retained prerequisites. Prospective saving from this contribution alone: one Open action, with no geometric producer claimed complete.

## 3. End-breaking local fullness: exact generic API exists, actual real chart must be attached

### Exact original contract

`end-breaking-local-fullness`:
“For every end-breaking configuration e, every R > N_e and every open interval J ∋ R in (N_e, ∞), the points (τ_{e,r}, g_{e,r}), r ∈ J, contain a neighbourhood of (τ_{e,R}, g_{e,R}) in the native parametric moduli of index-zero solutions of H.”

Current direct inputs are end-breaking-injectivity, end-breaking-native-continuity and continuation-parameter-class-addition. Actual parameter-regularity, parameter-sections, parameter-fredholm and chain-index identity remain reachable transitively.

### Direct topological part

`NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate:78` is exactly the desired local fullness result for a continuous injective curve defined on an open real ray, given a real open partial homeomorphism at its image point. The open-embedding corollary is at119.

Continuity and injectivity are the existing original actions. The recovered fixed-state index is zero by the already reviewed pointwise chain-index/class-addition reduction; keep those inputs. At positive tau the total derivative is onto by the same selected c*'s parameter-regularity and has index one by the same-section formula. Hence its kernel has real dimension one.

Use `exists_regularZeroCoordinates` in `Analysis/RegularZeroCoordinates.lean:47`, on that exact residual, plus a continuous linear equivalence of its one-dimensional kernel with R. Compose with the SAME original parameter-preserving native zero homeomorphism of parameter-sections. Restrict to the locally constant state-index-zero locus using continuity of the actual state derivative and Fredholm-index local constancy. This produces the real coordinate demanded by the generic curve theorem, in the actual native topology.

Do not apply the existing ordinary strip quotient real-coordinate specialization: the H equation has no longitudinal translation quotient. No phase is subtracted from the parametric kernel.

### Thresholds and unpaid attachment

Before applying the theorem, increase the existing per-configuration N_e once so that:

- it is beyond the original injectivity threshold;
- the same class-addition equality and recovered state-index-zero conclusion hold;
- tau_(e,R)>0.

The last property follows from tau_(e,R)->tau0>0, or the retained exponential bound on sigma. If a common threshold is required, use the same finite tagged carrier and take a finite maximum; the empty carrier is vacuous. Restrict the original C and original curve. No new correction, representative or phase is selected.

The generic fullness API is accepted, but no current inspected theorem packages the above actual H real-coordinate attachment. Minimal small helper:

`exists_realCoordinate_on_native_regular_index_one_zero`:
given the exact Banach residual, its onto Fredholm derivative of index one, and an OPEN native zero homeomorphism preserving tau/map, return the native real open partial homeomorphism. Its proof is existing regular-zero coordinates plus finite-dimensional kernel identification and homeomorphism composition. Include the state-index-zero neighborhood readback.

This is generic/attachment work, not new PDE analysis, but it still needs its own accepted source before claiming a fresh homotopy application. **HOLD any removal that simply supplies an unexplained hChart.** After this helper and exact native attachment are accepted, local-fullness becomes a direct application and can be removed in favor of its original continuity/injectivity/class/index/chart producers.

## 4. Identity collar: implicit-function consequence, not yet a packaged native theorem

### Exact original contract

`identity-collar`:
“For every ordered pair of complete chords of A and every native solution u0 of H_0 = ofStripData A of fixed-τ index zero there are epsilon>0 and a continuous map τ -> u_τ, τ in [0,epsilon), of native index-zero solutions of H_τ with the same ends and u at τ=0 equal to u0, such that τ -> (τ,u_τ) is a homeomorphism of [0,epsilon) onto a neighbourhood of (0,u0) in the parametric moduli of index-zero solutions.”

Its inputs are identity-face-regularity, parameter-sections and parameter-fredholm. Its assumptions expressly describe the half-interval IFT for that same joint section at zero, with onto state derivative of index zero.

### Full generic proof and gate

At u0 keep c* fixed. The same state block L is Fredholm, index zero and onto, so it is an invertible continuous linear map. Derive state Fredholm from the exact total Fredholm operator by finite-codimension restriction if it is not exposed separately; never use the fixed-K theorem as an unproved H-state input.

The parameterized IFT gives a local graph x=g(tau), g(0)=0, containing all nearby zeros and preserving tau itself. Restrict this graph to [0,epsilon). State-derivative continuity and openness/local constancy of the Fredholm index ensure the nearby branch has fixed-state index zero. Compose with the same joint native zero chart to recover the literal map u_tau with the same full ends.

The graph projection onto tau is the inverse homeomorphism. Thus this is a collar with the exact native topology, not a formal Banach zero curve.

The necessary native gate is explicit: parameter-sections must supply the original parameter-preserving native zero HOMEOMORPHISM on relative neighborhoods at tau=0, and a smooth residual extension/relative boundary chart allowing the IFT. A setwise zero correspondence or pointwise smooth residual is insufficient. These are intended by its existing “including relative boundary charts” requirement, but must be read back concretely; do not broaden that producer after the fact. No identification of u0 as stationary, and no coefficient weight assertion, is needed here.

Minimal fresh helper: `zeroGraph_halfInterval_homeomorph_of_state_isInvertible`, proved from the parameterized Banach IFT, local zero uniqueness, graph projection and state-index stability, with a separate native-chart composition corollary. Standard implicitFunction APIs exist, but no inspected accepted head already returns this exact native half-interval collar.

**HOLD metadata-only elimination until this generic graph/relative-native attachment is accepted.** Then the sole consumer continuation-parameter-class-addition can consume the three original producers directly. No new geometric gluing construction is needed.

## 5. End-breaking collar: a compact-domain embedding adapter is sufficient

### Exact original contract

`end-breaking-collar`:
“For every retained end-breaking configuration e, after increasing its threshold to N_e, the map R -> (tau_(e,R),g_(e,R)) on R>N_e is an open embedding into the native index-zero parametric moduli and extends, with infinity mapped to e, to an embedding of (N_e,infinity] into the retained compactification. Coverage at e is end-breaking-coverage.”

Current inputs retain native continuity, physical jets, total energy, injectivity, local fullness, finite energy and parameter-compactification.

The positive-ray open embedding follows from continuity, injectivity and the accepted generic local-fullness theorem once Section3's actual chart attachment is paid.

For the endpoint extension, physical jets give the retained recentered component maps and tau_R->tau0; total energy gives the energy clause; class addition gives the same original class attachment. By the EXACT convergence equivalence in the already selected topology T, the ray tends to the same tagged e. This is not a new choice of topology.

Increase N_e strictly beyond the threshold at which the positive ray is defined and injective. On the compact interval [0,1/N_e], define f(0)=e and f(t)=the ORIGINAL recovery at R=1/t for t>0. Its finite endpoint t=1/N_e is defined because the original family exists on a larger ray. The known limit gives continuity at0; native continuity gives continuity elsewhere. It is injective: the positive part is injective, and the tagged new boundary point is outside the unbroken carrier. A continuous injection from this compact interval into the Hausdorff T-space is an embedding. Restrict to [0,1/N_e) to obtain the required (N_e,infinity] embedding.

This compact-interval proof avoids a possible error: a continuous injective open ray can approach the same endpoint at BOTH ends, so convergence at infinity alone does not establish an embedding of the one-ended compactification on the untrimmed ray. The strict threshold increase supplies a defined finite endpoint and the compact-domain argument repairs this.

Minimal reusable helper: `isEmbedding_compactified_ray_after_restriction` with the exact original curve, a supplied Hausdorff target, continuity/injectivity on a larger ray, and its supplied limit outside the native carrier. Import order-topology/compact-domain embedding APIs; no Floer geometry is required. Include the reciprocal readback.

This helper plus the exact physical-jets/energy/class-to-T convergence application is fresh source work. **HOLD metadata-only elimination.** After acceptance, end-breaking-coverage can consume the original curve inputs, paid local real-chart/fullness input, original T/compactness and the explicit class attachment, without a separate collar-construction obligation. Coverage itself stays Open.

## Ledger and recommended fresh proof order

At source1d8a17ec the active ledger remains 146 Open. No current status change or elimination is justified merely by this report.

| Candidate | Existing exact generic engine | Remaining fresh adapter/application | Immediate credit |
|---|---|---|---|
| parameter-boundary-parity | unweighted TauCeti parity; locally constant clopen/finite-image APIs | interior extension; fibre local-model transport; grouped weighted sum; native collar readback | 0 |
| end-breaking-local-fullness | accepted NativeCurveLocalFullness theorem | same H native real chart and index-zero neighborhood | 0 |
| identity-collar | parameterized Banach IFT | half-interval graph homeomorphism; relative native attachment/index stability | 0 |
| end-breaking-collar | compact continuous injection -> embedding | reciprocal endpoint extension on trimmed original ray; physical/class convergence readback | 0 |
| parameter-boundary-topology | exact fixed-topology TauCeti atlas assembler | embedding+coverage -> neighborhood collar; actual native real-chart attachment; finite tagged face readback | 0 |

First implement/accept the two pure generic weighted lemmas and native collar-value corollary. That can pay one prospective Open removal with no native PDE work. Subsequent helpers can be shared across the other candidates, but each native attachment and original prerequisite must be independently reviewed. Do not report five saved Open items before those adapters exist.

Keep parameter-convergence-topology and its designated-limit uniqueness. Keep parameter-compactification as the original compactness producer; I do not recommend pruning its broader original compactness contract just from the index-zero local-atlas argument here.

## Accepted baseline and warm-build feasibility (read only)

The accepted local-fullness packet records source `1b176899008d295609fba86092ae6dcac749e21d`, run `47711828853` attempt1, provider artifact `16014098070`, SHA256 `d8410e090a1ad30e6f1a103d90d0f4c33680ab330c4707eb2008451c6aa344ac`, status PASS. Its exhaustive actual-origin audit explicitly contains all four public heads originating in `JainFirst.Analysis.NativeCurveLocalFullness`. Current bytes match that accepted source. The current `RegularZeroCoordinates` bytes also match its authenticated imported-source inventory; this is imported-lineage evidence, not a newly owned-origin audit.

I independently followed project imports from those two generic files: each has only itself in its project-source closure, with library imports underneath; every such project source matches that accepted inventory. The current Lean toolchain, Lake manifest and lakefile hashes match the accepted root configuration.

The existing main checkout has warm native outputs for:

- TauCeti.Geometry.Manifold.Boundary.OneDimensional;
- Mathlib.Topology.LocallyConstant.Basic;
- JainFirst.PSSClassCounts;
- JainFirst.Analysis.NativeCurveLocalFullness;
- JainFirst.Analysis.RegularZeroCoordinates.

The pure weighted contribution can avoid importing PSSClassCounts and its Floer dependency tree: import the direct TauCeti boundary theorem and mathlib locally-constant/finite-sum algebra. This minimizes baseline requirements. Source hashes and matching configuration identify compatible progress; mere presence of these oleans is NOT compiler acceptance or admission.

The isolated round-two checkout has no .lake. I did not provision, copy, inspect mutable build processes, run a build or claim an idle producer. Therefore a future build still requires owner coordination and the approved local_ci/provision/checkpoint workflow; if the identified warm/import baseline cannot be admitted, stop rather than trigger a cold project rebuild. The packet identifiers above support qualification, but I have not independently authenticated a newly restored Linux checkpoint or a new generic-proof execution in this pass.
