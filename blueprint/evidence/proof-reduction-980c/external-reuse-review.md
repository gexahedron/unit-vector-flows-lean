# External reuse, finite-energy reduction, and notation review

Review date: 11 December 2026. Repository reviewed: `gexahedron/unit-vector-flows-lean`, main `bb4df67` (the current main at the start of this work). This is a source and original-contract review, not a claim that external declarations have been imported or compiled in this project. The active starting graph contains 71 Open actions and one Conditional action.

## 1. External results that were checked

### DeepMind formal-papers: a useful one-manifold theorem, not an accepted proper-ray proof

Sources:

- <https://github.com/google-deepmind/formal-papers>
- <https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/Manifold/OneManifold/NoncompactLine.lean>
- <https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/Manifold/OneManifold/Basic.lean>
- <https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/Manifold/OneManifold/ArcGluing.lean>

`homeomorph_real_of_noncompact_connected_openArcCover` has the useful precise contract:

```lean
{M : Type u} [TopologicalSpace M] [T2Space M]
[ConnectedSpace M] [SecondCountableTopology M]
(hnc : ¬ CompactSpace M)
(hcov : ∀ x : M, ∃ e : ℝ → M, IsOpenEmbedding e ∧ x ∈ Set.range e) :
Nonempty (M ≃ₜ ℝ)
```

The file also has versions for `ChartedSpace ℝ M` and for the Euclidean one-dimensional model. The checked source files contain proofs rather than their own `axiom` or `sorry` declarations, but this review did not compile or exhaustively audit their transitive closure. The repository README explicitly permits `@[megatheorem]` declarations backed by private axioms and records transitive users with `@[megatheorem_corollary]`. A package-wide absence of `sorry` is therefore not an adequate acceptance check.

Compatibility is better than a generic port, but not free: formal-papers uses Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, matching this project. Its TauCeti revision is `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, whereas this project pins `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. It also introduces cslib and cslib-frontier dependencies. A whole-package dependency update is not justified by this result.

This could help prove `generic-topology--proper-ray`, but does not state its conclusion. The current action requires an injective escaping ray associated to the original curve, including exact equality with original curve tails and a cofinal original-time selection. Classification supplies a homeomorphism only after proving Hausdorffness, second countability, connectedness and noncompactness for a suitable neighborhood. One must still construct the second-countable open one-manifold containing the old curve, prove escape selects one real end, choose successive levels by last visits, and use the intermediate value theorem to recover the exact old-time tails. Those are real adapters; no action is retired by importing this theorem alone.

For comparison, Steven Sivek's classification repository is linked from his official publications page:

- <https://www.ma.ic.ac.uk/~ssivek/papers.php>
- <https://github.com/stevensivek/1-Manifolds>

It supplies another classification route, not the original-curve tail statement. Its full source and axiom closure were not audited here.

### TauCeti proper paths do not supply the required ray

Source: <https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/Connected/ProperRay.lean>.

`TauCeti.exists_locallyFinite_range_path` assumes a Hausdorff, weakly locally compact, locally path connected, sigma-compact space whose connected components are noncompact, together with a locally finite family of starting points. It produces sequences of points and paths between successive points whose path images are locally finite. It does not assert injectivity, an open embedding, exact original tails, or the required time selection. It cannot replace `generic-topology--proper-ray` as currently contracted.

### TauCeti Floer gluing does not cover the current Lagrangian gluing actions

Source: <https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Symplectic/Floer/Gluing.lean>. The fetched blob SHA was `20c5fcef95e64e88cfe19d2a2b48bf71281a6cb4`.

The checked theorem `TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add` concerns periodic cylinders in a finite-dimensional symplectic vector space. Its source is unweighted `CylinderSobolev.W1p`; the almost complex structure and Hamiltonian are independent of the longitudinal coordinate. It requires global coefficient and derivative bounds, supplied component right inverses, and exponential full C1 asymptotics. It constructs a weak corrected solution and uniqueness in the range of its right inverse inside a W1p ball.

The still-open Jain actions require the original positive-weight strip completion, moving Lagrangian traces, exact retained physical tubes and sections, parameter derivatives, the original one-phase slice, and geometric coverage/uniqueness. None is supplied by the periodic-cylinder theorem. Transferring its argument would reproduce a substantial part of those open constructions. No count reduction is claimed.

The newer domain-dependent module was subsequently checked in full:

<https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Geometry/Symplectic/Floer/Pregluing/DomainDependent/Gluing.lean>.

The checked blob is `ea1d449ae805dfc5ae120b8d5833183f6459d28e`. This revision uses Lean 4.37.0-rc1 and mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, so it is not compatible with the project's unchanged Lean 4.36.0/mathlib baseline. The module is absent at the Jain TauCeti pin.

Its strongest relevant endpoint is `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq`. It allows longitudinally varying component data, but still uses a finite-dimensional symplectic vector space, periodic cylinders, unweighted `CylinderSobolev.W1p`, supplied bounded component right inverses, exponential C1 ends, and global coefficient derivative/Lipschitz bounds. The components and their data are fixed; the glued data must agree exactly with their translates on the respective half-cylinders for all sufficiently large necks. The result constructs a smooth periodic solution uniformly close to the preglue at the original exponential rate. Its module documentation expressly excludes local surjectivity and transfer to closed symplectic manifolds. There are no own-source `axiom` or `sorry` declarations in the fetched file; its transitive axiom closure has not been compiled or accepted here.

These are substantive remaining adapters, not naming differences. Periodicity does not give moving Lagrangian boundary conditions; reflection would need additional symmetry absent from the native hypotheses. An unweighted norm estimate does not give the original weighted completion, selected tube or phase. For the H composition action, the exact finite-neck component data are `K(b + relativeScale(T) * c*)`, not the fixed limiting data `K(b)`. Replacing those data would invalidate the exact source equations. For end breaking, the theorem does not construct the variable-sigma correction. Coverage, parameter differentiability, original-slice uniqueness and retained-representative identifications are also missing. Thus the latest module still retires no current action, even before accounting for the version port.

### TauCeti derivative convergence is an interior, first-derivative result

Pinned source: <https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Floer/DerivativeConvergence.lean>.

`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer` uses a fixed smooth equation on an open subset of a complex coordinate plane times a vector space, smooth solutions, first derivatives uniformly bounded on every compact, and pointwise convergence. Its conclusion gives the equation and local uniform first-derivative convergence. It does not supply the required compact derivative bounds, closed-strip boundary estimates, varying-equation estimates, or all higher jets.

Thus neither `continuation-homotopies--composition-physical-jets` nor `continuation-homotopies--end-breaking-physical-jets` can be retired by this result. The same applies to the checked weak-limit module: an almost-everywhere weak equation is not the whole physical C-infinity convergence contract.

### Damian formalization assumes the geometric input in the relevant chapter

Sources:

- <https://github.com/t4v1/damian_formalizare>
- <https://github.com/t4v1/damian_formalizare/blob/main/MorseFloer/Part2/Ch11.lean>

The README uses Lean 4.34.1. The checked Ch11 blob was `1d46a6aa4febd772140206beb1a71845facfd4e9`; the README blob was `3299ccffafda219d547fc28a8a3967803c068e41`.

The chapter explicitly takes the Floer analytic input as hypotheses. `ChainMapPairs` assumes the cancellation of broken trajectories; `ChainHomotopyPairs` assumes the parametrized cancellation; `IsConcatenation` supplies the composition input. The geometric compact one-manifold/gluing statements have no Lean statement there. `transfer_chainMap`, `transfer_homotopy` and `floerHomologyEquiv` perform algebra from those inputs. They do not prove the missing geometry in this project. A port would add version and carrier adapters while leaving that geometry unchanged.

## 2. One additional local reduction: end-breaking finite energy

Target action: `continuation-homotopies--end-breaking-finite-energy`.

The earlier `proof-reduction-963e/composition-energy-review.md` retained this action because the correction changes the homotopy parameter sigma, and exterior identities at the corrected parameter had not been verified. There is now an exact source-level way to resolve that issue with the existing canonical boundary shear.

### Precise construction choice needed in the still-open frame action

`continuation-homotopies--end-breaking-uniform-frames` currently requires a boundary-compatible family `T_{e,R,sigma}` on the same completed source but does not literally name its constructor. Require its already-needed boundary trivialization to be the existing `relativeMovingTube` of the retained sigma-zero tube, with reference neck tau0 and actual neck tau0+sigma. Restrict its already-positive parameter radius to at most 1 and at most tau0/2.

This is a choice of the still-unconstructed family, using a proved canonical gauge, rather than a new analytic hypothesis. It must be explicit in the active producer, because a theorem about `relativeMovingTube` does not follow for every unrelated family merely from boundary compatibility. All later correction witnesses are then retained in that single family.

The source facts are:

- `NativeRelativeContinuationSectionMovingTube.lean`: `relativeMovingTube_value`, `_radius`, `_core`, `_region` are literal equalities to the base tube; `_map` identifies its physical map with `sectionGaugePhysicalMap`.
- `relativeMovingTube_local_tails`: for every completed state b and every closed-strip time, if `tau ∈ (tau0-1,tau0+1)` and `s ∈ sourceTails (|tau0|+2)`, its physical map equals the base tube's map at that same b. This is not only a statement about the zero section.
- `NativeRelativeContinuationSectionMovingClock.lean`: `sectionGaugePhysicalMap_inverse` is the exact inverse law, and `sectionGaugePhysicalMap_jointSmooth` is closed-strip joint smoothness. Thus the base tube map of b is smooth whenever the actual gauged map is smooth.

### Deduction for the same recovered map

Fix e=(v,w,tau0), an admitted R and the actual correction (x,sigma). Write f=T_{e,R,0}(x), g=T_{e,R,sigma}(x). Smoothness of g and its actual H_(tau0+sigma) equation are the existing direct recovery deductions.

1. The original component w has full end jets at the original rate and hence longitudinal ambient L2. `movingRelativeContinuation_fullEndJets_of_retainedRates` in `NativeRelativeContinuationSectionMovingEndJets.lean` already proves the exact end-jet statement for the same retained member, any finite neck and relative parameter. The original autonomous component v has the original-rate L2 theorem in `ContinuationFiniteEnergy/PreglueComponents.lean`.
2. The accepted `HomotopyEndBreakingPreglue` construction gives the original `NegativeBreakingPreglueAtLength` or positive certificate without replacing the central w. `negativePreglue_longitudinal_memLp_two` / its positive counterpart, together with translation invariance, give longitudinal L2 for the original centre U. This uses exact exterior equalities, not continuity at the compactified endpoints.
3. Use the inverse canonical shear and its smoothness to derive closed-strip smoothness of f from g. Apply `framedSection_physicalLongitudinal_memLp_two` to the same sigma-zero frame, the same regional x, the original positive weight and the centre L2 estimate. This gives longitudinal L2 for f without requiring that f solves any equation.
4. `relativeMovingTube_local_tails` gives g=f outside the fixed compact interval `[-(|tau0|+2), |tau0|+2]`. Apply `memLp_two_longitudinal_of_exterior` from `PreglueLp.lean`, using f on both ends. Smoothness controls the compact middle, so the actual g has longitudinal L2. There is no need to identify the sigma-dependent centre with a different preglue.
5. `translatedData_sameComplexStructure` identifies the actual J with J_A, independent of the longitudinal variable and neck. The equation gives the original density as omega(partial_s g, J_A partial_s g). The original compactified map has compact image. The compact-image two-form and ambient almost-complex bounds therefore bound its absolute density by B times the squared ambient longitudinal derivative. As in the accepted composition-energy review, B may depend on this fixed correction. `MemLp.integrable_norm_pow` and the domination theorem give integrability of the actual density.
6. Original smoothness, equation, boundary labels and complete chord paths, together with that integrability, are the native-strip fields for exactly g. No new threshold, endpoint choice, chart selector, weight, frame or cap is used.

This is a concrete mathematical reduction to existing Lean lemmas and retained open producer witnesses. It is not a report of a newly compiled end-to-end Lean application. If adopted, retire only this one finite-energy action; its downstream actions inherit the original correction and frame predecessors. Do not retire either physical-jets action by this argument.

## 3. Conventions for finite counts and operator identities

Primary sources checked:

- Katrin Wehrheim and Chris Woodward, *Functoriality for Lagrangian correspondences in Floer theory*, Section 4.1, especially pp. 32–33: <https://math.berkeley.edu/~katrin/papers/fall.pdf>.
- Jean-François Barraud, Mihai Damian, Vincent Humilière and Alexandru Oancea, *Floer homology with DG coefficients. Applications to cotangent bundles*, Sections 3.2, 3.4 and 3.5: <https://webusers.imj-prg.fr/~vincent.humiliere/papers/dgfloer2.pdf>.
- Dietmar Salamon, *Lectures on Floer homology*, Sections 3.3–3.4: <https://people.math.ethz.ch/~salamon/PREPRINTS/floer.pdf> (official author-hosted version, retrievable by the search tool).

Wehrheim–Woodward derive the homotopy equation by counting the two parameter endpoints and broken ends of a compactified one-dimensional universal moduli space. Barraud–Damian–Humilière–Oancea explicitly use continuation maps from their positive end to their negative end; their Definition 3.20 writes the map on a basis input as a sum of coefficients times output generators. Thus positive/negative ends are not universal synonyms for source/target. The current native convention can be retained; state it explicitly.

Suggested paper convention:

> For a finite set X, write k[X] for the vector space with basis X. A strip from input x to output y contributes to the coefficient of y in D(x). Matrices have output rows and input columns. We call D the strip-count operator. The proof uses the displayed operator identities and does not require the separate relation D squared equals zero.

For distinct finite carriers X and Y, an operator A:k[X]→k[Y] has coefficients A_(y,x). Composition B A has coefficient sum over y of B_(z,y) A_(y,x). Every matched broken configuration should be indexed by that actual intermediate carrier. Avoid identifying different endpoint sets through an arbitrary enumeration just to reuse a fixed-label lemma.

If the proof has not established D squared equals zero, use “intertwining identity” for D_Y A = A D_X, and “homotopy identity” for A_1+A_0 = D_Y H+H D_X over characteristic two. Do not call these “chain maps” or a “chain homotopy equivalence” until the relevant square-zero relations are available. The elementary expansion of weighted finite boundary sums does not itself need those relations; that is an algebraic observation specific to the reduced proof, not a stronger theorem imported from these papers.

The corresponding words “continuation operator,” “weighted count,” “compactified one-dimensional moduli space,” “broken strip,” “translation quotient,” and “strip-like end” are standard. Introduce project-specific terms such as a “native strip” once as the exact formal encoding of a smooth finite-energy strip with its fixed complete end paths, then use mathematical terminology in the main narrative.

## 4. Another external alternative: the 2026 cycle double cover formalization

The current `openai/cdc-lean` repository proves an unconditional cycle double cover endpoint, rather than merely assuming Seymour's theorem. Checked source revision: `577e9d9ea326d520f80672ee69b830bf1d513df5`.

- Endpoint: <https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Main.lean>, blob `9f3f3d64d659b3a259ce39abc6e968f1c8ccb608`.
- Exact affine-pair construction: <https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/CubicLabeling.lean>, blob `774d0b4240681fe28d085a2f961715b653233463`.
- Build/verification contract: <https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/README.md>.
- Independent primary exposition: Sang-il Oum, *A proof of the cycle double cover conjecture by OpenAI: An exposition*, <https://arxiv.org/abs/2607.16356>.

`CDCLean.cycleDoubleCover_of_bridgeless` takes a finite loopless labeled multigraph and its bridgelessness proof, and returns a nonempty cycle-double-cover type. Its final proof obtains a nowhere-zero flow with values in `Gamma = (ZMod 2)^3` from Jaeger–Kilpatrick, constructs a cover of a cubic expansion, projects it and decomposes it into cycles. The earlier six-flow endpoint is conditional, but the final endpoint is not. The README reports only the three standard Lean axioms. I inspected the source endpoint and construction, but did not reproduce their full kernel audit. Lean 4.31.0 and mathlib `9a9483a92959bc92bd6a60176dd1fe597298c1f8` require a port to the current project.

### What the affine-pair theorem actually adds

The cubic constructor is stronger than an unstructured list of cycles. Every edge e receives an unordered pair `{p_e, p_e + h_e}` of distinct elements of Gamma, where `h_e` is its nonzero characteristic-two flow value. At a cubic vertex, writing the first two flow values as x and y, the third is x+y. After a vertex-dependent translation t the three pairs are

\[
\{t,t+x\},\qquad \{t+x,t+x+y\},\qquad \{t,t+x+y\}.
\]

They are the sides of a triangle on three of the eight labels. The compatibility theorem makes the unordered pair agree at both ends of each graph edge. Its `CubicLabeling` result retains edge bases and parity at every vertex for each of the eight labels. It does not retain a real vector, a norm constraint, or a compatible orientation of those local triangles.

The following deductions and obstructions are my mathematical analysis of that precise interface; they are not claims imported from the CDC repository.

For each label s, the edges whose pair contains s form an even subgraph, and every original edge lies in two of these eight subgraphs. Orient each even subgraph Eulerianly and place its signed circulation in one orthogonal coordinate. Dividing by the square root of two gives a unit-vector flow in R8. A linear projection to R3 preserves conservation but generally changes edge norms; normalizing the projected edges individually generally destroys conservation. The missing dimensional step cannot be omitted.

### Exact obstruction to a fixed pair-to-vector formula

Suppose a universal recipe assigns an antisymmetric real vector U(p,q) to each ordered pair of distinct labels and solves every legal local triangle by

\[
U(p,q)+U(q,r)+U(r,p)=0.
\]

Every distinct triple p,q,r is a legal affine-pair triangle: take t=p, x=p+q and y=q+r. Fixing a base label 0 and using triangles with that label therefore forces

\[
U(p,q)=F(q)-F(p),\qquad F(q)=U(0,q).
\]

If every edge vector has unit norm, all eight points F(p) are pairwise at distance one. After subtracting F(0), the seven difference vectors have Gram matrix with diagonal one and off-diagonal one-half. This matrix is `(I + 11^T)/2`; its eigenvalues are four once and one-half six times. Its rank is seven. Such points cannot lie in R3.

This is a rank argument, not a numerical failure of one attempted embedding. It rules out a fixed additive pair recipe based on the eight cube labels, a fixed tetrahedral labeling, or any other eight-point realization that is required to work for all allowed triples. It does not rule out a graph-dependent construction with extra data. For the standard cube specifically, the three Hamming distances give three different edge lengths. On the triangle 000, 100, 110, normalizing the two side vectors and the diagonal separately makes their sum nonzero.

### Exact obstruction to using only the seven nonzero flow values

A second possible shortcut forgets the bases and assigns one unit vector v_h in R3 to each nonzero h in Gamma, permitting signs at each incidence. Every two distinct nonzero values x,y lie on the legal triple x,y,x+y. If signed copies of the three assigned unit vectors sum to zero, taking the norm of a signed sum of the first two gives

\[
|\langle v_x,v_y\rangle|=\tfrac12.
\]

Consequently the seven symmetric rank-one matrices `P_h = v_h v_h^T` have Hilbert–Schmidt Gram matrix with diagonal one and off-diagonal one-quarter. This is `(3I + 11^T)/4`, which has rank seven. But symmetric 3-by-3 real matrices form a space of dimension six. This is impossible. Thus choosing seven fixed real unit directions from Fano-plane, tetrahedral or quaternion labels cannot supply the general additive flow, even allowing arbitrary signs on every legal triple. Quaternion multiplication identities around a triangle are multiplicative identities and do not remove this additive obstruction.

A compression to four point labels also needs a new theorem. If the used pair graph admitted a proper four-coloring, its triangle at each cubic vertex would map to a triangle of K4. Color K4's edges by its three perfect matchings. Pulling back those three colors would properly three-edge-color the original cubic graph. Therefore a four-label compression is already too strong for a general snark. The affine-pair theorem asserts no such compression.

### The exact remaining Gram-matrix statement for a CDC-based route

After choosing Eulerian orientations, let A be the real edge-by-eight matrix whose row e has the two signs carried by the two covering labels and zero elsewhere. If B is the oriented vertex-edge incidence matrix, then `BA = 0`. A sufficient missing theorem would produce a symmetric positive semidefinite matrix Q such that

\[
\operatorname{rank}(Q)\leq 3,
\qquad (AQA^{\mathsf T})_{ee}=1\quad\text{for every edge }e.
\]

Factoring Q as `XX^T` would give the required real three-dimensional flow `AX`. Without the rank condition, `Q = I/2` solves these equations immediately. Neither the F2 compatibility system nor its dual-obstruction proof asserts this low-rank real feasibility. One could allow one column per oriented cycle component instead of one per label; that makes the same missing statement larger, not proved. A successful new argument may need to choose the cover and orientations jointly. I found no formalized theorem providing that statement. It is a new mathematical route, not a finite graph-carrier adapter, and earns no reduction credit here.

### Check against the published geometric-flow conventions

Mattiolo, Mazzuoccolo, Rajník and Tabarelli, *Geometric description of d-dimensional flows of a graph*, Australasian Journal of Combinatorics 94(3) (2026), 376–384, <https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p376.pdf>, distinguishes exactly the missing hypotheses. Their Theorem 2.2 identifies integer root-vector flows in the sum-zero hyperplane with **oriented** d-cycle double covers; Remark 2.1 identifies the corresponding full sphere with an S^(d-2)-flow. Thus four oriented cover colors would give S2, while five would give S3. Their Proposition 2.6 obtains a non-unit norm interval from an ordinary d-cycle double cover, not the S2 conclusion. Their Petersen example separates the root-vector and sphere conditions. These facts agree with the exact adapter obstruction above; ordinary CDC existence cannot be silently substituted for an oriented four-color cover.

For the paper, write S2-flow or unit-vector flow in R3 consistently. “Two-dimensional flow” can mean a vector in R2 in the Euclidean-flow-number literature, whereas “two-dimensional unit vector flow” elsewhere refers to the sphere S2. Explicitly stating the ambient dimension avoids that ambiguity.

Other candidates checked include `utkuokur/CycleDoubleCover_lean`, Hussein Houdrouge–Bobby Miraftab–Pat Morin's *2-dimensional unit vector flows* (<https://arxiv.org/abs/2602.21526>), and the construction repository <https://github.com/s-kav/s2-flow-research>. No exact general S2 existence theorem suitable for import was found. The checked HMM statements give characterizations and composition/construction results, not the universal endpoint. Explicit constructions for snark families do not discharge the arbitrary-graph case.

## 5. Shared physical-jet adapter: promising, explicitly unfinished

The local project's `ContinuationJets/C0Smooth.lean` is much stronger than the external first-derivative convergence theorem. The existing frozen-family lift and moving-boundary gauge can turn both varying H problems into one fixed graph equation. The detailed original-carrier audit is `homotopy-physical-jets-review.md`: it checks compact images, product metrics, fixed product Lagrangians, positive vertical tameness, arbitrary physical chart derivatives, exact full source windows, and the actual finite-T parameter `b + relativeScale(T) * c*`. It preserves the old weight, rate, index, selected representatives and gauges.

There is nonetheless a real missing shared Lean adapter: reorder the parameter and source planes, prove the product embedding and pulled-back structure have the precise hypotheses of the existing all-jets theorem, then bind its conclusion to each original H carrier. The expected scope is roughly 150–300 lines plus the two application wrappers. This is not a new gradient or elliptic estimate, but it must be implemented, compiled and independently audited before either original action can be removed. Both `continuation-homotopies--end-breaking-physical-jets` and `continuation-homotopies--composition-physical-jets` therefore remain Open and contribute zero retirements in this session.

The approved potential module is `JainFirst/Unconditional/ContinuationJets/ParameterFamily.lean`, with an independent contribution manifest. It was not created as uncompiled evidence. Compatible accepted analytic project outputs were absent locally. The committed accepted H packet contains 61 source/log/receipt files and no binaries; the accepted jet checked-evidence archive contains 73 members and no binaries. The larger all-attempts archive contains some strict-root binaries, not the complete analytic closure. The compatible remote checkpoints are about 3.6 GB each, and the normal checkpoint restore stages and verifies the complete artifact rather than a selective root closure. An attempted approved GitHub artifact download failed. No broad checkpoint download or accidental cold analytic build was started. This is an implementation/cache limitation for the future adapter, not evidence of an additional analytic hypothesis and not grounds for counting the actions as complete.

## Final independent check (11 December 2026)

A second source-level review re-fetched the pinned CDC endpoint, the full affine-pair construction, README and toolchain. The endpoint and construction blobs match the recorded SHAs exactly; README blob is `754d60e043a7ab7824386e099056b68395d0f1e7`, and toolchain blob is `18640c8b066b182147f324d3aefd8ee48ee45238`. The reviewer also read the primary geometric-flow paper directly and confirmed Theorem 2.2, Remark 2.1 and the distinct ordinary-cover bound in Proposition 2.6. No external project build or transitive axiom replay is being claimed.

The two dimensional obstructions below are valid under their stated universal-recipe hypotheses. The first requires one antisymmetric pair map satisfying every legal triangle identity; the second requires one fixed unit direction per nonzero characteristic-two label, allowing arbitrary incidence signs. They do not rule out graph-dependent choices, a specially selected cover, or a new global geometric argument. The proposed positive-semidefinite rank-three condition is sufficient for a flow in the linear span of the chosen oriented cover coordinates; it is not claimed necessary for every possible unit flow on the graph.

**Final reduction credit from external imports: zero.** The existing project's canonical relative shear supplies the separate finite-energy reduction, and the common parameter-family jet adapter is a concrete future implementation opportunity. The latter still needs its product-coordinate Lean adapter, exact original-family wrappers, compatible analytic dependency artifacts, strict compilation and independent original-contract review. It cannot be used to remove either current physical-jet action in this publication.

## Acceptance boundary

External research found useful lemmas, a newly formalized graph theorem and a promising shared local adapter, but no external theorem that by itself closes a current analytic action with the existing hypotheses and negligible adapters. The proposed finite-energy reduction above is local to the project's existing canonical moving-boundary construction. The new domain-dependent gluing result, CDC theorem and unfinished jet adapter each receive zero reduction credit. Any final count reduction should identify the exact retired action and the changed producer convention, and should not be attributed to an unimported or axiom-backed external theorem.
