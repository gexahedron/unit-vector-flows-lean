> **Historical first-pass review, superseded in part by round 2.** The universal-coefficient / fixed F₂(t) route is not adopted. The selected route retains the already-formalized generic field and its incident involutions. References to full stage homology, chain complexes, or a full square identity are replaced where specified in [round2-report.md](round2-report.md). The external-source and mathematical investigations below are preserved as research history, not current acceptance or workload claims.

# Mathematical simplification review for the v2 proof

Research and source-contract review, 9 December 2026. Baseline: `gexahedron/unit-vector-flows-lean` at `3367d65f2473ad7ed8255f26ec801dfd400715b0`. The additive source files described below are in `/tmp/jain-simplify-308c/JainFirst/Pairwise/`. This note distinguishes proved algebra, current geometric interfaces, genuinely removed analytic obligations, and optional expository changes. Lean compilation and exhaustive axiom checks are being run separately by the parent agent; this note does not claim their success.

## 1. Main result of the audit

The graph argument can be proved using the actual finite strip-count operators without first proving that every ordinary stage operator squares to zero. It needs only

\[
E(d):\quad \ker d\subseteq\operatorname{im}d,
\]

the actual cross-block identity on the incoming cylindrical count, and concrete one-sided continuation retracts. This removes the all-stage square-zero theorem from the graph endpoint. It also removes the need to construct the ordinary index-two compactifications, including their ordinary disc-bubble collars, merely to establish those squares. The existing rigid ordinary endpoint finiteness and the continuation/homotopy analysis must remain.

There is a second reduction at the only local square calculation still needed. After the established support and symmetry reductions, one diagonal identity at the chosen maximum chord forces all four local cross-circle counts to vanish. Thus the local compactification obligation can be confined to that single self-ended index-two fibre. It is not necessary to construct the full sixteen-entry local curved-square identity for this proof.

Neither conclusion constructs the outstanding gluing or continuation counts. In particular, the local disc-bubble compactification is still a real analytic obligation. The compact one-sided homotopies comparing independently selected ordinary and cylindrical end data must also be counted, not inferred from two intertwining maps.

## 2. Why no ordinary square is used by the graph algebra

### 2.1 The actual existing property

`TwoBlockAcyclicity.lean` defines `Acyclic d` by

```lean
∀ x, d x = 0 → ∃ y, d y = x
```

There is no square-zero field in this definition. When no square-zero theorem has been assumed, the manuscript should write the displayed inclusion or define it explicitly. Calling the vector spaces complexes or taking their cohomology would introduce a premise the reduced proof deliberately no longer needs.

Let

\[
D(u,w)=(d_Uu+aw,d_Ww),\qquad d_Ua+ad_W=0.
\]

The following arguments hold over an arbitrary ring and arbitrary modules; finite-dimensionality and characteristic two are not needed.

**Total and upper imply lower.** Suppose `E(D)` and `E(d_U)`. If `d_Ww=0`, the cross identity gives `d_U(aw)=0`. Choose `u` with `d_Uu=aw`. Then `D(-u,w)=0`. A D-primitive of `(-u,w)` projects to a d_W-primitive of w. Thus `E(d_W)`.

**Total and lower imply upper.** Suppose `E(D)` and `E(d_W)`. If `d_Uu=0`, choose `(p,q)` with `D(p,q)=(u,0)`. Then `d_Wq=0`, so choose z with `d_Wz=q`. The cross identity gives `d_U(az)=-aq`. Hence `d_U(p-az)=d_Up+aq=u`. Thus `E(d_U)`.

**Upper and lower imply total.** Suppose both diagonal inclusions hold, and `D(p,q)=0`. Write `q=d_Wz`. Then `d_U(p-az)=d_Up+aq=0`; write `p-az=d_Uu`. Now `D(u,z)=(p,q)`.

The first two implications are sufficient for either orientation of the graph edge replacement. The third is inexpensive and records the full elementary algebra, but the manuscript can retain only the direction consumed by the argument.

These proofs are implemented in the new `RawStripExactness.lean`:

* `lower_of_total_and_upper_of_cross`;
* `upper_of_total_and_lower_of_cross`;
* `total_of_upper_and_lower_of_cross`;
* `EdgeComparison.torus_acyclic_of_cross`.

The original stronger theorems remain untouched.

### 2.2 The existing one-sided retract already has exactly the right strength

`EdgeReplacement.lean` defines `ChainRetract d d'` by actual linear maps i, p, h with

\[
d'i=id,\qquad dp=pd',\qquad 1=pi+dh+hd.
\]

The direction is `E(d') ⇒ E(d)`. For `dx=0`, the intertwiner makes `i(x)` d′-closed. If `d'y=i(x)`, then

\[
d\bigl(p(y)+h(x)\bigr)=p(i(x))+d(h(x))=x.
\]

The existing theorem `ChainRetract.acyclic` proves this without using either operator square. The record's historical name does not license calling the raw operators differentials in a complex; the paper can simply give these three operator identities.

### 2.3 The native graph endpoint retains the actual counts

`RawFiniteStageCountEndpoint.lean` copies the existing `FiniteCountWitness` interface and forgets only `square`. It retains:

1. the original selected `StageCounts G s` for every ordinary stage;
2. the entire original native chord and isolated-strip carriers, including every coefficient contribution;
3. the original integral exponent assignment and its specialization by the same edge coefficients f;
4. the nonempty base carrier and the zero actual base matrix;
5. the old concrete `EdgeComparison` at each edge;
6. the original terminal convention that disjoint constraint sets force zero Hamiltonian.

The raw endpoint does not substitute a chosen subset of generators, a parity-filtered carrier, a surrogate matrix, or a more convenient selected family. The finite-set induction uses the new square-free triangle implication. At the final stage, geometric disjointness and the zero-Hamiltonian convention imply that the actual full chord carrier is empty. The only operator on that zero-dimensional space satisfies E, contradicting the propagated failure of E. This is exactly the original graph contradiction with an unnecessary hypothesis removed.

`RawGenericFiniteEndpoint.lean` connects this endpoint to the existing generic circulation and unchanged cubic/multigraph reduction. Its final theorem remains conditional on constructing the raw count witness for each graph.

## 3. Independent endpoint data: avoid a hidden strictification problem

### 3.1 Why a further interface is useful

The selected incoming native triangular matrix is constructed on the independently chosen cylindrical end datum `Q.data pStar`, while the ordinary stage endpoint uses one coherent family `P.data s`. Two maps between these spaces that merely intertwine their operators do not imply E transfers. Nor do two arbitrary homotopies automatically turn a strict triangle over Q into a strict triangle over P.

The old `EdgeComparison dP_sphere dP_torus` is therefore a sound but stronger target than the geometry initially produces. The first raw endpoint conservatively retained it. The additional `RetractedEdgeComparison.lean` avoids imposing that strictification.

Write S and T for the ordinary sphere and torus operators. Write U and W for the actual incoming sphere and torus operators, O for the actual outgoing operator, and C for the literal triangular incoming operator. Retain four actual retracts:

\[
\mathrm{Retract}(U,S),\quad
\mathrm{Retract}(O,S),\quad
\mathrm{Retract}(C,O),\quad
\mathrm{Retract}(T,W).
\]

Each is a concrete triple of maps with its two intertwining equations and its one-sided homotopy. Their directions give

\[
E(S)\Longrightarrow E(U), E(O)
\Longrightarrow E(C)
\Longrightarrow E(W)
\Longrightarrow E(T).
\]

The step from E(C) to E(W) uses E(U) and the original cross identity. No compatibility among the four homotopies is required. No ordinary square is reintroduced. Both sphere-upper and sphere-lower orientations are implemented.

`RetractedFiniteStageCountEndpoint.lean` places this certificate in the graph witness, preserving the original ordinary stage data exactly. The new auxiliary spaces/operators are a generic algebraic certificate; their geometric construction must instantiate them by the retained native Q matrices and counted maps. The file explicitly does not claim that generic record fields are already such native geometric data. Existing strict comparisons embed by identity endpoint retracts.

### 3.2 The needed compact homotopy data already exist, but their counts remain open

The actual fixed-boundary round-trip families are implemented in:

* `NativeRelativeContinuationCompact.lean`;
* `NativeRelativeContinuationCompactRelative.lean`;
* `NativeRelativeContinuationSectionCompact.lean`;
* `NativeRelativeContinuationCompactCurvature.lean`;
* `NativeRelativeContinuationCompactCorrectionBound.lean`.

These supply the concrete family, identity member, composition windows, exact retained collars and curvature control. They do not prove the counted homotopy identity. That application must be stated explicitly for compact P–Q comparisons as well as for the moving cylinder. It falls in the same low index range and does not need ordinary disc-bubble gluing.

## 4. Audit of the analytic obligations removed and retained

The independent source audit is recorded in `square-free-native-review.md` in the same research directory. Its main theorem-level checks support the following table.

| Obligation | Before reduction | After reduction |
|---|---|---|
| Actual ordinary stage rigid fibres and finite count matrices | All graph stages | Unchanged; necessary |
| Ordinary stage matrices square to zero | Every stage | Not required |
| Ordinary index-two compactification for those squares | Every stage, arbitrary graph target size | Not required by this graph route |
| Ordinary minimal-disc collars for those squares | Every stage | Not required by this graph route |
| Incoming cylindrical cross-block boundary identity | Selected incoming members | Unchanged; necessary and already has a native theorem without square premises |
| Fixed continuation finite counts/intertwiners | Selected directions | Unchanged; necessary and not yet all constructed |
| Moving-cylinder one-sided counted homotopy | Required round-trip direction | Unchanged; necessary |
| Compact independent-end one-sided counted homotopies | Needed implicitly to compare P and Q | Must be explicit; existing data families can be reused |
| Local trine index-two boundary identity | Full four-generator curved square | One self-ended diagonal fibre suffices |
| Product transfer of the local zero count | Actual split base datum | Unchanged; necessary |
| Relative classes, area/Maslov accounting, energy and bubble extraction | Compact/cylindrical families | Unchanged where needed to exclude bubbles |

### 4.1 The actual cross identity has no hidden ordinary square

The theorem `selected_incoming_offDiagonalIdentity` in `NativeCylindricalWeightedOffDiagonalIdentity.lean` uses the selected incoming compactification and the retained regularity. It concludes the exact cross identity for the three literal weighted matrix blocks. It does not assume either diagonal square, an ordinary potential calculation or an ordinary disc collar.

Its coefficient proof uses the actual finite boundary, original labelled-class constancy and two-strip weight multiplication. Geometrically, a bubble in an index-two cross-block sequence would leave a chain of total index at most zero. Regular nonstationary autonomous levels have positive index, and the distinct exterior ends force at least one such level. Thus concentration is excluded rather than glued. The complete same-end block identifications are already included in the native end-block results.

### 4.2 Continuation and homotopy dimensions exclude bubbles

For fixed continuation, a regular principal solution has nonnegative index because there is no translation quotient. The boundary of an index-one continuation fibre consists of a rigid index-zero continuation solution and an autonomous index-one end strip. A Maslov-two bubble would leave principal expected index at most −1, so it is absent. This is an exclusion argument using the actual class/index identity and regularity, not a claim that those identities follow merely from genericity.

For a one-parameter homotopy, the boundary identity counts fixed-parameter index-zero solutions with one parameter. Removing a Maslov-two bubble leaves expected dimension at most `−2+1=−1`. State-plus-parameter regularity excludes it. The remaining boundary consists of the identity face, the two selected continuation maps composed, and the two autonomous breakings that give dh+hd.

The actual class conservation, index attachments, energy bounds, extraction, finite counts, composition/breaking collars and same-selected-family homotopy still need to be established wherever currently Open. Those tasks cannot be dropped. They can be proved without using ordinary index-two disc collars.

### 4.3 Scope reduction versus deletion of catalog nodes

The baseline catalog contains 1,293 records, but the active target prerequisite closure already contains only 791. The 502 outsiders, including 41 Open and eight Conditional records, were already outside the chosen proof. They must not be counted as new savings.

Deleting the explicit ordinary square prerequisites mechanically makes only six more current nodes unreachable (`pair-square`, its curved identity and same-family potential cancellation, and three curvature/antidiagonal nodes). The substantive saving is broader than that node count: shared analytic contracts presently quantify over both the local selected trine datum S and every ordinary graph datum P(s). Their full disc-bubble/collar branch may now be required only for the local datum. With the scalar refinement below, even the local required end fibre narrows.

Preserve all source files and shared lower-level results. A generic ordinary gluing estimate may still be useful as an engine for continuation end-breaking, even when its standalone ordinary index-two compactification is unnecessary.

## 5. One local diagonal boundary identity

### 5.1 Exact original coefficient order

The matrix in `ReversalCancellation.differential` uses the order

\[
(M_+,m_+,M_-,m_-)
\]

with columns as inputs. After the same-circle entries vanish, the four possible remaining coefficients are

\[
dM_+=s_2M_-,\quad dM_-=s_4M_+,\qquad
dm_+=s_1m_-,\quad dm_-=s_3m_+.
\]

Thus the single `(M_+,M_+)` entry of d² is `s_4 s_2`. The factor swap gives

\[
s_4=b\,\sigma(s_2),\qquad b\in R^\times.
\]

In an integral domain, `s_4 s_2=0` implies `s_2=s_4=0`: if the second factor is not zero, the first is zero, so the unit and injectivity of σ force the second to be zero after all.

Antipodal reversal sends the endpoint fibre `M_+→M_-` to `m_-→m_+` and the fibre `M_-→M_+` to `m_+→m_-`. The actual weight character comparison is constant on each fixed endpoint fibre, giving units c,d with

\[
s_3=cs_2,\qquad s_1=ds_4.
\]

Consequently all four coefficients vanish. These factors need not equal one; retaining them avoids unnecessary gauge normalization.

`OneDiagonalVertexCancellation.lean` implements the scalar conclusion and its exact original 4×4 matrix version. Its hypotheses contain only this single diagonal scalar equation, the semilinear swap and the two reversal unit relations. There is no full-square premise hidden in a wrapper. Characteristic two is needed upstream for the same-circle cancellation; the final domain algebra does not need a characteristic hypothesis.

### 5.2 The remaining local geometry

The needed boundary theorem is the parity identity on the compactification of the actual index-two strip fibre from M+ to itself. Its broken ends give the scalar product. A minimal-disc bubble has a stationary principal component at this fixed chord. The trine and torus disc potentials vanish under the conserved coefficient relation, so the bubble contribution vanishes.

For this stationary principal, strip translation normalizes the finite nodal coordinate to zero. The statement needed by this proof can therefore fix that coordinate rather than requiring arbitrary node-position uniformity. This does not produce the local nodal inverse or the local collar: their actual same-Sobolev-realization properties, local fullness, uniqueness and boundary topology remain necessary.

The baseline native matrix theorem `nativeHeightFiniteMatrix_eq_zero` asks for the full square. Its support theorem already proves the exact Boolean-coordinate support from actual parity and free reversal. The general cross-fibre reversal homeomorphism and signed labelled-class identity also exist. Adapting their finite sums to the two coefficients above is elementary and preserves the complete native carriers. That adapter must be supplied before calling the abstract scalar theorem a completed actual-native local cancellation theorem.

## 6. Universal local coefficients and specialization

This is a sound additional simplification of coefficients. Its main value is a shorter mathematical exposition and a smaller future coefficient interface; the current generic-field automorphism machinery is already largely formalized, so it should not be advertised as removing a comparable open analytic frontier.

Perform the fixed local finite calculation once over

\[
R=\mathbb F_2[a^{\pm1},b^{\pm1},(a+b)^{\pm1}].
\]

This is a localization of the polynomial domain, hence a domain. The substitution

\[
\sigma(a)=a,\qquad \sigma(b)=a+b
\]

is an involution and preserves the inverted multiplicative set: it fixes a and exchanges b with a+b. The relevant universal zero-sum triple is `(a,b,a+b)`. Any coefficient weights and endpoint ratios used in the proof must be obtained from the same original integer-labelled evaluation; then they are monomial units in R. No arbitrary extension of a field character should be silently replaced by an R-valued one.

The local matrix has finite entries. The involutive free-pair cancellation works in a characteristic-two domain, not only in a field. In a nonempty invariant fibre, applying the unit weight comparison twice gives `c²=1`; characteristic two and the domain property imply `c=1`. The scalar semilinear argument also uses only the domain property. Thus the universal matrix is literally zero before specialization.

Given any characteristic-two field K and nonzero `f1,f2,f3` with `f1+f2+f3=0`, evaluation `a↦f1`, `b↦f2` extends to R, because all three denominators map to nonzero elements. This includes algebraically dependent triples and finite fields. It is crucial to use this localization, not the full rational function field in a,b: an arbitrary dependent triple cannot define a map out of that field.

Specialization preserves each finite matrix entry and every original integer monomial coefficient. No flatness assertion is needed: the matrix is already zero, and ring homomorphisms preserve zero. There is no requirement that the final field admit a global automorphism exchanging the two particular incident edge coefficients.

As a result, a graph circulation can use a single transcendental t. Enumerate edges and choose a cycle C_j containing edge e_j. Set

\[
f_e=\sum_{j:e\in C_j}t^j\in\mathbb F_2(t).
\]

The coefficient of `t^j` in `f_{e_j}` is one, so each edge weight is nonzero. At a cubic vertex, each selected cycle contributes to either zero or two incident edges, hence the vertex sum is zero in characteristic two. The proof does not need independent indeterminates or a transvection of the whole graph coefficient field at each vertex.

The universal local ring is an exception to a manuscript convention that all chain objects are vector spaces over a field. State the local calculation in finite free R-modules, and then specialize to K. The raw graph spaces remain finite-dimensional K-vector spaces.

### Cheaper implementation through the universal fraction field

Most existing native weight and symmetry interfaces are written for `[Field K]`. They do not all need to be generalized to arbitrary rings to implement the preceding argument. Let F be the fraction field of R. The original integer-labelled evaluation defines the same finite monomial matrix over R, and its coefficientwise image under the injective map `R→F` is the canonical finite matrix over F. Existing field-valued symmetry/character results prove that image matrix is zero. Injectivity reflects each zero entry back to R. Only then apply the evaluation `R→K`.

The original native field evaluation may differ from the canonical integer one by endpoint units. The existing theorem `exists_nativeIsolatedCoefficient_nativeModuli_scalar` in `NativeHeightFiniteLaurentCount.lean` already gives exactly that comparison on each entire fixed-ended carrier. Its finite sum consequence transfers vanishing without choosing a new carrier or normalizing the units. Thus the required new algebra is finite-sum compatibility with ring homomorphisms and injectivity, plus the localization/evaluation construction. There is still no specialization map from F to an arbitrary K. This route reuses the established field APIs and avoids a broad ring-generalization project.

No invariant-subring theorem is needed by the cancellation. If one is wanted for an alternative coefficient presentation, the exact fixed ring is

\[
R^\sigma=\mathbb F_2[a^{\pm1},(b(b+a))^{\pm1}].
\]

Indeed put z=b/a and w=z(z+1). The ring is the free rank-two module `A⊕Az` over `A=F2[a^{±1},w^{±1}]`, with relation `z²+z=w`. Inverses are `z^{-1}=(z+1)/w` and `(z+1)^{-1}=z/w`, and σ(z)=z+1. A fixed `r0+r1z` has r1=0. This verifies the actual fixed ring without averaging in characteristic two.

The graph adapter has now been implemented additively in `RationalGraphCirculation.lean`. It uses the original actual `GenericCirculation.binaryCirculation G hb j`, reindexes edges through `Fintype.equivFin E`, applies the already proved `PolynomialCirculation.rationalEncoded`, and promotes the resulting nonzero values to units. A polynomial additive homomorphism transfers the original binary divergence identities. `circulation_vertex` proves the literal three-weight zero-sum equation for the chosen incident-edge equivalence. `RationalRetractedFiniteEndpoint.lean` gives the corresponding conditional graph endpoint over the fixed field `RatFunc (ZMod 2)`.

## 7. Other simplifications assessed

### 7.1 Direct Fredholm conjugacy

For the factor permutation P, the nonlinear Floer section satisfies `F(Pu)=P_*F(u)`. For the anti-symplectic antipode and source reflection `r(u)(s,t)=rho(u(-s,t))`, anti-invariance of J and oddness of H give `F(ru)=-rho_*F(u)(-s,t)`. Differentiating at a solution gives conjugate Fredholm operators, with an invertible minus sign in the target of the second identity.

The chosen positive even exponential weight is invariant under s↦−s; P and rho are round isometries, and the original trace boundary conditions are preserved. Therefore kernels and cokernels are identified and the Fredholm index is unchanged. This proves rigid index-one carrier transport directly. It avoids a paper detour through an isolated-orbit criterion and a large compact-open/phase-slice equivalence argument.

However, the repository already has the isolated-carrier and index-one bridge formalized. Replacing the implemented route with a new derivative-conjugacy adapter may add work. Treat this primarily as a clearer paper proof, and reuse the existing implementation unless a native conjugacy interface is already cheaper.

Khovanov–Seidel use the kernel/cokernel argument in the proof of Lemma 5.14 of *Quivers, Floer cohomology, and braid group actions*: <https://arxiv.org/pdf/math/0006056>. Their involution is symplectic; the antipode-plus-reflection formula here must be checked with its own sign. It is a method and convention reference, not a theorem that automatically covers this anti-symplectic setup.

### 7.2 Product index additivity

For the literal split datum, the linearized Fredholm operator is a direct sum. An inactive stationary factor is invertible with index zero; every regular nonstationary factor has index at least one from the translation direction. Thus an index-one product strip has exactly one nonstationary factor. This is a short conceptual replacement for isolated-product topology in prose.

Again, the actual product isolated-carrier decomposition already exists and is used by the native finite sum theorem. There is no current open-frontier saving from rewriting it merely to use a more familiar argument.

### 7.3 General cobordism and Fukaya theorems

Biran–Cornea's *Lagrangian Cobordism I*, Theorem 2.2.1 and Lemma 4.4.1, provide the closest standard cobordism mechanism: <https://arxiv.org/pdf/1109.4984>, official journal manuscript <https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf>. The basic statements use Z2 coefficients and uniformly monotone collections with a shared disc count. The current proof retains explicit nontrivial multiplicative weights, relative class evaluations and particular incoming/outgoing identifications. Their weighted extension must be verified, not assumed from the unweighted statement.

Importing a full derived Fukaya/cobordism theorem into Lean would require infrastructure for higher polygons, coherent perturbations and the weighted adapters. For this single conclusion the raw strip-count proof keeps fewer constructions. A theorem from a paper is not a formalized library item, and no existing suitable Lean Floer package was identified by this mathematical audit.

### 7.4 Homogeneous-disc and Chiang-Lagrangian results

Evans–Lekili, *Floer cohomology of the Chiang Lagrangian*, <https://lekili.freemath.xyz/research/chiang.pdf>, contains useful homogeneous-disc regularity arguments. Its Chiang Lagrangian is the unordered orbit in CP3 with different fundamental group, homology and coefficient-character behavior. It is not the ordered SO3 trine orbit in `(CP1)^3`. Its Floer nonvanishing theorem cannot replace the local pair computation here. The regularity method can be cited where its hypotheses are checked.

Likewise, results on Platonic Lagrangians in projective spaces are not ready substitutes for this ordered product orbit. Avoid a reuse claim based only on shared SU(2) symmetry or terminology.

### 7.5 Alternatives that were rejected

* Passing to a universal cover does not simply erase Maslov-two boundary bubbles: boundary sheet changes and local systems must still be accounted for. It does not remove the required local obstruction calculation for free.
* An unperturbed Morse–Bott or pearl model might shorten informal counts, but requires clean-intersection comparison and its own compactification/gluing in Lean. The current actual four-chord model is already integrated.
* Deformation by handle slides or bifurcations could replace continuation maps in principle, but would introduce a new bifurcation theory and global control of its singular events. It is not currently a smaller formalization.
* Hamiltonian shrinking of the torus to a neighborhood of the antidiagonal is not a justified geometric shortcut; action/area constraints and the actual cobordism topology remain.

## 8. The measured-norm disc inverse obstruction

The source `Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean` proves `ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face` for the specified ordinary conformal W^{1,p} source norm and measured L4 target norm. On an existing ordinary disc face, no full right inverse has a fixed uniform bound as the neck length tends to infinity. A normalized inverse on a subspace with norm-at-most-one inclusion would yield a full right inverse with that same bound, so it cannot bypass this obstruction.

The theorem does not prove nonsurjectivity, and it does not refute the geometric gluing theorem or Jain's conjecture. It identifies an incompatible quantitative claim for a particular analytic realization.

The raw graph reduction removes the need for the ordinary-stage instance of that disputed inverse theorem. It does not automatically repair the local trine nodal inverse or prove that its chosen norms have the needed estimates. The remaining one-fibre local construction should be reviewed independently.

A possible repair if retaining a wider gluing theorem is to allow polynomial inverse growth `M_R≤C(1+R)^k`, with exponentially small residual e_R and controlled derivative Lipschitz bound L_R. A Newton argument can work if `M_R² L_R e_R→0`, with correction size `O(M_R e_R)` and a shrinking permitted radius. This would preserve the original norm/readout spaces. But the current obstruction gives a lower bound, not a polynomial upper bound, so this is a research proposal rather than a solved estimate.

## 9. Implementation and acceptance boundary

The additive contribution currently consists of:

* `RawStripExactness.lean`;
* `RawFiniteStageCountEndpoint.lean`;
* `RawGenericFiniteEndpoint.lean`;
* `RetractedEdgeComparison.lean`;
* `RetractedFiniteStageCountEndpoint.lean`;
* `OneDiagonalVertexCancellation.lean`;
* `RationalGraphCirculation.lean`;
* `RationalRetractedFiniteEndpoint.lean`;
* `V2ProofReductionAudit.lean`.

The implementation manifest is `ci/lean/contributions/v2-simplification-308c.json`. The audit enumerates all declarations by their eight origin modules, including generated/private declarations, and allows only `propext`, `Classical.choice` and `Quot.sound`. It separately checks exact origin, public export and declaration kind for all 36 required public heads: 23 theorems, ten definitions and three record/inductive types.

The new files preserve the original interfaces and stronger results. No axiom or sorry is introduced. They prove conditional algebraic/native-endpoint implications; they do not supply a `RetractedFiniteCountWitness` for an arbitrary graph, a new full Floer package, a local disc compactification, or the open continuation homotopies. Compiler success will establish elaboration and the stated axiom dependency, not those omitted constructions.

The recommended reduced proof target is: actual selected finite ordinary counts; one local self-ended boundary identity and the existing finite symmetry/product transfer; the actual selected incoming cross identity; and the four concrete counted retract directions at each edge. This is materially smaller than all-stage Floer cohomology invariance with ordinary disc compactifications, and it keeps the original geometric objects throughout.
