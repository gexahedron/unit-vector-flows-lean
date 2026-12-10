> **Historical first-pass review, superseded in part by round 2.** The universal-coefficient / fixed F₂(t) route is not adopted. The selected route retains the already-formalized generic field and its incident involutions. References to full stage homology, chain complexes, or a full square identity are replaced where specified in [round2-report.md](round2-report.md). The external-source and mathematical investigations below are preserved as research history, not current acceptance or workload claims.

# A smaller proof route for the v2 manuscript

This revision replaces the all-stage Floer-cohomology argument by a finite strip-count argument. Its main saving is geometric: ordinary index-two compactifications with minimal-disc boundary are needed only for one diagonal coefficient of the selected local four-generator model. The graph stages still need their actual rigid-strip counts, and the comparison still needs genuine continuation maps and one-sided counted homotopies.

This is a proof reduction, not a construction of those remaining moduli spaces. The new Lean endpoint has an explicit native-count construction hypothesis. Compiler and independent acceptance evidence are recorded separately; the source review alone does not establish a fresh Lean pass.

## 1. The graph argument needs a weaker property

For a linear operator on a module, write

\[
E(d):\qquad \ker d\subseteq\operatorname{im}d.
\]

No assertion that \(d^2=0\) is part of this condition. The original source definition `TwoBlockAcyclicity.Acyclic` already meant exactly this implication, although its name suggested the usual chain-complex setting. The revised manuscript states the inclusion directly and calls the geometric maps **strip-count operators**.

Let

\[
C(u,w)=(d_Uu+aw,d_Ww),\qquad d_Ua+ad_W=0.
\]

Then \(E(C)\) and \(E(d_U)\) imply \(E(d_W)\). Indeed, if \(d_Ww=0\), the cross identity makes \(aw\) a \(d_U\)-kernel vector. Choose \(u\) with \(d_Uu=aw\); then \((-u,w)\) belongs to the kernel of \(C\). A primitive under \(C\) projects to a primitive of \(w\). The reverse block orientation has a similarly short argument: after finding a total primitive, correct its upper component using a lower primitive and the same cross identity.

The comparison only needs operators \(i,p,h\) satisfying

\[
Di=id,\qquad dp=pD,\qquad \operatorname{id}=pi+dh+hd.
\]

For \(dx=0\), choose \(y\) with \(Dy=ix\). Then \(d(py+hx)=x\). Thus \(E(D)\) implies \(E(d)\), without either square-zero identity. Two intertwining maps without the last identity do not establish this implication.

At the initial graph stage the actual count operator is zero on a nonzero vector space, so \(E\) fails. At a disjoint terminal pair the complete chord carrier is empty, so \(E\) holds. The edge comparisons propagate \(E\) backwards. This contradiction proves the required intersection. The same compact comparison with a Hamiltonian image preserves the stronger geometric nondisplaceability statement and hence the prescribed-rotation consequence.

The additive Lean files keep the original `StageCounts`, its full native chord and isolated-strip carriers, integer exponents and finite weight sums. `RawFiniteCountWitness` drops only the former all-stage `square` field. The older interface embeds into it by forgetting that field; supplying the squares recovers the older interface.

## 2. Keep the independently selected endpoint data

The native triangular operator is built over selected auxiliary end data, denoted Q in the existing analytic construction. The ordinary graph counts use the coherently selected P family. A homotopy comparison between P and Q does not automatically make the Q triangle a strict triangle on P.

`RetractedEdgeComparison` therefore retains the auxiliary incoming sphere operator \(U\), incoming torus operator \(W\), outgoing operator \(O\), and their actual triangular operator \(C\). It asks for four concrete one-sided retracts, with the directions

\[
E(S)\Rightarrow E(U),\quad
E(S)\Rightarrow E(O),\quad
E(O)\Rightarrow E(C),\quad
E(W)\Rightarrow E(T).
\]

The triangular implication supplies the middle step from \(E(C),E(U)\) to \(E(W)\). Both triangular orders are included. These certificates contain explicit linear maps and homotopy identities; they do not merely assume the desired implication.

Their generic auxiliary operators still have to be instantiated by the original selected native matrices and counted continuation maps. The source already has compact round-trip data and the corresponding section/curvature infrastructure, but data-level construction is not the counted-homotopy theorem. That remaining application is explicit in the paper and the review.

## 3. One local diagonal kills all four coefficients

After the established grading restrictions and same-circle reversal cancellation, the four-generator operator has the form

\[
DM_+=s_2M_-,\quad DM_-=s_4M_+,\qquad
Dm_+=s_1m_-,\quad Dm_-=s_3m_+.
\]

The only required diagonal identity is

\[
(D^2)_{M_+,M_+}=s_4s_2=0.
\]

The factor swap gives \(s_4=\beta\sigma(s_2)\), where \(\beta\) is an endpoint unit and \(\sigma\) is injective. Over a domain, the product identity forces \(s_2=s_4=0\). Antipodal reversal sends the maximum-to-maximum fibres to the opposite minimum-to-minimum fibres, giving

\[
s_3=c\,s_2,\qquad s_1=d\,s_4
\]

with the actual endpoint units retained. All four coefficients vanish.

The Lean theorem checks the original ordering \((M_+,m_+,M_-,m_-)\) and extracts exactly the matrix entry \((0,0)\). It assumes neither the full local square identity nor a second diagonal product. Attaching the scalar symmetry comparisons to the original native finite carriers remains a separate adapter; it is not concealed by this algebra lemma.

Geometrically, one compactified index-two fibre from \(M_+\) to itself suffices. Its boundary consists of two rigid strips or one Maslov-two disc on a stationary chord. This local boundary theorem still needs actual extraction, a complete boundary identification and valid gluing. The reduction does not eliminate the local disc collar.

## 4. Local universal coefficients and one global variable

Use the integral domain

\[
R=\mathbb F_2[a,b,1/(ab(a+b))],\qquad
\sigma(a)=a,\quad\sigma(b)=a+b.
\]

The denominator is fixed by the involution. The local calculation uses the unit triple \((a,b,a+b)\). Every nonzero conserved triple in a characteristic-two field is obtained by evaluating \(a\mapsto f_1\), \(b\mapsto f_2\). Since the matrix is a finite sum of unit monomials, evaluation carries the zero universal matrix to the required zero matrix. It does not involve Floer-homology base change.

The existing `UniversalTrineCoefficients` and `UniversalVertexCounts` already supply the localization, involution, universal property and finite-matrix specialization. To retain field-valued native APIs, work first in \(\operatorname{Frac}(R)\), reflect vanishing back to R by injectivity, and then specialize R. Do **not** assert a homomorphism from the full fraction field to an arbitrary target field: a specialization can kill a polynomial that the fraction field has inverted.

For the graph, choose one binary circulation for every edge, equal to one on that edge. Number the edges and encode these vectors by distinct powers of one indeterminate:

\[
f_e(t)=\sum_j c_j(e)t^j\in\mathbb F_2(t).
\]

The coefficient belonging to e proves nonvanishing. Additivity preserves the literal divergence equations, so the three incident values at a cubic vertex sum to zero. `RationalGraphCirculation` now attaches the existing polynomial encoding to the actual graph-theoretic circulation witnesses; `RationalRetractedFiniteEndpoint` uses this fixed field in the reduced graph implication.

No vertex permutation has to extend to an automorphism of the graph's final coefficient field. The generic-field implementations remain available for compatibility.

## 5. Symmetry preserves the index by operator conjugacy

The manuscript formerly recovered the index of a transformed rigid strip through isolation, local phase fixing, quotient topology and an implicit-function argument. For this symmetry calculation, direct conjugacy is shorter.

On the same exponentially weighted Sobolev spaces, the factor swap sends a section to its pushforward. Antipodal reversal sends \(\xi(s,t)\) to \(d\rho\,\xi(-s,t)\), with an additional minus sign on the target. Differentiating the actual transformed strip equation identifies the linearized operators. The round metric, full boundary traces, asymptotic chord paths and even weight \(e^{\delta|s|}\) are preserved. Consequently their kernels and cokernels are isomorphic.

This removes a long local detour from the manuscript. It does not delete the existing phase-slice and quotient machinery needed elsewhere for moduli topology and finiteness. The paper cites the precise symmetry argument in Khovanov–Seidel's Lemma 5.14 proof and displays the anti-symplectic reversal calculation separately.

## 6. Which analytic work remains

| Application | Required count or boundary | Why the reduction is legitimate |
|---|---|---|
| Ordinary graph stages | Full rigid index-one fibres and their finite weights | These define the stage operators; they cannot be dropped. |
| Incoming cross block | Index-two strips between distinct exterior fibres | A bubble leaves nonpositive total principal index, while distinct ends force a nonstationary positive-index level. |
| Fixed continuation | Index-zero counts and index-one boundaries | A Maslov-two bubble in the boundary problem leaves a negative-index principal continuation component. |
| One-parameter homotopy | Fixed index minus one counts and fixed index zero boundaries | A bubble leaves expected dimension at most minus one after including the parameter. |
| Local vertex | One same-ended index-two boundary | A stationary remainder with a Maslov-two disc is possible and must be included. |

All exclusions still need actual bubble extraction, full class/energy accounting and the correct Fredholm-index attachment. Excluding a bubble does not remove those premises. All required broken-strip and composition collars also remain. Topological collars suffice for characteristic-two boundary parity; physical smoothness of each solution and genuine continuity, injectivity, local fullness and convergence of the collar remain necessary.

There is a concrete implementation obstruction in the existing source: a uniformly bounded right inverse cannot exist in the specified unsubtracted long-neck W norm on the existing ordinary disc face. Narrowing the graph proof does not repair that estimate, and the remaining local collar must use a valid norm and estimate. Polynomially growing inverse bounds combined with exponentially small residuals are a plausible alternative, but the obstruction theorem supplies no such upper bound. The manuscript does not prescribe that incompatible formal norm, so this is not by itself a refutation of its geometric gluing argument.

## 7. External libraries and conventions

The source-pinned reuse review inspects `t4v1/damian_formalizare`, `FormalCommons/symplectic-geometry`, `google-deepmind/formal-papers`, the target's TauCeti dependency, and the coefficient modules already in this repository. None of the inspected external theorems supplies the remaining original geometric count producer at a lower adapter cost.

The Audin–Damian chain-map and chain-homotopy conclusions take the crucial count identities as hypotheses. PaperLib contains genuine interior analytic estimates, but the inspected annulus and puncture results do not construct the required marked boundary-disc collar with its Hamiltonian perturbation, retained weights and native readback. Its Jain object is a conjecture proposition, not a proof. FormalCommons supplies useful foundations without a located matching pair-Floer/cobordism count package. The applicable compact one-manifold boundary parity theorem is already imported from TauCeti.

The prose now distinguishes the ordered equilateral-triangle Lagrangian in \((\mathbb{CP}^1)^3\) from the Chiang Lagrangian in \(\mathbb{CP}^3\), calls the edge cobordism three-ended, introduces relative homology weights and labelled cone classes explicitly, and reserves chain-complex/cohomology language for situations with the needed square-zero structure. The abstract and introduction state the actual smaller argument.

## 8. Blueprint accounting and acceptance

The baseline catalog contains 1,293 records, but the active target closure already contains only 791. Its 502 outside records were already excluded; their 41 Open entries are not new savings.

Removing the two aggregate all-stage-square dependency edges makes six records unreachable. The larger gain is a reduction in quantification: the ordinary index-two disc-boundary application is needed for the selected six-dimensional local model, and ultimately its one indicated diagonal, rather than at arbitrary graph stages. Existing proper-stage helper theorems retain their original statements. They cannot be relabelled as local theorems without a real adapter.

The migration proposal records exact dependency and contract changes separately from the active frozen graph. Retired manuscript references keep their original, immutable source rather than pointing to a new weaker theorem. No Open analytic construction becomes Formalized merely because the proof route uses weaker inputs.

The detailed source and acceptance reviews are `independent-contract-review.md`, `square-free-native-review.md`, and `raw-strip-count-architecture-review.md`. The external source inventory is `formal-reuse-review.md`; the extended mathematical analysis and rejected alternatives are `math-simplification-review.md`. The final validation ledger identifies the exact checked sources, command receipts, axiom audit and remaining failure, if any.
