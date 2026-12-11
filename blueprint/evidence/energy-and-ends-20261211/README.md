# A diagonal count, the energy defect and a finite cut

This revision starts at `795f192cdcfa3f100692009a84bef56660ba3236`. It changes the mathematical argument. No Lean declaration has been promoted. The graph theorem remains open.

| Inventory | Previous | Revised |
|---|---:|---:|
| Formalized | 609 | 608 |
| Open | 76 | 69 |
| Conditional | 3 | 3 |
| Total | 688 | 680 |
| Direct dependencies | 1,739 | 1,689 |

The integration parent [b22d2edfc](https://github.com/gexahedron/unit-vector-flows-lean/commit/b22d2edfca437fb15a109d1106fc2392eaee30d6) merged the fixed-comparison class-conservation proofs from [PR #292](https://github.com/gexahedron/unit-vector-flows-lean/pull/292). It preserved the same 76-Open blueprint pending separate review. The table counts blueprint records. The seven-action decrease includes that one independently formalized result, so the net decrease is six if it is credited first. The [scope review](../continuation-class-b88d/independent-final-level-class-action-scope-review.md), Lean sources and compiler evidence remain available.

The [migration record](migration.json) gives the individual changes. The [archive](../../atomic/history/energy-and-ends-20261211.json) contains the original contracts, supports, sources, decisions and mathematical references. The removed Formalized node extracted physical continuation bubbles. Its Lean proofs are preserved.

## Accounting for open work

| Change | Change in Open |
|---|---:|
| Discard three unrestricted limiting-class decompositions, three negative bubble-remainder calculations and the compact homotopy rescaling problem | −7 |
| New fixed-comparison correction limit and a shared tightness lemma | +2 |
| Replace two parameter energy equalities with their respective scalar correction limits | 0 |
| Deduce the fixed index-one two-level convergence, compact chord matching and compact index −1 finiteness | −3 |
| Replace three compactification constructions by three separate end-separation statements | 0 |
| New weighted cut lemma, with the old moving boundary-weight assembly obtained by evaluation and distributivity | 0 |
| New transport of the two cross-circle sums by reversal | +1 |
| Restrict the local calculation to one diagonal and weaken the two disc tests | 0 |

All new statements are Open. In particular the elementary proof of a new general lemma in this note does not count as a Lean proof. The old one-way compact comparisons, the two moving nonlinear estimates, the compact estimates, the four identities and the outgoing physical identification still have to be supplied for their original choices. A net change in node count measures only part of the saving.

## One diagonal in place of sixteen entries

Use exactly the height datum of the four chords. In the paper's notation the swap $P$ changes the sign subscript. The antipode $\rho$ exchanges $M$ and $m$ on each circle. A row is an output. After the same-circle cancellation and the parity restriction, the only possible arrows are
$M_+\to M_-$, $M_-\to M_+$, $m_+\to m_-$ and $m_-\to m_+$, with respective coefficients $s_2,s_4,s_1,s_3$.

1. For the single pair $x=y=M_+=C_+(0)$ count all intermediate paths and both complete marked disc fibres. The potential calculation gives $s_2s_4=0$. No count of a one-dimensional space with other outer ends is used.
2. The swap gives $s_4=b\,\sigma(s_2)$ with $b$ a unit. Thus $s_2=s_4=0$.
3. Reversal sends $u:x\to y$ to $\rho u(-s,t):\rho y\to\rho x$. The order matters. Hence $s_3=c s_2$ and $s_1=d s_4$ for units $c,d$. This covers the other two coefficients.

To recover the previous full-square premise even **before** using step 2, the support makes $D^2$ diagonal. On each swap pair both diagonal entries are the same product. The second product is $cd\,s_2s_4=0$ by reversal. This is a noncircular way to apply the existing full-matrix theorem.

The remaining transport in step 3 is explicit in the graph. Use [the arbitrary-end reversal equivalence](../../../JainFirst/Native/StripReversalIsolated.lean) and [the signed class identity](../../../JainFirst/Native/StripReversalClass.lean). If the source is empty so is the target. Otherwise fix any one orbit, apply `nativeModuli_boundary_eq` and [the antipodal ratio on a fixed boundary](../../../JainFirst/Pairwise/NativeVertexAntipodalCharacter.lean), then reindex by the equivalence and pull the common unit out of the sum. The paired-end involution theorem alone covers only $y=\rho x$. [NativeHeightFiniteVertex](../../../JainFirst/Pairwise/NativeHeightFiniteVertex.lean) gives support, chord labels and the semilinear swap. [OneDiagonalVertexCancellation](../../../JainFirst/Pairwise/OneDiagonalVertexCancellation.lean) gives the abstract scalar implication. No separate unverified native diagonal module is credited.

## Two weaker disc estimates

Fix the same weighted tube $W$, marked representatives at $M_+$ on both boundaries and attaching points, then one physical normalization. Let $K$ be its kernel and $Q$ the included inverse of $D|_K$. Here $D$ is the centre derivative of the full equation $F$, and $N=F-F(0)-D$ denotes its nonlinear remainder. Use one fixed positive source-ball remainder constant $L$. Put $a=\|QF(0)\|$.

* **D1** asks for a bounded slice inverse with $4L\|Q\|a\le 1/2$ at each sufficiently small scale. Since $a^2\le a\|Q\|\|F(0)\|$, the radius $2a$ tends to zero. On this ball $-QF(0)-QN$ maps the ball to itself and is $1/2$-Lipschitz. If $a=0$ the ball is a singleton. Continuity at positive scale follows by iterating from zero in the local identifications, using the existing block inverse argument and the geometric error bound $2^{1-n}a$.
* **D2** asks only for $\|Q_m N_m(y_m)\|\le\|y_m\|/2$ at the approaching normalized zeros. Since the state is in the very same kernel, $y_m=-Q_mF_m(0)-Q_m N_m(y_m)$ implies $\|y_m\|\le2a_m$. This proves membership in the original shrinking ball. Uniqueness and the selected scales tending to zero give coverage of every prescribed tail.

The previous bounds imply these tests by $\|F(0)\|\le A\sqrt\varepsilon$ and $\|N(y)\|\le2K_0\|Vy\|_\infty\|y\|$. The converse need not hold for such estimates. For instance take Euclidean spaces, $\varepsilon\to0$, $Q=\operatorname{diag}(1,\varepsilon^{-1/2})$, $F(0)=(c\sqrt\varepsilon,0)$ and $N=0$. Take $V$ to be the identity and $0<c\le 1/(8L)$. D1 and D2 hold, whereas $\|Q\|^2\sqrt\varepsilon$ diverges and $\|Q\|\|Vy\|=c$ at the zero. This illustrates strict weakening of the abstract tests. It provides no inverse for the geometric problem.

Normalization, the gauges for approaching strips, D1, D2 and their geometric coverage application remain distinct. The single interior evaluation suggested in the manuscript is tentative. It needs operator-norm continuity at positive scale, and its compatibility with the actual weighted inverse is unresolved.

## Low-index compactness without identifying a bubble

Keep the same positive weight and exact endpoint data. Use the fixed comparison problems $K$, the moving based homotopy and each of the three compact based homotopies. Keep the chosen member and relative parameter throughout each extraction. A level may have finitely many places of positive concentration. Keep an autonomous centre with a stationary limiting map if it carries such a place. Its uniform cost is measured on the source sequence. Do not remove it by an index argument at this stage.

### Completing and matching the levels

Completion uses the existing finite-puncture removal and full-chord limit theorems under their stated conditions. For the moving homotopy the [previous same-sequence matching proof](../proof-reduction-20261211-b3c/agents/homotopy-compactness/report.md) applies also to stationary maps. For compact homotopies, consider any purported sequence of bad slices escaping every component centre and transition. Each compact window in that frame is covered by finitely many radius-two windows. By exhaustion at every tolerance its energy tends to zero. There are three cases after passage to a subsequence of bad slices.

* At finite neck any escaping shift is exterior. At infinite neck each exterior window eventually has the exact base coefficients and labels.
* In the middle at infinite neck, unbounded shifts going to either infinity eventually miss $[0,1]$ on every fixed recentered compact. The equation there is exactly that of the intermediate datum. These two cases use [exact endpoint passage](../../../JainFirst/Unconditional/ContinuationEndWindowPassage/SelectedTargets.lean).
* For bounded middle shifts take a convergent subsequence of shifts. Work first on the unshifted middle with the existing compact parameter equation-passage obligation. The limit is the intermediate equation by [the compact middle jet formulas](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactJets.lean). Use convergence on a fixed slightly larger compact set before shifting by the converging offsets. This uses no exact equality of the middle Hamiltonians at finite neck.

In each case there can be no positive concentration on such windows. The limit has zero energy and is a stationary full chord. This contradicts the bad-slice condition. The slice path through a gap is continuous and lies in the union of disjoint small neighbourhoods of a finite chord set. It stays in one of them by [the separated-path lemma](../../../JainFirst/Unconditional/ContinuationChordMatching/Generic.lean). Identify the labels at finite cuts from local convergence of the original levels and at the two unbounded ends from the individual maps' prescribed limits. This proves matching on the original extraction. The auxiliary bad-slice subsequence does not reselect its maps. Formalization still needs the dependent parameter substitutions and finite-gap indexing.

### Area comparison and tightness

For a source $u_n$ of fixed state index $k$ and this matched finite chain $v_j$, set $q=k-\sum i_j$. Each $i_j$ is a state index with the geometric parameter fixed. Compare two representatives with the same exterior paths. Internal caps cancel using identical paths, trivializations and boundary labels. At a moving boundary take the common genuine reference graph and its planar collar, including the clock-one intermediate levels. The open chain-index comparisons are indispensable. They give a numerical Maslov index of a closed difference. They need no assertion that the difference is zero in integral homology.

The fixed labelled area is $\pi q$. To see evenness, cap each labelled loop in the simply connected ambient space. The resulting disc indices are even by the vertex/stage calibrations and the even trace image. Sphere contributions are twice the Chern numbers. The [collared comparison](../../../JainFirst/Unconditional/ContinuationCollaredMaslov/ClosedDifference.lean) is used for the genuine Lagrangian graph. The enlarged coefficient label $\mathbb C\times P'$ is unsuitable for this area calculation.

| Problem | Source index | Lower bound on sum of distinguished indices |
|---|---:|---:|
| Fixed continuation | 0 or 1 | 0 |
| Positive finite homotopy parameter | −1 or 0 | −1 |
| Parameter zero | −1 or 0 | 0 |
| Infinite neck | −1 or 0 | 0 |

Other nonstationary levels have index at least one by regularity and translation. A stationary autonomous level has index zero. Consequently $q\le1$, so $q\le0$. This sign argument works before any neck-energy equality.

Let $B=E-A$ with $A$ including the collar. The **three separate** scalar limit statements concern $B$, including the chosen endpoint Hamiltonians. Hamiltonian endpoint differences telescope. In the manuscript convention the contribution of the collar to $B$ is

$$
-[\rho F(x)]_{-\infty}^{+\infty}+\int\rho'(s)F(x(s))\,ds,\qquad F'=\sigma_1-\sigma_0.
$$

A constant clock one still has its endpoint difference. Telescope that term as well. If the starting profile is exchanged, use the affine clock with exchanged endpoints in this formula. At bounded neck use dominated convergence separately for the two-dimensional curvature term and the one-dimensional boundary integral, ignoring the finite exceptional sets in their own measures. For a moving infinite neck translate the two compact windows back separately. The perturbing parameters converge to the selected members and the two derivatives of the cutoff enter with opposite signs. For compact comparisons the additional bounded middle perturbation has absolute integrated curvature $O(\alpha(T))=o(1)$. These facts use the actual [compact](../../../JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean) and [moving](../../../JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean) families. A uniform bound alone is insufficient.

Thus $E(u_n)=\sum E(v_j)+\pi q+o(1)$. Given $\epsilon>0$, choose compact subsets avoiding the punctures which capture all but $\epsilon/3$ of the sum of level energies. Translates are eventually disjoint. Convergence of the integrals on those subsets and $q\le0$ give less than $\epsilon$ of source energy outside them. This is the single tightness conclusion. Nonnegativity also forces $q=0$ by letting $\epsilon$ decrease to zero. A genuine concentration point would have a neighbourhood disjoint from all these compacts with mass bounded below, which contradicts tightness. This proves the claimed absence of concentration even for a stationary limit around a previously suspect point.

In particular, at fixed index one and exactly one end breaking the two indices must be zero and one, the exceptional sets are empty, and energy convergence is the scalar formula with $q=0$. This gives the former two-level convergence statement directly. At index −1 for a compact homotopy there is exactly one level at positive finite parameter. The separated-chord argument on both exterior tails plus convergence on a compact rectangle gives convergence in the original parameter and uniform-map topology. The local zero chart has invertible joint derivative there. An injective sequence would have an eventually constant subsequence. This proves finiteness with the existing compact regularity and chart assumptions. No assumptions on convergence of source classes enter either deduction.

The vertex problem at index two really can have $q=2$. Its marked discs and their gluing have not been removed. The same restriction applies to any unrelated higher-index compactness problem.

## Count the ends inside the original one-manifold

Use the unbroken solution space. For a homotopy take positive finite parameter only. The zero-parameter regular solution has a unique local graph over the parameter by the implicit-function theorem, so it supplies an escaping curve at the lower end. A composition escapes by its parameter. At a breaking, a sequence in a compact subset of the unbroken space would have a uniformly convergent subsequence on the compactified strip. An escaping translated window would then see a stationary path, contradicting the nonstationary component.

The three end-separation obligations remain explicit. If two corrected curves meet arbitrarily late, compare parameters and then the central maps or the two canonically translated maps. For a breaking, an escaping window on the wrong side, or at unbounded distance from the prescribed centre on the correct side, sees a stationary path by the splice and uniform smallness of the correction. A converging subsequence of bounded offset differences identifies the two autonomous maps up to translation. This uses no convergence of arbitrary integral classes. For the vertex quotient use the original uniqueness of marked limits and both boundary labels.

For each end use [the exact cofinal ray](../../../JainFirst/Topology/ProperRay.lean). Remove disjoint open late tails, keeping one point at each cut. The remaining set is closed in the original space and sequentially compact by extraction and one-way coverage of each prescribed tail. Second countability yields compactness. Properness makes the closed tails closed. The positive ray is an open embedding, hence a neighbourhood of a cut in the remainder is a half-interval. Other points have interval charts. Apply [compact weighted boundary parity](../../../JainFirst/Pairwise/NativeCylindricalWeightBoundaryParity.lean) at the cut points with the discrete topology on coefficients. The new general cut lemma is still Open.

Use [local constancy by the two homotopies](../proof-reduction-920f/homotopy-weight-review.md) on the unbroken parameter space. For compact boundaries the radial homotopy alone suffices. The three gluing class-addition actions still concern the actual recovered strips. Their evaluation with the original character assigns product weights to all broken ends. For a moving homotopy the identity count gives the Kronecker term. Summing the pair weights over each intermediate chord gives the product of the two corresponding finite sums by distributivity. In row-output convention this is precisely the coefficient of $pi$, $dh$ or $hd$ according to the ordered pair. This removes the separate moving boundary-weight assembly. The actual operator identity on the specified module remains Open. The same finite cut argument applies separately to the compact identities and fixed comparisons.

## Terminology and reading checks

* [Houdrouge, Miraftab and Morin](https://arxiv.org/pdf/2602.21526) use the sphere dimension in $S^d$-flow. The introduction spells out the vector dimension, orientation convention and conservation equation.
* [Biran and Cornea, Lemma 4.4.1 and Remark 4.4.2](https://arxiv.org/pdf/1109.4984#page=22) guide the terminology for test curves, positive and negative ends, and the triangular operator. Their argument supplies the model for the comparison. The particular weighted maps and based homotopies are still hypotheses here.
* [Ivan Smith, §2](https://arxiv.org/pdf/1401.0269#page=13) and [Jack Smith, §1.1](https://arxiv.org/pdf/1703.05343) motivate the terminology for monotonicity, the Maslov index and symmetry. The manuscript defines the relative homology character and the scalar disc potential explicitly. The ordered triangle in a product of spheres is kept distinct from unordered configurations in projective space.
* The manuscript keeps the author block, citation mechanism and numbering. The abstract states the conditional nature of the graph result without project vocabulary. The intersection statement, vertex calculation, edge implication and algebraic-coordinate consequence carry their hypotheses. No publication or Lean acceptance is implied.
