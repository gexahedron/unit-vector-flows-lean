# Independent review: a graph proof using strip-count operators

**Status:** mathematically viable reduction with precise analytic conditions; not an accepted replacement for the complete current paper or blueprint. Reviewed 9 December 2026 against v2 source at `3367d65f2473ad7ed8255f26ec801dfd400715b0`, the existing `TwoBlockAcyclicity.lean` and `EdgeReplacement.lean`, and the additive `RawStripExactness.lean` visible during this review. The latter was being developed by the mathematics reviewer. No shared source or manuscript was edited here.

## Verdict

The proposed reduction is algebraically correct and has a credible geometric interpretation. The main intersection argument can use the condition

\[
 \ker d\subseteq\operatorname{im}d                         \tag{P}
\]

for each finite strip-count operator. It does not need `d²=0` for every ordinary graph stage. A triangular count operator needs only its off-diagonal identity; continuation needs intertwining maps and the appropriate homotopy identity. Those identities can be proved by compactifying moduli spaces in which index restrictions exclude bubbles.

This can remove **graph-wide ordinary diagonal-square and disc-face gluing obligations** from the main theorem. It does **not** eliminate the local vertex square-zero argument, all compactness, ordinary broken-strip gluing, continuation gluing, homotopy gluing, energy/index conservation, or the construction of the edge cobordism and its coefficient characters. A dependency audit must distinguish those families rather than describe the reduction as “no disc gluing” or “no Floer compactification.”

The current stronger statement `HFχ(LV,LE)≠0` should not be carried over as if the reduced route alone constructed that cohomology. The direct result is intersection, including Hamiltonian nondisplaceability if the raw comparison identities are retained for the required Hamiltonian images. A cohomological strengthening may remain separately, conditional on or proved using the ordinary square-zero theory.

## 1. The algebra, checked independently

Let `U,W` be modules and let

\[
 D(u,w)=(d_Uu+a w,d_Ww),\qquad d_Ua+a d_W=0.             \tag{1}
\]

No square-zero assumption is made. The following proofs work over any coefficient ring; the characteristic-two version drops the displayed minus signs where appropriate.

### From the total and upper spaces to the lower space

Assume (P) for `D` and `d_U`. If `d_Ww=0`, then (1) gives `d_U(a w)=0`. Choose `u` with `d_Uu=a w`. The vector `(-u,w)` is killed by `D`; a primitive for it has second component a primitive for `w`. Thus (P) holds for `d_W`.

### From the total and lower spaces to the upper space

Assume (P) for `D` and `d_W`. If `d_Uu=0`, choose `(p,q)` with `D(p,q)=(u,0)`. Then `d_Wq=0`, so choose `z` with `d_Wz=q`. Equation (1) gives `d_U(a z)=-a q`; therefore

\[
 d_U(p-a z)=d_Up+a q=u.
\]

Thus (P) holds for `d_U`. This proves that either planar ordering of the sphere and torus blocks is admissible.

### From the two diagonal spaces to the total space

If `D(u,w)=0`, choose `z` with `d_Wz=w`. Then

\[
 d_U(u-a z)=d_Uu+a w=0.
\]

Choose `p` with `d_Up=u-a z`. The pair `(p,z)` is a primitive for `(u,w)`. This direction is not essential for the graph induction, but establishes the full two-of-three property for (P).

### Comparison transport

Let `d` act on `C` and `D` on `E`. Suppose maps `i:C→E`, `p:E→C`, and `h:C→C` satisfy

\[
 Di=i d,\qquad d p=pD,\qquad
 \mathrm{id}_C=p i+d h+h d.                            \tag{2}
\]

If (P) holds for `D`, it holds for `d`. Indeed, for `d x=0` choose `y` with `D y=i x`. Then

\[
 d(p y+h x)=p i x+d h x=x.
\]

This is exactly the existing `ChainRetract.acyclic` proof; its structure contains no square-zero field. An inverse comparison gives the reverse implication, but the graph endpoint needs only the indicated directions.

### A warning about the name `Acyclic`

The existing Lean definition `TwoBlockAcyclicity.Acyclic d` is exactly (P), with square-zero supplied separately elsewhere. Reusing the code name is harmless if its definition is stated. In the revised paper it must not be used to call an arbitrary strip-count operator an “acyclic complex.” If `d²` is not known to vanish, `im d` need not lie in `ker d`, so the usual homology quotient is not yet defined.

## 2. Analytic scrutiny

### Finite counts do not need the diagonal square identity

For ordinary rigid strips, the original same-end index-area relation fixes the energy at index one. Bounded-energy compactness, regularity of all relevant principal strip levels, and index additivity exclude nonconstant disc or sphere bubbles. A disc costs at least two index units, whereas the source index is one; a nonstationary principal strip has positive index, and a stationary one has index zero. Thus the zero-dimensional translation quotient is compact and finite. This argument needs compactness and index conservation, but not a gluing theorem for disc faces of an index-two space.

The same distinction applies to continuation counts. Fixed-parameter index-zero counts and parameterized index-minus-one homotopy counts are finite once the stated energy, compactness and regularity inputs hold. They are defined as finite matrices before any ordinary `d²` assertion.

### The cross-block boundary relation excludes all bubbles

The v2 cobordism proof already contains the relevant argument. A cross-block ordinary strip has its exterior generators in different planar end fibres. Every matched principal chain therefore contains a nonstationary level. By regularity its total principal index is at least one. If a bubble occurs in a source of index two, the energy/index comparison leaves total principal index at most zero. This contradiction excludes both disc and sphere bubbles.

Consequently its one-dimensional compactification has only broken-strip boundary points, giving `d_Ua+a d_W=0`. This is not a request for the full compactification of all ordinary index-two moduli spaces: same-fibre diagonal moduli spaces, where a stationary strip with a Maslov-two disc can occur, are not used in (1).

What remains required is a compact one-dimensional space with the **actual complete broken boundary**, including gluing, coverage and weights. Bubble exclusion alone does not produce that boundary theorem.

### Comparison identities also have no bubble boundary

The chain-map/intertwining identity uses continuation strips of Fredholm index one. Removing a Maslov-two bubble would leave an index-minus-one principal continuation component. Generic regularity excludes it. The one-parameter homotopy identity uses Fredholm-index-zero strips, with total expected dimension one. Removing a Maslov-two disc leaves expected dimension `−2+1=−1`. Sphere bubbles have still larger index cost.

These inequalities explain why (2) can be constructed without proving the square of every endpoint count operator. They do not dispense with the original analytic work:

- the selected endpoints and their full chord paths must stay fixed;
- compact target confinement and energy bounds must hold uniformly as the neck grows;
- the one-parameter moduli must be regular relative to their prescribed boundary families;
- the limits at large neck must be the same selected comparisons;
- compactification and gluing must identify all broken ends;
- the finite-end identity contribution and its coefficient normalization must be established;
- the common labelled weights must multiply under every relevant gluing.

The needed homotopy identity should be derived directly from those counts. Merely invoking “Hamiltonian invariance of Floer cohomology” would silently reintroduce the square-zero theory this route is intended to bypass.

### Same operators at every interface

The triangular diagonal blocks, ordinary stage operators, local-to-base product operator and comparison endpoint operators must agree on the same retained data, or be related by explicit intertwining and homotopy identities. A change of compatible coefficient evaluation gives a diagonal conjugacy and preserves (P); a different regular Floer datum requires the actual comparison identities. One must not replace operators between successive edge steps solely because their informal names agree.

### Fixed boundary structures

The smaller route no longer needs point-constrained Maslov-two disc counts at every ordinary stage. In principle one could therefore relax the fixed round boundary structures away from the local vertex problem and use simpler generic transversality data. This is a separate, optional simplification, not a prerequisite for the present reduction. The safe implementation reuses the already selected data and does not rewrite the extensive retained-family infrastructure.

## 3. What the main theorem may now state

A sound replacement for the current intersection theorem is:

```tex
\begin{theorem}\label{thm:intersection}
Let $G$ be a nonempty loopless bridgeless cubic graph, and let
$L_V,L_E\subset(S^2)^{\mathcal H}$ be its vertex and edge
constraint Lagrangians. Then
\[
 L_V\cap\phi(L_E)\ne\varnothing
\]
for every Hamiltonian diffeomorphism $\phi$ of the ambient product.
\end{theorem}
```

This theorem is justified by the reduced route **only if** the raw comparison identities in (2) cover Hamiltonian transport by `φ`. If only the original pair is constructed, state `L_V∩L_E≠∅` first and leave the Hamiltonian extension as a separate theorem with its necessary comparison input.

The phrase “the resulting Floer cohomology is nonzero” should then be removed from the abstract and global proof narrative, or moved to an explicitly separate strengthening. One may say that finite strip counts force the constraint Lagrangians to intersect. The local four-generator complex remains a genuine Floer complex because its square-zero identity is still proved.

The original strong cohomology conclusion could be recovered after proving square-zero for the chosen final pair, or by citing an independently available complete weighted Floer theory. Either step adds input beyond the raw endpoint and must not be included in the claimed workload saving.

## 4. Exact replacement proof architecture

The following blocks are a coherent proposal, not edits to the current manuscript.

### General finite counts

Replace the general field-valued complex setup with a count-first setup:

```tex
For regular data on a pair $(P,Q)$, let $C(P,Q)$ be the finite
free $K$-module on its nondegenerate Hamiltonian chords. Counting
rigid strips with the weights fixed above defines a linear operator
\[
 d_{P,Q}:C(P,Q)\longrightarrow C(P,Q).
\]
The finiteness proof uses the fixed-index energy identity and
compactness of index-one strips. We will not require the square
of this operator to vanish at every graph stage.

For a linear operator $d:C\to C$, consider the condition
\begin{equation}\label{eq:primitive-condition}
 \ker d\subseteq\operatorname{im}d.
\end{equation}
It says that every vector killed by $d$ has a primitive under $d$.
For a square-zero operator this is ordinary vanishing of homology.
For the zero operator on a nonzero vector space, the condition fails.
```

Preserve the relative index, finite energy, compactness and weights paragraphs. Move the general curved-square/Floer-cohomology discussion out of the main dependency chain, retaining the local square-zero statement needed for the vertex.

### Comparison proposition

```tex
\begin{proposition}[Comparison of strip counts]
For any two regular data joined by one of the fixed-boundary or
moving-boundary comparisons used below, the associated strip-count
operators satisfy \eqref{eq:primitive-condition} simultaneously.
\end{proposition}

\begin{proof}
The index-zero continuation counts give maps $i,p$ intertwining
the two operators. The one-parameter counts give a map $h$ with
\[
 \mathrm{id}=p i+d h+h d.
\]
The relevant compactified moduli spaces have no bubble boundary:
a Maslov-two bubble leaves negative expected dimension in both
the intertwining and homotopy identities. The uniform energy
bounds and the complete breaking and gluing description therefore
give these identities over $K$ with the selected weights.
If $d x=0$ and $i x=D y$, the displayed identity gives
$x=d(p y+h x)$. The reverse comparison gives the converse.
\end{proof}
```

The short proof is acceptable only after explicitly supplying or citing the precise selected-family energy, compactness, boundary and gluing results. It must not be used as a substitute for missing constructions.

### Cobordism proposition

Replace the cohomological two-of-three statement with the required operator implication:

```tex
\begin{proposition}[Replacing one edge factor]
Let $s$ and $t$ be the strip-count operators for the sphere and
torus ends of the edge cobordism, with the unchanged factors and
compatible weights. If $\ker s\subseteq\operatorname{im}s$, then
$\ker t\subseteq\operatorname{im}t$.
\end{proposition}
```

Its proof retains the planar confinement and diagonal-identification arguments, obtains the triangular count operator, proves only the off-diagonal relation by the bubble-free cross-block compactification, transports (P) from the other sphere end using (2), and applies the algebra in §1. It does not assert `D²=0`, a short exact sequence of complexes, or a long exact cohomology sequence.

### Local vertex and products

Keep the local four-generator proof, including the local curved-square identity and the vanishing potentials of the triangle and equators. Apply the universal coefficient specialization if independently accepted. The conclusion needed by the graph proof is the literal equation `d_v=0` and the nonempty four-element generator set.

The product decomposition of rigid strips gives a literal zero product operator, up to the already controlled unit factors on fixed-end counts. Therefore its generator space is nonzero and (P) fails. This needs only the local differential computations and the actual product-strip comparison, not a global index-two disc-boundary theorem at the all-equator stage.

### Global proof

```tex
For each edge stage $Y_k$, let $d_k$ be the selected strip-count
operator. At the all-equator stage, the local vertex calculation
and the product formula give $d_0=0$ on a nonzero vector space.
Thus \eqref{eq:primitive-condition} fails for $d_0$.

The edge-cobordism comparison shows that if
\eqref{eq:primitive-condition} holds for $d_{k+1}$, it holds for
$d_k$. Descending induction therefore shows that it cannot hold
for $d_m$, where $Y_m=L_E$.

Suppose that $L_V\cap\phi(L_E)=\varnothing$ for some Hamiltonian
$\phi$. For this disjoint compact pair the unperturbed generator
space is zero, so \eqref{eq:primitive-condition} holds. Hamiltonian
transport and the comparison identities transfer it to $d_m$,
contradicting the preceding paragraph. Hence
$L_V\cap\phi(L_E)\ne\varnothing$.
```

If the selected terminal datum is perturbed, the last paragraph requires the raw comparison with the empty unperturbed datum. Alternatively choose a sufficiently small perturbation preserving disjointness and use the same comparison framework. “The unperturbed pair is empty” does not by itself imply an arbitrary previously chosen Hamiltonian-chord space is empty.

### Consequences

The `S²`-flow theorem follows from the same Lagrangian encoding. Prescribed proper rotations follow from the Hamiltonian-image intersection conclusion; no cohomology language is needed. The real-algebraic-coordinate corollary depends only on existence and the polynomial equations, so its proof remains unchanged. The constructible-coordinate conjecture and its 4-flow special case are also unaffected.

## 5. Terminology for the reduced paper

| Object or statement | Use | Avoid until square-zero is proved |
|---|---|---|
| Finite free module on chords | chord module, generator module | chain complex |
| Raw finite count `d` | strip-count operator | differential |
| `ker d⊆im d` | write the condition; every killed vector has a primitive | acyclic complex, vanishing Floer homology |
| `Di=id` | intertwining identity or comparison map | chain map without clarification |
| `id=pi+dh+hd` | homotopy identity | an induced cohomology isomorphism |
| Triangular block formula | upper triangular strip-count operator | mapping cone complex |
| Final conclusion | intersection / Hamiltonian nondisplaceability | `HF≠0` without the extra theory |

It is possible to define `ker d/(ker d∩im d)` for every operator and formulate an invariant that way. That would be mathematically legitimate but adds terminology and formal overhead. The single displayed inclusion is simpler and sufficient for this proof.

## 6. Required audit before pruning

The new endpoint's lack of a `square_zero` field is necessary but not sufficient evidence for a dependency reduction. Check the actual producers of the continuation maps, homotopies, cross-block boundary identity and product comparison. If a producer imports a large theory but its proof only uses low-index finiteness and breaking, dependency extraction may be enough. If its theorem contract or construction assumes an accepted all-stage Floer package with diagonal square-zero built in, an actual weaker producer must be proved.

The local vertex still needs a genuine index-two square-zero identity. If the present source obtains it by instantiating a theorem requiring the entire all-stage compactification package, merely renaming that application will not remove those inputs. A local-specific theorem must retain every analytic ingredient needed at the local pair while discarding the other graph stages.

Consequently the defensible publication at this stage is: **a proved algebraic endpoint reduction and a mathematically reviewed smaller analytic target**. Full blueprint pruning should follow only when those actual geometric producers have been attached without the removed premises, with the original selected witnesses preserved.
