> **Historical first-pass review, superseded in part by round 2.** The universal-coefficient / fixed F₂(t) route is not adopted. The selected route retains the already-formalized generic field and its incident involutions. References to full stage homology, chain complexes, or a full square identity are replaced where specified in [round2-report.md](round2-report.md). The external-source and mathematical investigations below are preserved as research history, not current acceptance or workload claims.

# V2 manuscript: exposition, terminology and literature review

**Reviewed source:** `gexahedron/unit-vector-flows-lean`, commit `3367d65f2473ad7ed8255f26ec801dfd400715b0`, full `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` (including bibliography). Review date: 9 December 2026. This note proposes edits; it does not claim that a shortened argument has been Lean-checked. No peer source or manuscript was edited by this reviewer.

## Principal conclusions

The manuscript already defines most of its special terminology. The main exposition problem is the mixing of the conceptual proof with very detailed analytic and coordinate constructions. The strongest immediate improvement is to state the proof through three ingredients: a four-generator local calculation, products, and the cobordism comparison. Definitions and technical arguments should appear precisely where those ingredients require them.

Two substantive reductions identified independently with the mathematics reviewer fit established presentation conventions:

1. Prove symmetry invariance of the Fredholm index by conjugating the linearized operators. The present isolated-orbit criterion and the subsequent phase-slice reconstruction are unnecessary for that purpose. This is the method used for a symplectic involution in the proof of Khovanov–Seidel, Lemma 5.14; the antipodal reversal needs its own explicit source reflection and target minus sign. The mathematical reviewer is supplying the full same-weight proof.
2. Prove the vertex count over the universal localization `F₂[a,b,a⁻¹,b⁻¹,(a+b)⁻¹]`, then specialize to each nonzero zero-sum triple. This removes the requirement for an automorphism of the final graph coefficient field. It also permits the graph circulation to be built over `F₂(t)` using distinct monomials. The proposed abstract and introduction below assume this reduction is adopted.

The long curve-trace construction can be moved to an appendix without affecting any proof obligation. This improves the paper's readability, but it is **not** a reduction of the Lean workload. Likewise, replacing a written compactification proof by a reference does not remove its formalization obligation unless a compatible theorem has actually been formalized.

## Proposed abstract

The following is self-contained and avoids introducing the detailed relative homology and Mayer–Vietoris calculations in the abstract. It keeps both stated consequences and describes the actual source of nonvanishing.

```tex
\begin{abstract}
\noindent\newthought{Abstract. }
We prove that every finite bridgeless graph admits an $S^2$-flow,
settling Jain's first unit-vector-flow conjecture. For a cubic graph,
the flow equations describe the intersection of two monotone
Lagrangian submanifolds in a product of two-spheres: products of
ordered equilateral triangles encode the vertex equations, and
antidiagonal spheres encode the edge equations. A nowhere-zero
circulation over $\mathbb F_2(t)$ determines compatible relative
homology weights. We compute the Floer differential between one
triangle factor and a product of equators using two commuting
involutions. The calculation is made over a universal coefficient
ring and then specialized to the graph weights. It gives a
four-generator complex with zero differential. Products and an
explicit monotone Lagrangian cobordism then give nonzero Floer
cohomology for the two constraint Lagrangians, forcing them to
intersect. The proof also gives flows with arbitrary prescribed
edge rotations in $\SO(3)$ and flows with real algebraic coordinates.
\end{abstract}
```

This text should be used only after the universal-coefficient replacement is included. It need not mention implementation status: the paper's mathematical claims and the repository's formal acceptance status are distinct. If a genuine mathematical gap is found elsewhere, the main theorem wording must instead reflect that result.

## Proposed introduction overview

Keep the introduction's graph definition, historical context and main theorem. Replace the proof overview beginning `The proof uses the Lagrangian encoding` through the final organizational paragraph with the following. This removes repeated analytic detail while retaining all conceptual steps.

```tex
The proof uses the Lagrangian encoding in \Cref{sec:reduction}.
For a cubic graph, let $L_V$ impose the vertex equations and let
$L_E$ impose the edge equations. We equip these Lagrangians with
compatible relative homology weights and prove
$\HF_\chi(L_V,L_E)\ne0$. Nonvanishing implies that the constraint
Lagrangians intersect.

The intermediate Lagrangian is the product $T$ of equators.
For one vertex, an explicit Hamiltonian perturbation gives four
nondegenerate chords between the triangle Lagrangian and the
three-dimensional product torus. Antipodal reversal cancels the
counts within each of the two intersection circles. Swapping two
sphere factors relates the remaining counts by a coefficient-ring
involution. The square-zero identity then forces the differential
to vanish. We perform this calculation over a universal localization
of $\mathbb F_2[a,b]$ and specialize it to any nonzero triple
$f_1+f_2+f_3=0$. A circulation over $\mathbb F_2(t)$ supplies such
triples at every vertex, and the product formula gives
$\HF_\chi(L_V,T)\ne0$.

For each edge we construct a three-ended monotone Lagrangian
cobordism whose ends are the product of two equators and two
Hamiltonian-isotopic antidiagonal spheres. The strip comparison of
Biran--Cornea \bothcite[0.4cm]{BC13}, with the coefficients described
below, transfers nonvanishing through this cobordism. Replacing
one edge factor at a time gives $\HF_\chi(L_V,L_E)\ne0$.
\Cref{sec:intersection} establishes the coefficient conventions and
cobordism comparison. The local edge and vertex arguments are in
\Cref{sec:edge,sec:vertex}, and \Cref{sec:proof} assembles the proof.
\Cref{sec:consequences} gives the two consequences, and
\Cref{sec:conjecture} discusses constructible coordinates.
```

The earlier description that the “final two sections discuss prescribed edge rotations and fields” is imprecise: both consequences are in one section, while the last section states the constructible-coordinate conjecture. The proposed roadmap matches the actual section structure.

## Terminology and notation decisions

| Existing expression | Recommendation | Reason |
|---|---|---|
| `The two-ended strip argument` | `The cobordism comparison` | The cobordism has **two negative ends and one positive end**, not two total ends. The recommended title also avoids promising a categorical theorem that is not used. |
| `two-ended strip construction` in the introduction | `strip comparison for a cobordism with two negative ends` or the proposed introduction above | Uses the end convention of Biran–Cornea, Definition 2.1.1. |
| `weighted Lagrangian` | Keep, with its explicit definition; describe the data initially as `a relative homology character` | This is local terminology, not a purported standard name. A character on `H₂(M,L)` with nontrivial sphere restriction is not simply a rank-one local system on `L`. |
| `disc weight` | `relative homology weight` on first introduction, then `disc weight` | Indicates that the construction is defined on all relative second homology classes, not only represented holomorphic discs. |
| `disc potential` for `m₀(L)` | Define once as `the weighted Maslov-two disc count, or disc potential` | With fixed coefficients it is a scalar obstruction number; as the weights vary it is a potential. Both uses are conventional if distinguished. |
| `Clifford torus` in `(S²)^N` | First say `the product of equators (the Clifford torus)`; later use either | Avoids a reader confusing it with the Clifford torus in projective space of another dimension. |
| `equilateral-triangle Lagrangian` | First say `ordered equilateral-triangle Lagrangian`, keeping the displayed definition | The order is essential to the topology `SO(3) ≅ RP³`. It is not the Chiang Lagrangian of unordered configurations in `CP³`. |
| `round structure` | First identify it as `the product of the standard complex structures on the round spheres` | Thereafter the shorter name is unambiguous. |
| `transverse four-generator Floer complex` | `four-generator Floer complex with nondegenerate Hamiltonian chords` | Transversality belongs to the Hamiltonian-displaced Lagrangian pair; the Hamiltonian formulation has nondegenerate chords. Both models are used, so keep the distinction explicit. |
| `rigid strip fibre` | `rigid-strip moduli space with fixed ends` when no evaluation map is under discussion | “Fibre” is acceptable after defining a map, but the standard moduli-space description reads more directly. |
| `triangle`, `cone` or `exact triangle` for the cobordism result | Prefer `cobordism acyclicity` or `cobordism comparison` unless the actual sequence/maps are displayed | The proposition only needs two-of-three vanishing. No triangulated category or Fukaya-category construction is needed. |
| `elementary cobordism` | Do **not** apply this to the present three-ended trace | In Biran–Cornea it means at most one negative and one positive end. The existing lemma title `The Lagrangian trace of curve surgery` is appropriate. |
| `two commuting symmetries` | Keep | Precisely describes the symplectic factor swap and anti-symplectic antipodal map. Distinguish the antipodal map `ρ` from the strip involution `r(u)(s,t)=ρu(-s,t)`. |
| `closed labelled class` / `open labelled class` | Keep only after defining the boundary map on the mapping-cone quotient | These are paper-specific names with a clear standard model. They should never be called ordinary relative homology classes if their end boundary is nonzero. |

### Mapping-cone clarification

An economical insertion after the definition of `\mathcal P` is:

```tex
The cone differential induces a boundary map on $\mathcal P$.
Its kernel is the second homology of the mapping cone. We call
these elements closed labelled classes. A strip with ends $x,y$
has boundary $e_y-e_x$; its class need not be closed.
```

Keep the sign convention already used for evaluation and concatenation. If an explicit cone differential is added, verify it against the displayed evaluation `c(S)-\sum_j a_j(\ell_j)`; a sign chosen from a different mapping-cone convention can silently change that formula.

### Coefficient convention needed by the universal calculation

The current standing convention says that all Floer complexes are vector spaces over a field. The universal vertex calculation is instead a finite free module over a localization. A minimal replacement is:

```tex
Unless another coefficient ring is specified, $K$ is a field of
characteristic two, and Floer cohomology is taken over $K$.
The local vertex calculation is first carried out over an explicitly
defined integral domain of characteristic two and then specialized
to $K$. Its chain groups are finite free modules over that domain.
```

The introduction to §3 should correspondingly say that the finite weighted boundary identities are valid over any commutative characteristic-two coefficient ring with unit-valued weights. Do not introduce fraction-field specialization at zeros of denominators: the universal localization is precisely what makes all required denominators invertible after evaluation.

## Standard references: what they support and what they do not

### Biran–Cornea

[Lagrangian cobordism I](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf), Definition 2.1.1 (journal pp.296–297), supplies the end convention. Lemma 4.4.1 (pp.312–314) gives the triangular strip-complex construction. Remark 7.1.1 (p.336) explains finite coefficients and specialization under the fundamental-group condition. The standard theorem is stated in their monotone setup; this paper must still justify its relative-homology weights, fixed boundary structures and Maslov-two bubbling argument. Therefore cite the geometric construction and identify the coefficient adaptation, rather than calling the present proposition a verbatim instance of their theorem.

### Khovanov–Seidel

[Quivers, Floer cohomology, and braid group actions](https://arxiv.org/pdf/math/0006056), Lemma 5.12 and Proposition 5.13, supply the companion-image and localized equivariant-regularity method. The proof of Lemma 5.14, PDF p.55, preserves index by identifying kernels and cokernels of symmetry-related operators before passing to translation quotients. This supports the direct-operator presentation. Their exact symplectic-involution theorem is not a black box for our anti-symplectic reversal in a monotone setting: write the intertwining identity and retain the existing compactness/regularity proof.

### Evans–Lekili

[Floer cohomology of the Chiang Lagrangian](https://homepages.math.uic.edu/~lekili/chiang.pdf), Definition 1.1.1 and Lemma 3.3.1, give the standard name “homogeneous Lagrangian” and automatic regularity for holomorphic discs in such pairs. The theorem applies to our ordered triangle through its group action; the Chiang Lagrangian itself is a different manifold, in `CP³`, with different first homology. The manuscript currently uses the general result correctly. Keep that distinction when shortening the exposition.

### Robbin–Salamon

[The spectral flow and the Maslov index](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/robbsala1.pdf), §7 and especially Remark 7.45 (journal p.31), provides the local-boundary index convention and its relation modulo two to oriented intersection signs. The current broad `Section 7` citation for the relative index is reasonable; cite Remark 7.45 specifically for the parity paragraph.

### Cho–Oh and Smith

The cited Cho–Oh paper concerns toric fibres and supports the product-equator disc description; the manuscript also gives a direct reflection argument. The Smith survey is background, not a source for the specialized chain-level weighted cobordism argument. Both `CO06` and `Sm15` have entries in the final bibliography. They do not need `\paper@...` macros because their present uses are ordinary `\cite` calls, not `\bothcite`.

## Organization of the long trace construction

The current proof of the curve-surgery-trace lemma occupies roughly 500 source lines before the edge comparison begins. Its embeddedness, primitive and end formulas are mathematical evidence and should be preserved. A standard readable arrangement is:

1. State the trace lemma in the edge section, with the retained features later used: smooth embedded trace, product exterior, explicitly controlled end parametrizations.
2. Give the annulus reduction, sphere-end Hamiltonian isotopy, homology surjection, monotonicity and character argument in the main text.
3. Put the full coordinate construction in an appendix and refer to its named formulas from the homology proof.

This is an editorial reorganization only. It must not be reported as a reduction in unformalized mathematics. Moreover, moving equations without preserving their labels would break the edge proof, which uses the exact transverse-coordinate and four-arm formulas.

## Small prose and consistency fixes

- The first theorem says “Every bridgeless graph” while the opening convention restricts to finite graphs. It is valid in context, but adding “finite” makes the statement portable and matches the abstract.
- The first appearance of the triangle Lagrangian should emphasize ordered triples. The source already proves the simply transitive `SO(3)` action, so this is a clarification, not a new hypothesis.
- In the vertex symmetry proof, explain preservation of the Fredholm index before asserting a bijection of rigid moduli spaces. Continuity of a symmetry on a weak topology by itself is not the needed analytic result; the direct conjugacy supplies it.
- The coefficients depend on disc characters as well as the sphere character `χ`. A sentence should state that these chosen relative lifts are suppressed in the notation `HF_χ(P,Q)`.
- Avoid introducing “B-field”, “brane”, or “local system” as synonyms for the present character unless the corresponding additional structures are defined. The current direct character construction is more precise for this proof.
- Keep the two-of-three conclusion in the proposition as stated. If replacing the final elementary acyclicity proof by a standard argument, display the short exact sequence `0→U→U⊕W→W→0` and invoke its cohomology exact sequence; no Fukaya-category notation is required.
- Keep the specific distinctions among a strip's Fredholm index, parameterized expected dimension, and dimension after quotienting translations. The manuscript explains these carefully; a shorter version must not erase the `+1` for homotopy parameters or the `−1` for autonomous translation.

## Source checks

A structural scan of the full reviewed TeX found no unresolved `\label`/reference pair and no duplicate label. Every actual citation key has a bibliography entry; the literal macro parameter `#2` is the only false positive from scanning the definition of `\bothcite`. No bibliography entry is unused. The sentence previously reserved for the continuation-energy owner now already states the separate curvature allowance at this pinned source and should not be overwritten as part of this review.

No theorem or proof in this note has been represented as formalized. The direct conjugacy and universal coefficient proposals require their own exact theorem statements, source adapters and acceptance work before any blueprint statuses change.
