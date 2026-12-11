# Manuscript conventions and proof-route audit

Base: 5540b7a7cd6707adc3952da36af914702e7d9579. Read-only audit of `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, especially the abstract, the contraction argument and the relative homotopy proof. No source, PDF or canonical metadata changed; no build or external-model consultation.

## Findings requiring integration

1. The general continuity proof at lines 1154–1210 currently uses cross-neck source isomorphisms and continuity of all their first spatial derivatives for the homotopy constructions. HG2/HG3 deliberately remove these premises. Restrict that proof to fixed-continuation and disc gluing, and give the homotopy curves their own local implicit-function argument. It is not enough merely to delete the words naming the old estimates.
2. The composition openness paragraph at 2074–2088 currently ends by saying that state-derivative invertibility is not required. Under HG2 the *preceding continuity proof* does require the new fixed-parameter invertibility action. The subsequent invariance-of-domain step only needs a continuous curve and real local charts. Say that precisely; do not imply that the entire new proof avoids the paid adapter.
3. Keep the end-breaking parameter increment as an unknown of the local equation. Its value need not be a smooth function of the homotopy time. The augmented operator has source state **plus actual time** and target residual **plus the same original physical phase**. State-only invertibility is not the end-breaking claim.
4. The small-value uniqueness actions remain separate inputs. A quadratic Banach-norm remainder estimate gives local invertibility at the already chosen correction, but does not by itself prove uniqueness among every regional solution with small uniform coordinate values.
5. Inherited class convergence is independent of convergence of maps and derivatives. No terminology edit should turn the homotopy/disc convergence conditions into just compact-open or smooth convergence. In particular retain the common class threshold, boundary labels, caps and original character.

The following suggested prose assumes HG2/HG3's conservative native-derivative comparison actions pass the independent mathematical referee. It is a proposed exposition, not acceptance of those still-unformalized actions.

## Terminology review

| Term | Assessment / proposed treatment |
|---|---|
| Hamiltonian chords | Standard. The existing declaration that chords are parametrized paths is essential. “Full chord” thereafter is acceptable shorthand; no replacement by its endpoints. |
| Strip-counting operator | Appropriate and more accurate than “Floer differential” at graph stages where square-zero is not asserted. Retain the distinction and the existing explicit final paragraph on complexes. |
| Intertwining identity / homotopy identity | Appropriate algebraic descriptions of `Phi D = D Phi` and `id = pi + dh + hd` without assuming square-zero. Do not call all stages chain complexes merely to imitate a reference. |
| Kernel-image condition | Project-specific but explicitly defined by a standard formula. Keep the formula and definition. “Acyclicity” should remain reserved for the square-zero case, as currently stated. |
| Classwise boundary count / evaluation fibre | Readable, but “boundary count in each relative class” and “evaluation fibre in each class” are plainer. No new mathematical term is needed. |
| Phase slice | Standard local slice mechanism, and explicitly defined as `ker lambda_R`. Keep a clear distinction between the linear functional `lambda_R` on coordinates and the nonlinear test `Phi` on maps. |
| Physical map / physical phase / physical tail | Here these distinguish the original strip variables and map from weighted coordinates or a cofinal reparametrization. Introduce this distinction once near the contraction setup; use “strip map” where the distinction is irrelevant. Avoid replacing them indiscriminately: the original epsilon and signed end-centre requirements are substantive. |
| State index / joint derivative | Replace introductory “state derivative” by “linearization with the parameter fixed” and “joint derivative” by “linearization including the parameter”; thereafter “fixed-parameter index” is clearer than “state index”. Parametric regularity and fixed-parameter regularity are different. |
| Cofinal ray | Not a standard named Floer theorem, but correctly introduced and proved as a topological construction. Retain the exact old/new tail equations, reader bounds and divergent-sequence equivalence; the word “cofinal” alone is weaker. |
| Based homotopy / round trip | “Round-trip homotopy” describes the selected comparisons and identity end directly. Retain its exact selected endpoints and the infinite broken end; do not introduce a new finite boundary face. |
| Native / source-gauge / feature-jet | Implementation vocabulary is already absent from the mathematical paper. Do not insert it while explaining the simplification. Use boundary-adapted Banach charts, coordinate changes and linearizations. |

## Primary literature checked online

* Biran–Cornea, *Lagrangian Cobordism I*, arXiv:1109.4984v2, §§2.1, 4.3–4.4, especially Proposition 4.3.1, Lemma 4.4.1 and Remark 4.4.2: https://arxiv.org/pdf/1109.4984 . The source uses cylindrical Lagrangians, Hamiltonian chords, moving-boundary comparison maps, triangular operators, and homotopy identities; it explicitly permits an ungraded context. Its uniform monotonicity hypotheses include equality of disc counts. These conventions support the manuscript's terminology, not a blanket theorem import for operators whose square need not vanish. No such import is recommended.
* Biran–Cornea, *Lagrangian Cobordism and Fukaya Categories*, arXiv:1304.6032v3, §§2.1–2.2 and 3.1: https://arxiv.org/pdf/1304.6032 . Negative/positive cylindrical ends, horizontal isotopies and compatibility with splitting/gluing are explicit definitions. The manuscript's end and cobordism terminology agrees. Do not identify an arbitrary planar deformation with a horizontal isotopy without its compactness/end conditions.
* Wendl, *Lectures on Holomorphic Curves in Symplectic and Contact Geometry*, v3.3, §§2.12, 4.3 and 4.5: https://www2.mathematik.hu-berlin.de/~wendl/pub/jhol_bookv33_2.pdf . Definition 4.3.1 calls surjectivity of the curve linearization Fredholm regularity; Definition 4.5.5 distinguishes surjectivity after parameter directions are added as parametric regularity. The Banach implicit-function theorem identifies the local solution space with its kernel. This is the general local argument being used, not a ready-made moving-boundary/gluing theorem: these notes explicitly omit curves with boundary and gluing analysis.
* Salamon, *Lectures on Floer Homology*, §3.3, existing `Sa99` reference: https://www.math.utoronto.ca/mgualt/Morse%20Theory/Salamon%20floer.pdf . The primary PDF was opened; web text extraction is font-encoded/corrupt, so no additional detailed theorem claim is based on that extraction. Preserve the existing narrow citation to the pregluing/right-inverse/quadratic-estimate method; it does not discharge our precise local adapters.

No quotations from these sources are needed in the manuscript. This report uses only short paraphrases and the cited definitions. The endpoint transpose and Hamiltonian sign comparison in the existing `paper-conventions-review.md` remain correct and must be retained together with their signed class conventions.

## Suggested abstract

This changes presentation only, retaining the present theorem and proof route:

```tex
We prove that every finite bridgeless graph admits an $S^2$-flow,
settling Jain's first unit-vector-flow conjecture. For a cubic graph,
the flow equations describe the intersection of two monotone
Lagrangian submanifolds in a product of two-spheres. The vertex
constraints are equilateral-triangle Lagrangians, and the edge
constraints are antidiagonal spheres. A nowhere-zero circulation
over a rational function field of characteristic two supplies
multiplicative weights for finite counts of rigid pseudoholomorphic
strips. At each vertex, a boundary count in each relative class
gives a square-zero identity for a four-generator strip-counting
operator. Geometric symmetries and a coefficient-field involution
then force this operator to vanish.
An explicit Lagrangian cobordism replaces each pair of equators
by an antidiagonal sphere. Weighted continuation counts and their
boundary identities propagate the failure of
$\ker d\subseteq\operatorname{im}d$ through these replacements.
The final generator space is therefore nonzero, giving the required
intersection. The argument also yields flows with real algebraic
coordinates.
```

## Suggested continuity replacement

Retain the existing cross-neck source argument for ordinary continuation breaking and the subsequent disc-gluing argument. Before that argument insert a restriction such as:

```tex
For a breaking of a fixed continuation equation, continuity of
the chosen corrections follows from the original local source
identifications, as follows. The homotopy gluings will instead be
compared with local branches of their original parameterized
solution space.
```

Delete the sentences within this fixed-continuation proof asserting a special homotopy common-source-ball construction and the displacement-coordinate conclusion. The ordinary proof still needs the actual correction inside its coordinate region. The physical tube formula remains useful both for uniform correction-to-map estimates and for the ordinary/disc continuity proof; do not remove its same-tube statement.

After the composition index calculation and before its openness argument, insert:

```tex
We prove continuity locally at a sufficiently large neck $a$.
The quadratic estimate and the strict correction bound imply that
the derivative of the gluing equation at its chosen zero is
invertible: it is a perturbation of the original invertible
derivative by an operator of norm less than the reciprocal inverse
bound. At this fixed corrected map, the boundary-adapted coordinate
changes identify this derivative with the fixed-parameter
linearization of the original equation. These are bounded
isomorphisms at the original weight. The parameterized
implicit-function theorem in a solution chart therefore gives a
local branch $h(\tau)$ through $g_a$, with parameter exactly $\tau$.

This local branch is the previously chosen family. Indeed, the
literal preglued maps $U_\tau$ are continuous in uniform distance,
and the correction-to-map estimate tends to zero as the neck
increases. Choose the common late threshold before $a$, using the
coordinate radius and the small-value uniqueness bound for each
of the finitely many original configurations. For $\tau$ close to
$a$, the map $h(\tau)$ is then in the original coordinate region
about $U_\tau$. Its coordinate values are within the uniqueness
bound. The physical equation gives zero for the full weighted
residual, including its centre value. Small-value uniqueness
identifies that state with the original correction at $\tau$.
Thus $h(\tau)=g_\tau$, proving continuity of the same family.
```

Replace the last two sentences of the existing openness paragraph by:

```tex
This openness argument uses only real local coordinates along the
continuous curve. It does not require the entire index-zero subset
to be open.
```

For end breaking, after native recovery/finite energy and the index statement (or immediately before the converse-gluing paragraph), add the corresponding argument:

```tex
Continuity at a fixed large neck $a$ is obtained by retaining the
actual homotopy parameter as an unknown. In a boundary-adapted
chart at $(\tau_a,g_a)$, augment the original equation by the same
compactly supported phase, recentered at physical neck $a$.
Its derivative in the state and the actual parameter is
invertible. To see this in the original gluing coordinates, the
slice inverse and quadratic estimate give an invertible
linearization on $\ker\lambda_a\times\R$ at the corrected zero.
The phase has derivative $(\lambda_a,0)$ by its exact pullback
identity for every state and every parameter increment.
Since $\lambda_a\ne0$, adjoining that coordinate gives an
invertible operator on the full state-and-parameter space.
The boundary-adapted coordinate changes transport this operator
to the original solution chart at the same map and weight.

Let $r$ be an external parameter in the compact phase test.
This test is smooth jointly in $r$ and the chart variables:
after changing the integration variable, translation differentiates
the compactly supported smooth kernel, while the weighted state
is read at fixed source points. The implicit-function theorem
gives a local branch $(\widehat\tau_r,h_r)$ through
$(\tau_a,g_a)$ on which the phase recentered at $r$ vanishes.
For $r$ close to $a$, the literal preglue and relative boundary
shear are continuous in uniform distance. The original coordinate
bound therefore puts $h_r$ in the tube at the actual increment
$\widehat\tau_r-\tau_0$, with coordinate values inside the
small-value uniqueness bound. The exact phase pullback puts
this state in $\ker\lambda_r$, and its physical equation makes
the full residual zero. Joint small-value uniqueness identifies
both the state and the actual increment with the original chosen
correction at $r$. Hence
$(\widehat\tau_r,h_r)=(\tau_r,g_r)$, proving continuity.
```

At end breaking choose the late threshold before arbitrary $a$, as in composition, using both the coordinate radius and the joint uniqueness bound; preserve a strict margin for the parameter increment. No continuity of a family of cross-neck state-space isomorphisms is asserted by these local arguments.

## Scope and checks still required

This audit is a prose/convention review, not a new independent acceptance packet for HG2/HG3's geometric comparisons. The fixed-map derivative comparisons must remain their explicitly paid Open nodes in the blueprint until checked formalizations exist. Parent should obtain the separate mathematical referee verdict before adopting the local-branch rewrite. After any adoption, rebuild the canonical PDF; inspect changed pages, check references/overfull boxes and the existing selectable linked margin citations. Keep the current preamble's established PDF selection behavior.
