# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*.

Revision 37 simplifies the vertex symmetry argument by transporting the complete isolated strip carrier through homeomorphisms of the translation quotient. The ordinary height ends are handled directly, and finite energy with local exactness proves that every nonstationary height strip leaves the four fixed neighbourhoods. For minimal triangle discs, explicit polynomial solutions and ordinary polynomial density replace the general boundary-compatible approximation problem. The trace weights now come directly from the normalized geometric half-Maslov character. Its [prescribed restrictions](JainFirst/Pairwise/NativeCylindricalTraceSphereCoefficient.lean) are proved on the incoming torus and both actual sphere ends, including the native outgoing Hamiltonian transport.

[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) · [LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) · [Remaining work](leftover_plan.md) · [Interactive blueprint](blueprint/index.html).

**The unconditional Lean proof of Jain’s first conjecture remains open.** The checked graph endpoint proves the result from a geometric `CountWitness`. Its actual ordinary compactified counts, universal symmetry gauges and weighted cylindrical comparison still have to be assembled.

## Revision 37

| Construction | Result and precise scope |
| --- | --- |
| Ordinary height ends | For each fixed $0<\varepsilon<\pi$, one positive weight interval is chosen before the compatible structure. Every actual ordinary strip whose structure is round near the four height chords has all-order native exponential asymptotics. Actual spectral realizations and `ChordDecayAcceptance` are attached. Parameter-dependent continuation tails remain separate. [Native acceptance](JainFirst/Pairwise/TrineHeightDecayAcceptance.lean) |
| Fixed neighbourhoods | One positive symmetric radius is chosen before the compatible structure and lies inside the existing disc-free radius. Every nonstationary actual height strip has a point in the open strip outside this union. This holds for every compatible structure with the specified Hamiltonian. Finite-energy confinement supplies zero energy without an exponential-decay or class-area-zero premise. [Height-strip exit](JainFirst/Pairwise/TrineHeightFrozen.lean) |
| Full symmetry carriers and classes | Reversal restricts to a bijection of every isolated native orbit. For actual height data, two reversals give the literal factor swap. The integral labelled identities are $[r_\rho u]=-\rho_*[u]$ and $[Pu]=P_*[u]$, including full nonconstant end chords. The remaining universal coefficient covariance and gauges are stated separately. [Isolated reversal](JainFirst/Native/StripReversalIsolated.lean) · [Class action](JainFirst/Native/StripReversalClass.lean) · [Height symmetries](JainFirst/Pairwise/TrineHeightIsolatedSymmetries.lean) |
| Minimal-disc linear analysis | At the normalized affine trine boundary model, polynomial right-solutions, the complete smooth kernel and the closed native image identify the native and weak completions. The actual Cartesian residual is surjective and Fredholm of index five. Two literal source fields give a bounded codimension-two marked slice; its operator has index three and satisfies `SingleEvaluationAcceptance`. Nonlinear realization and gluing compatibility remain separate. [Polynomial completion](JainFirst/Native/CompactDiscPolynomialCompletion.lean) · [Native slice](JainFirst/Native/CompactDiscTrineSlice.lean) · [Actual residual](JainFirst/Native/CompactDiscTrineRegularity.lean) |
| Actual marked-disc quotient | For the fixed round product structure, the literal one-marked native quotient evaluation is a homeomorphism onto the trine in each exact diagonal Maslov-two class. The quotient class of a continuously rotated reference disc gives its inverse in the existing map-and-mark quotient topology. This avoids continuity of a chosen Möbius normalization. Compatibility with the nonlinear local charts remains to be attached. [Evaluation homeomorphism](JainFirst/Native/TrineDiscEvaluationHomeomorph.lean) |
| Trace coefficients | Latest main proves the geometric identity $\omega=\pi\mu$ on the complete native trace and $\operatorname{im}\mu=2\mathbb Z$. The new companion constructs $\zeta^{\mu/2}$ as an actual unit-valued character, computes its whole-group incoming torus restriction and recovers the exact area image $2\pi\mathbb Z$. The two geometric sphere-end restrictions still need attachment. [Upstream monotonicity](JainFirst/Pairwise/NativeCylindricalTraceMonotonicity.lean) · [Character and periods](JainFirst/Pairwise/NativeCylindricalTraceCharacters.lean) |

### Why the disc argument is shorter

For an integer $k\ge-1$ and a monomial right-hand side $c z^a\bar z^b$, put $d=c/(b+1)$ and $n=a-b-1$. Start with $d z^a\bar z^{b+1}$. If $n\ge0$, subtract $d z^n$; if $n<0$, add $\bar d z^{k-n}$. The correction is holomorphic, and the boundary value satisfies $w=z^k\bar w$ on the unit circle. This works for arbitrary complex coefficients and finite sums. The three scalar twists of the trine model are $(0,0,2)$.

Ordinary polynomial density in $L^p$ follows from the existing Stone–Weierstrass and continuous-map density theorems. Let $E$ be the closed native image in the weak boundary space, let $D$ be the weak operator, and let $Q$ be its bounded right inverse. The entire weak kernel is already in $E$. Polynomial right-solutions therefore put $Qp$ in $E$ for every polynomial datum $p$. Density gives $QY\subseteq E$, and $x=QDx+(x-QDx)$ gives $E=X$. No uniform Sobolev estimate for the explicit polynomial corrections is needed; continuity of the existing bounded right inverse supplies the limiting step.

The existing collision/mark normalization chooses an affine representative. Thus the endpoint can be constructed there without proving composition estimates for every Möbius source map on completed spaces. [Explicit solutions](JainFirst/Native/CompactDiscPolynomialSolutions.lean) · [Ordinary density](JainFirst/Native/CompactDiscPolynomialDensity.lean) · [Actual weak lift](JainFirst/Native/CompactDiscPolynomialWeak.lean).

## Current GitHub base and retained work

The cumulative delivery starts from [dbf95d9](https://github.com/gexahedron/unit-vector-flows-lean/commit/dbf95d9e3c9738e4578980ef3348c6cce2926109). It carries forward the nontrace results of delivered revisions 35 and 36, including the actual four height chords, tangent orientation signs, the full locally round stationary nonlinear inverse, actual round triangle potential cancellation, and the general forward native compact-disc completion map. Three prior classification files retain their compiler-compatibility repairs.

The two new main commits are credited as upstream work. They construct the actual trace determinant geometry, compute the four incoming hemisphere windings and prove full geometric monotonicity. They also derive physical cut controls from Hamiltonian inverse-flow width estimates and growing translated body comparisons. The latter still requires extracting its hypotheses from the full compactification. New localized disc variations remain auxiliary to the fixed round boundary strategy.

Seven superseded delivered trace files are omitted in favour of this upstream construction. Their needed period and coefficient conclusions are recovered through the geometric half-Maslov character. The actual sphere-end Hamiltonian identification, simultaneous compact-stage transversality, native final-frame strip transport and graph-stage labelled retractions from earlier main are retained.

[Stationary height inverse](JainFirst/Pairwise/TrineHeightStationaryLocal.lean) · [Round potential](JainFirst/Pairwise/TrineRoundPotential.lean) · [Hamiltonian cut controls](JainFirst/Floer/HamiltonianBreakPhysicalCuts.lean) · [Sphere-end identification](JainFirst/Pairwise/SphereEndHamiltonianIdentification.lean).

For native first-sphere height strips with the same ordered ends, the [actual relative index and energy formula](JainFirst/Pairwise/TrineSpatialIndexHeightNativePair.lean) now identifies the integer Fredholm-index difference with the signed geometric Maslov value, and the difference of their energies with π times that value.

## The remaining geometric construction

The active obligations are symmetric nonstationary regularity and full native strip quotient-chart coverage; mixed and fixed-boundary cobordism index comparisons and intrinsic height parity; nonlinear native minimal-disc charts and their compatibility with the actual marked quotient, products and transports; continuation and inverse-homotopy tails; complete low-dimensional compactifications and gluing; integral character covariance and universal unit endpoint gauges; the weighted two-ended edge comparison; and assembly of the `CountWitness` fields. The [remaining-work plan](leftover_plan.md) gives their exact scope.

`StageCounts.rigid` uses every native isolated translation orbit. Full regular quotient charts are required to identify that carrier with regular index-one counts. The topological symmetry argument preserves this requirement. Intrinsic parity is also essential: ungraded symmetry relations and the square-zero equation alone do not force the four-generator differential to vanish.

The active blueprint has exactly 227 nodes and 484 arrows. Four former prerequisites are archived: separate vertex symmetry operator conjugacy, the independent trace area-exponent route, compact-family interpolation coercivity, and the balanced-to-height interpolation gap. The other 212 catalogue records are available in the separate [archive](blueprint/archived.html). All original catalogue records are preserved, and the active graph contains exactly the full-proof prerequisite closure.

## Target and verification scope

The graph target assigns a real three-vector of norm one to each labelled edge of every finite bridgeless multigraph, with outgoing sum minus incoming sum zero at each vertex. Loops, parallel edges, isolated vertices, empty graphs and disconnected graphs are included by the proved reduction.

[Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean) · [Graph endpoint](JainFirst/Pairwise/GraphCountEndpoint.lean) · [Revision aggregate](JainFirst/Pairwise/Revision37.lean).

The delivery records its selected Lean targets, complete source/dependency fingerprints, pinned commits, compiler logs, exhaustive declaration-level axiom inventories and patch-application check. New implementation declarations, including private helpers and generated declarations, are audited against the allowlist `propext`, `Classical.choice`, `Quot.sound`.

```sh
lake build +JainFirst.Pairwise.Revision37Audit:olean
python3 blueprint/build.py
```

Verification concerns the complete selected import closure. It does not assert an unconditional graph theorem or a clean build of every historical route. The journal manuscript contains only mathematics and its literature references; its title, authorship and LaTeX preamble are preserved.

## Parallel formalization

Codex and Quadradot coordinate current proof lanes in [the work-claim file](blueprint/coordination.md). Read it and pull before selecting a node or changing shared paper, blueprint or aggregate files. Current manuscript integration preserves newer independent formalizations.
