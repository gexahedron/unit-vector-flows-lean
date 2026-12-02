# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*. Revision 34 uses one
sufficiently small Hamiltonian and two commuting symmetries of the vertex pair:
the factor swap $P(u_1,u_2,u_3)=(u_1,u_3,u_2)$ and the antipode
$\rho(u_1,u_2,u_3)=(-u_1,-u_2,-u_3)$. Antipodal reversal cancels the entire
finite strip fibre between the two generators on each circle. The factor swap,
an automorphism of the coefficient ring, and the ordinary square-zero identity
then cancel the remaining cross-circle coefficients.
[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

The coefficient ring is the explicit integral domain
$\mathcal R=\mathbb F_2[X,Y,(XY(X+Y))^{-1}]$. Its involution fixes $X$ and
sends $Y$ to $X+Y$. The checked algebra specializes the same finite counts
to every triple of nonzero elements of a characteristic-two field with sum zero, including triples
whose entries are algebraically dependent. This route removes the marked
matrix, winding and dual-number identities, and nonstationary-strip
exhaustion by the two local arcs. It also removes the shrinking-Hamiltonian
sequence and the coefficient-convergence certificates used for that
exhaustion. The local arc remains an index reference.

**The unconditional Lean proof of Jain’s first conjecture remains open.**
The graph endpoint proves the theorem from the geometric construction in
[CountWitnessConstruction](JainFirst/Pairwise/GraphCountEndpoint.lean).
The ordinary Fredholm–Maslov attachment, symmetric generic data, compactified
ordinary counts, coefficient gauges and weighted edge comparison still have
to be assembled on the actual geometric carriers.
[Remaining constructions](leftover_plan.md) · [Interactive blueprint](blueprint/index.html).

## Revision 34 additions

| Construction | Checked result and its scope |
| --- | --- |
| Cancellation and universal coefficients | A free finite involution with nonzero weights transported by one scalar has zero count over a characteristic-two domain. The ordinary square and a semilinear factor-swap gauge kill the cross-circle matrix. The localization, its ring involution and all specializations are constructed explicitly. Specialization preserves the complete supplied finite carrier and its integer exponent map; geometric finiteness, the matrix shape, square and gauge remain inputs. [Scalar cancellation](JainFirst/Pairwise/InvolutiveScalarCounts.lean) · [Matrix cancellation](JainFirst/Pairwise/SemilinearVertexCancellation.lean) · [Universal ring](JainFirst/Pairwise/UniversalTrineCoefficients.lean) · [Finite-count specialization](JainFirst/Pairwise/UniversalVertexCounts.lean) |
| Native endpoint flow | The actual Hamiltonian-field linearization and the true Hamiltonian flow differential are identified with the explicit balanced-to-height endpoint model. The same actual chart reads both embedded brane tangent spaces. For every $0<\varepsilon<\pi$ and every real interpolation parameter, the true time-one flow maps no nonzero trine tangent vector into the equator tangent plane. Weighted spectral gaps and global strip-index transport are separate. [Native linearization](JainFirst/Pairwise/TrineEndpointLinearization.lean) · [Native flow and nondegeneracy](JainFirst/Pairwise/TrineEndpointFlow.lean) |
| Native symmetry freeness | The actual maps $P$ and $\rho$ commute. The fixed set of $P$ misses the trine, and $P\rho$ has no ambient fixed point. The ordinary $P$-image of any actual native strip is never its longitudinal translate; neither reversed companion can be a translate even at the level of plain compactified maps. These statements do not assert equivariant transversality. [Klein-four freeness](JainFirst/Pairwise/TrineKleinFreeness.lean) |
| Relative topology and area of the edge trace | The completed polar carrier is identified with the already constructed smooth proper Lagrangian trace. For $0<R<1/8$ and incoming parameter $q>5R$, the literal incoming pair surjects onto integral relative $H_2$. Integration of the actual ambient form defines the trace area character and its incoming restriction. Every actual smooth disc class has an incoming relative homology representative with exactly the same geometric area. The geometric Maslov character and incoming hemisphere normalization remain open. [Carrier comparison](JainFirst/Pairwise/NativeCylindricalTraceComparison.lean) · [Actual relative $H_2$](JainFirst/Pairwise/NativeCylindricalTraceRelativeHomology.lean) · [Geometric area](JainFirst/Pairwise/NativeCylindricalTraceArea.lean) |

## Upstream results retained

The newer work already present in GitHub main at commit
[29c3383](https://github.com/gexahedron/unit-vector-flows-lean/commit/29c3383)
is retained separately from the revision 34 additions.

The complete native smooth proper Lagrangian cylindrical trace and its actual
enlarged polar cover are constructed. Its incoming torus surjects onto the
full trace's integral $H_1$. The lifted equatorial subregion
$V_0=\operatorname{traceLift}((U\cup E_\tau)\times S^1)$ remains a proper
subregion of the full nonpolar lift; the incoming map is an integral homology
isomorphism onto $V_0$ in every degree.
[Proper trace](JainFirst/Pairwise/NativeCylindricalTraceAcceptance.lean) ·
[Full trace $H_1$](JainFirst/Pairwise/NativeCylindricalTraceHomology.lean) ·
[Equatorial subregion](JainFirst/Pairwise/PlaneHandleIncomingLiftHomology.lean).

The actual constant-chord nonlinear derivatives have bounded inverses and
index zero for $0\leq d<\varepsilon$, with $0<2\varepsilon\leq\pi$;
full section realization uses positive weight $d$.
Prescribed mixed ends have nonlinear exponential estimates for every original
jet, with a common positive rate at each fixed sufficiently small scale.
The estimates cover every actual ordinary chord pair and continuation data
with the prescribed tails; their compact cores are unrestricted. Constants
and entry cuts may depend on the solution. The actual trine class-area
identity also holds for all four prescribed ends.
[Constant-chord regularity](JainFirst/Pairwise/TrineConstantRegularity.lean) ·
[All-chord mixed decay](JainFirst/Pairwise/TrineMixedDecayAcceptance.lean) ·
[Prescribed class area](JainFirst/Pairwise/TrinePrescribedClassArea.lean).

Selected all-arity energy and bubble bounds, actual selected-strip and
stable-component small-energy estimates, and source-dependent family annulus
bounds are retained. For a fixed smooth Hamiltonian datum, finite-boundary
concentration constructs an actual first sphere or disc with its original
source scales, all jets and exact compact/full energy footprints.
For the native three-sphere trine pair, nonconstant discs on either label
cost at least $2\pi$ for any tame frozen structure, and nonconstant spheres
cost at least $4\pi$. Together these exclude finite-boundary concentration
for a fixed datum under a uniform energy bound below $2\pi$. They do not
yet supply all varying-data compactness, recursive trees or gluing.
[Selected energy](JainFirst/Unconditional/Extraction/EnergyArea/SelectedReduction.lean) ·
[Selected strips](JainFirst/Unconditional/Extraction/SmallEnergy/SelectedStripComplex.lean) ·
[Selected components](JainFirst/Unconditional/Extraction/SmallEnergy/SelectedComponentComplex.lean) ·
[Physical first bubble](JainFirst/HamiltonianFirstBubble.lean) ·
[Family annuli](JainFirst/BubbleAnnulusFamilyOscillation.lean) ·
[Sharp native bubble bounds](JainFirst/Pairwise/TrineFirstBubbleEnergy.lean).

## Target

Assign a real Euclidean three-vector of norm one to each labelled edge of a finite
bridgeless multigraph, with outgoing sum minus incoming sum zero at every vertex.
The statement includes loops, parallel edges, isolated vertices, empty graphs and
disconnected graphs. [Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean).

## The pairwise proof in Lean

| Manuscript step | Checked result and remaining attachment |
| --- | --- |
| §§2, 6 | A bridgeless graph supplies a conserved, nowhere-zero circulation over $\mathbb F_2(t)$. Cubic reduction and sphere intersection recover the original multigraph statement. [Polynomial flow](JainFirst/GraphPolynomialFlow.lean) · [Sphere constraints](JainFirst/SphereIntersection.lean) |
| §§3, 5–6 | One integral evaluation on open labelled chains gives the exponent of an actual graph strip and descends to its translation class. For finite isolated carriers it constructs the stage count matrix. The new universal coefficient algebra still needs the actual symmetry actions and endpoint gauges on the complete rigid carriers. [Graph coefficients](JainFirst/Pairwise/NativeGraphStrips.lean) · [Stage counts](JainFirst/Pairwise/NativeGraphModuli.lean) |
| §5 | The four explicit constant chords exhaust the native chord type at sufficiently small scale, without any agreement or regularity assumption on $J$. The theorem's threshold is chosen after a datum; chords depend only on its Hamiltonian. Its existing proof applies confinement only to each chord's zero-energy stationary strip. [Four-chord bijection](JainFirst/Pairwise/TrinePrescribedArcs.lean) · [Chord classification](JainFirst/Pairwise/TrineSmallChords.lean) |
| §5 | Actual local arc derivatives are onto Fredholm operators of index one with exactly the nonzero translation kernel. Their realization transfers to other data agreeing on a neighbourhood of the whole arc. The new vertex datum fixes only the four end neighbourhoods, so this local result supplies a reference calculation; the ordinary index attachment is still required. [Arc regularity](JainFirst/Pairwise/TrineArcRegularity.lean) · [Local transfer](JainFirst/Pairwise/TrinePrescribedArcRegularity.lean) |
| §5 | Native antipodal data, actual strip maps and quotient homeomorphisms preserve energy. The new freeness and coefficient-algebra theorems support the two-symmetry cancellation. Constructing the simultaneously symmetric ordinary-regular datum, nearby class-preserving rigid-count bijections and the ordinary curved-square identity remains open. [Native reversal](JainFirst/Native/StripReversalBetweenData.lean) · [Trine reversal](JainFirst/Pairwise/TrineOrdinaryReversal.lean) · [Remaining work](leftover_plan.md) |
| §§5–6 | Native insertion agrees pointwise with the assembled graph strip, and its weight differs from the active factor's weight by one unit. The filtered split base matrix is already zero. The active route must identify the full regular base counts with the new unrestricted vertex cancellation and use those same matrices in the graph witness. [Insertion](JainFirst/Pairwise/GraphNativeInsertion.lean) · [Filtered matrix](JainFirst/Pairwise/ScaledTrineGraphCounts.lean) · [Graph endpoint](JainFirst/Pairwise/GraphCountEndpoint.lean) |
| §§3–4, 6 | The actual trace topology and relative area are attached as described above. Ordinary and moving strips satisfy a fixed planar rectangle bound, and the collar area is bounded uniformly in the round-trip neck length. The geometric Maslov restriction, sphere-end Hamiltonian, end-fibre identifications, compactified moduli and weighted continuation maps remain open. [Moving-strip confinement](JainFirst/Pairwise/NativeContinuationConfinement.lean) · [Planar collar](JainFirst/Floer/ContinuationPlanarCollar.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean) |

For a finite cubic graph with nonempty dart type, fixed graph-height
Hamiltonians and structures round near the chord graphs, the actual weighted
strip operators satisfy the integer relative-index formula on the literal
signed square difference. The theorem uses exponent 4 and sufficiently small
positive weights. New upstream selected mixed-strip charts also read the
exact capped class and chord-index normalization on the realized translation
slice. These are graph-height constructions; their specialization or transport
to the balanced trine counting datum remains necessary.
[Graph-strip integer index](JainFirst/Floer/V4/PairExistence/RoundGraphCanonicalRelativeIntegerIndex.lean) ·
[Selected mixed-strip index](JainFirst/Unconditional/Polygon/Index/SelectedMixedStripIndex.lean) ·
[Canonical labelled winding](JainFirst/Native/StripAnalysis/StripCanonicalRelativeIndex.lean).

The native trine area pairing, its restrictions to both labels and its
$2\pi$ closed-class periods are proved. The remaining ordinary index
attachment must identify the realized Fredholm index with the labelled
Maslov pairing and attach the cross reference $\beta$ and its factor-swap
normalization. It then supplies
$E(u)=\pi\,\operatorname{ind}D_u+\mathfrak a(y)-\mathfrak a(x)$,
with $\mathfrak a(M_\pm)=0$ and
$\mathfrak a(m_\pm)=2\varepsilon-\pi$.
The resulting three index-one energies lie below $2\pi$, which is the
bound used for nearby rigid-count stability.
[Trine class area](JainFirst/Pairwise/TrineNativeClassArea.lean) ·
[Closed periods](JainFirst/Pairwise/TrineNativeAreaPeriods.lean) ·
[Block Maslov comparison](JainFirst/Native/BlockClosedDeterminantMaslov.lean).

The fixed-Hamiltonian continuation, ordinary one-parameter path, first-energy
window, winding and dual-number modules from revisions 30–33 remain available
as auxiliary results. Their selected continuation or handle-slide
compactifications, marked-count identities and nonstationary-strip
exhaustion are no longer prerequisites of the revision 34 vertex proof.
[Revision 33 aggregate](JainFirst/Pairwise/Revision33.lean) ·
[Revision 34 aggregate](JainFirst/Pairwise/Revision34.lean).

## Earlier torus-generation proof

Revision 6 gives a more general intersection theorem through finite jets,
torus generation and matrix comparison. Its conditional Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`. [Revision 6 paper](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/torus_generation_route.pdf) ·
[Finite-jet supplement](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/finite_jet_generation.pdf) ·
[Revision 6 blueprint and proof status](blueprint/torus_generation.html).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository root.
The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and Tau Ceti.

~~~sh
lake exe cache get
lake --wfail build +JainFirst.Pairwise:olean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/PairwiseAudit.lean
~~~

The revision 34 entry is imported by the pairwise aggregate and retains the
earlier revision modules. Each revision audit checks every declaration
originating in its modules, including private helpers and generated
declarations, against Lean's three standard logical axioms.

~~~sh
lake --wfail build +JainFirst.Pairwise.Revision34:olean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision30Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision31Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision32Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision33Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision34Audit.lean
~~~

The revision 34 exhaustive audit passed for 192 declarations, including
42 private declarations, in its ten new modules. The final combined check
covered the pairwise aggregate and audit, revision 30–34 audits, and the
small-energy, mixed-decay, cylindrical-trace, trace-homology and first-bubble
audits: 12 targets with an import closure of 2,450 local modules and
7,966 inspected pinned upstream sources. It reused artifacts only after
checking complete source-and-dependency fingerprints. This was a targeted
closure build, not a clean build of the entire repository.

~~~sh
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Unconditional/Extraction/SmallEnergy/SmallEnergyAudit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/TrineMixedDecayAudit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/NativeCylindricalTraceAudit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/NativeCylindricalTraceHomologyAudit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/TrineFirstBubbleEnergyAudit.lean
~~~

The previous proof has a separate focused audit. The public aggregate includes
both endpoints.

~~~sh
lake --wfail build
lake env lean -j 1 -M12288 -DwarningAsError=true JainFirst/Audit.lean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
~~~

## Blueprint

The current proof diagram has 270 milestones and 591 dependency arrows. Every
displayed node is a prerequisite of the graph theorem after reviewing revision 34.
Another 153 auxiliary or superseded milestones are preserved in the
[searchable archive](blueprint/archived.html), with their Lean sources and reasons
for removal from the diagram. Clicking a milestone shows its statement, proof
status and sources. [Interactive diagram](blueprint/index.html) ·
[Build and preservation checks](blueprint/README.md).

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

The local address is `http://127.0.0.1:8765/blueprint/index.html`.

## Attribution

The project uses Tau Ceti’s symplectic geometry and degree theory. Its cubic
reduction and circulation construction follow CDCLean in this project’s graph
and coefficient types. Biran and Cornea provide the cylindrical strip
construction used for edge replacement. [Tau Ceti](https://github.com/TauCetiProject/TauCeti) ·
[CDCLean](https://github.com/openai/cdc-lean) · [Lagrangian cobordism I, §4.4](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf#page=18).
