# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*. Revision 32 compares the
selected vertex coefficient along a one-parameter family of ordinary strips.
Its broken ends pair by the two equal-weight local arcs. The vertex argument
therefore uses ordinary strip operators throughout. The code now proves the
actual trine area periods, the complete first same-circle energy window, the
native parameter-dependent quotient and the conditional weighted boundary
cancellation. At the edge, a larger central patch uses the existing exterior
products, and the actual incoming torus induces a homology isomorphism onto
the lifted equatorial subregion V₀ = traceLift((U ∪ Eτ) × S¹).
[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

**The unconditional Lean proof of Jain’s first conjecture remains open.**
The pairwise endpoint proves the graph theorem from the geometric construction
in `JainFirst.Pairwise.CountWitnessConstruction`. [Lean endpoint](JainFirst/Pairwise/GraphCountEndpoint.lean) ·
[Remaining constructions](leftover_plan.md) · [Interactive blueprint](blueprint/index.html).

The complete global cylindrical trace, the actual constant-chord derivatives, and the selected all-arity energy and bubble bounds proved after the revision 32 base are retained. The nonpolar carrier of the global trace is larger than V₀. The actual enlarged polar cover now proves that its incoming torus surjects onto the full trace’s integral H₁. [Proper trace](JainFirst/Pairwise/NativeCylindricalTraceAcceptance.lean) · [Constant-chord derivatives](JainFirst/Pairwise/TrineConstantRegularity.lean) · [Selected energy](JainFirst/Unconditional/Extraction/EnergyArea/SelectedReduction.lean).

Boundary concentration for any fixed smooth Hamiltonian datum now constructs an actual first sphere or disc with original source scales, all jets and exact compact/full energy footprints. A converging family of source-dependent annulus structures has one common smallness threshold. Complete recursive trees and their matching data remain open. [Physical first bubble](JainFirst/HamiltonianFirstBubble.lean) · [Family annuli](JainFirst/BubbleAnnulusFamilyOscillation.lean).

The prescribed mixed-strip ends now have nonlinear exponential estimates for every original jet, with one common positive rate at each fixed small scale. The theorem covers all actual chord pairs and continuation data with prescribed tails and arbitrary compact cores. [Mixed decay](JainFirst/Pairwise/TrineMixedDecayAcceptance.lean).

For the actual three-sphere trine pair, every nonconstant disc on either label costs at least2π for any tame frozen structure, and every nonconstant sphere costs at least4π. Combined with physical first-bubble extraction, this excludes finite-boundary concentration for a fixed datum under a uniform energy bound below2π. [Sharp native bounds](JainFirst/Pairwise/TrineFirstBubbleEnergy.lean).

## Target

Assign a real Euclidean three-vector of norm one to each labelled edge of a finite
bridgeless multigraph, with outgoing sum minus incoming sum zero at every vertex.
The statement includes loops, parallel edges, isolated vertices, empty graphs and
disconnected graphs. [Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean).

## The pairwise proof in Lean

| Manuscript step | Checked result and geometric inputs |
| --- | --- |
| §§2, 6 | A bridgeless graph supplies a conserved, nowhere-zero circulation over F₂(t). Cubic reduction and sphere intersection recover the original multigraph statement. [Polynomial flow](JainFirst/GraphPolynomialFlow.lean) · [Sphere constraints](JainFirst/SphereIntersection.lean) |
| §§3, 5–6 | The two clean-circle caps have equal trine and torus weights. One integral evaluation on open labelled chains gives the exponent of an actual graph strip and descends to its translation class. For finite isolated carriers this constructs the stage count matrix. [Common cap](JainFirst/Pairwise/NativeCommonCircleCoefficients.lean) · [Graph coefficients](JainFirst/Pairwise/NativeGraphStrips.lean) · [Stage counts](JainFirst/Pairwise/NativeGraphModuli.lean) |
| §4 | The enlarged central patch and the original exterior products form an actual open cover. The incoming circle and torus induce integral homology isomorphisms in every degree onto U ∪ Eτ and its lifted equatorial subregion V₀, respectively. The complete proper embedded Lagrangian trace and its actual enlarged polar cover are formalized. The literal incoming torus surjects onto its integral H₁; relative area and Maslov character attachments remain. [Global cover](JainFirst/Pairwise/PlaneHandleGlobalCover.lean) · [Overlap products](JainFirst/Pairwise/PlaneHandleOverlapProducts.lean) · [Native incoming torus](JainFirst/Pairwise/PlaneHandleIncomingLiftHomology.lean) · [Full trace H₁](JainFirst/Pairwise/NativeCylindricalTraceHomology.lean) |
| §5 | The four actual native arc-section derivatives are Fredholm, onto, of index one, and have precisely the nonzero translation kernel. This upstream construction uses exponent 4, sufficiently small weights and 0 < 2ε ≤ π. [Actual arc regularity](JainFirst/Pairwise/TrineArcRegularity.lean) |
| §5 | Every closed actual trine labelled class has area in 2πℤ. Same-ended ordinary strips with a fixed Hamiltonian have congruent energies even when J differs. Every directed same-circle strip with E < 2π has E = 2ε. For a fixed prescribed local datum and sufficiently small scaling, this full window contains exactly two native translation classes. [Literal label restrictions](JainFirst/Pairwise/TrineNativeAreaRestrictions.lean) · [Closed periods](JainFirst/Pairwise/TrineNativeAreaPeriods.lean) · [First energy window](JainFirst/Pairwise/TrineFirstEnergyWindow.lean) |
| §5 | The actual ordinary parameter-dependent quotient has the topology induced by parameter and compactified map. Its fibres identify with the existing ordinary quotient; energy is positive and descends. Adjoining one real parameter raises the Fredholm index by one. Universal regularity and a nonzero translation vector exclude negative ordinary indices. [Native quotient](JainFirst/Floer/ParametricStripModuli.lean) · [Parameter index](JainFirst/Floer/ParametricStripIndex.lean) |
| §5 | Given nonnegative ordinary indices, positive affine energy and degree parity, every finite broken index-one chain from M₊ to M₋ has at most two nonstationary components, with the sole breaking M₊ → m₊ → M₋ and indices (1,0). A compactification with these actual endpoint and broken fibres gives equality of the two weighted endpoint counts. The compactification and finiteness are explicit geometric inputs. [All finite chains](JainFirst/Pairwise/VertexParametricBreakings.lean) · [Native weighted boundary](JainFirst/Pairwise/VertexParametricCount.lean) |
| §5 | For arbitrary compatible trine data with the prescribed odd Hamiltonian, the antipodally transported compatible datum is constructed. Actual strip spaces and their translation quotients are homeomorphic, with equal energy. Fredholm-index, regularity and coefficient transport remain to be attached. [Transported datum](JainFirst/Native/StripAntisymplecticPullback.lean) · [Native reversal](JainFirst/Native/StripReversalBetweenData.lean) · [Trine specialization](JainFirst/Pairwise/TrineOrdinaryReversal.lean) |
| §5 | Differentiating the ordinary Laurent curved square gives commutation with the odd-winding count. The two local units and the scalar reversal relation force the four-generator differential to vanish. The ordinary curved square and the selected parametric compactification remain geometric constructions. [Vertex criterion](JainFirst/Pairwise/VertexWindingCriterion.lean) · [Winding algebra](JainFirst/Pairwise/WindingDeformation.lean) |
| §§5–6 | The actual inserted graph strip has the assembled representative and the common weight ratio. One small scale works at every vertex and the canonical filtered base matrix vanishes. The graph witness requires zero for the full base matrix. [Insertion](JainFirst/Pairwise/GraphNativeInsertion.lean) · [Filtered graph matrix](JainFirst/Pairwise/ScaledTrineGraphCounts.lean) · [Count witness](JainFirst/Pairwise/GraphCountEndpoint.lean) |
| §§3–4, 6 | Ordinary and moving strips satisfy a fixed planar rectangle bound. The signed area of the test-curve collar is bounded uniformly in the round-trip neck length. The end-fibre identifications, compactified moduli and weighted continuation maps remain open. [Moving-strip confinement](JainFirst/Pairwise/NativeContinuationConfinement.lean) · [Planar collar](JainFirst/Floer/ContinuationPlanarCollar.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean) |

For a finite cubic graph with nonempty dart type and the fixed height Hamiltonians, Lean computes the integer Fredholm index difference of two actual strips with the same ordered ends as the Maslov number of their signed square difference. The theorem uses Sobolev exponent 4, sufficiently small positive weights and structures round near the chord graphs. Squaring the determinant makes the boundary phase independent of the orientations of the real frames. The common end contributions cancel directly on the two squares. [Graph-strip index theorem](JainFirst/Floer/V4/PairExistence/RoundGraphCanonicalRelativeIntegerIndex.lean) · [Two-square evaluation](JainFirst/LabelledSquareMaslovEvaluation.lean).

On the product of three 2-spheres, six coordinate hemispheres determine the torus Maslov pairing. For unperturbed block strips with the same ends and tilt parameter 0 < t² < 3, the energy difference is π times the determinant Maslov number. The actual ordinary trine class-area identity and its 2π periods are proved. The remaining ordinary comparison must identify this labelled Maslov pairing with the realized Fredholm indices. Fixed-Hamiltonian continuation area results remain available, but are no longer prerequisites of the vertex comparison. [Hemisphere calculation](JainFirst/EquatorTorusHemisphereFrame.lean) · [Block energy](JainFirst/Native/BlockClosedDeterminantMaslov.lean) · [Trine continuation area](JainFirst/Pairwise/TrineContinuationClassArea.lean).

An auxiliary six-dimensional calculation gives an explicit interpolation from the balanced quadratic endpoint model to a single-factor height model. Its Hamiltonian flow has lower-to-upper endpoint determinant sin κ, independently of the interpolation parameter, and is nondegenerate at both κ = ±ε for 0 < ε < π. This is a finite-dimensional result; attaching the native manifold Hessian, weighted asymptotic operators and relative index remains open. [Endpoint interpolation](JainFirst/Pairwise/TrineHeightInterpolation.lean).

The selected-family small-energy estimates have also been updated from upstream. They control actual selected strips and stable-component windows, including native boundary data and reparametrized energy. Their uniformity does not yet cover the new trine parameter path. [Selected strips](JainFirst/Unconditional/Extraction/SmallEnergy/SelectedStripComplex.lean) · [Selected components](JainFirst/Unconditional/Extraction/SmallEnergy/SelectedComponentComplex.lean).

## Earlier torus-generation proof

Revision 6 gives a more general intersection theorem through finite jets,
torus generation and matrix comparison. Its conditional Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`. [Revision 6 paper](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/torus_generation_route.pdf) ·
[Finite-jet supplement](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/finite_jet_generation.pdf) ·
[Revision 6 blueprint and proof status](blueprint/torus_generation.html).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository root.
The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and Tau Ceti.
The focused audit checks the reduced graph implication, both earlier endpoint
conventions, the filtered vertex and graph counts, the graph-strip index on
the signed square difference, the block energy formula, the surgery core
and the cylindrical estimates.

```sh
lake exe cache get
lake --wfail build +JainFirst.Pairwise:olean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/PairwiseAudit.lean
```

The revision 32 entry is imported by the pairwise aggregate. It retains the
revision 30 and 31 results. Each revision audit checks every declaration
originating in its modules, including private helpers and generated
declarations, against Lean's three standard logical axioms.

```sh
lake --wfail build +JainFirst.Pairwise.Revision32:olean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision30Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision31Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Pairwise/Revision32Audit.lean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/Unconditional/Extraction/SmallEnergy/SmallEnergyAudit.lean
```

The previous proof has a separate focused audit. The public aggregate includes
both endpoints.

```sh
lake --wfail build
lake env lean -j 1 -M12288 -DwarningAsError=true JainFirst/Audit.lean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
```

## Blueprint

The diagram has 400 milestones and 775 dependency arrows. Clicking a milestone
shows its statement, proof status and sources.
[Interactive diagram](blueprint/index.html) · [Reference checks](blueprint/README.md).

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
