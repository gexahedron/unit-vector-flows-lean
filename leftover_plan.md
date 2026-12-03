# Remaining formalization of the pairwise proof

Revision 37 keeps the first-sphere height Hamiltonian, the two commuting vertex symmetries and fixed round complex structures at the time boundaries. It transports the complete isolated strip carrier by quotient homeomorphisms, handles ordinary height ends directly, and reduces the normalized minimal-disc completion comparison to explicit polynomial solutions. The actual geometric trace Maslov normalization is now supplied by the latest main.

**The unconditional Lean theorem remains open.** The endpoint is `JainFirst.Pairwise.jainFirstConjecture_of_countWitnesses`. A `CountWitness` contains the stage counts, their square-zero identities, a nonempty base chord type, a zero base matrix, an edge comparison at every insertion, and the final disjoint-pair condition. The algebraic induction and multigraph reduction are proved. The remaining task is to construct these six fields from the actual geometric data.

[Graph endpoint](JainFirst/Pairwise/GraphCountEndpoint.lean) · [Paper](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) · [Blueprint](blueprint/index.html).

## 1. Select the complete regular symmetric height datum

For every $0<\varepsilon<\pi$, the actual first-sphere height datum has four complete native constant chords, with proved flow nondegeneracy and geometric companion freeness. The full stationary nonlinear regularity theorem is retained from revision 36. It chooses a positive weight bound before the compatible perturbation, and applies whenever the structure is round in open neighbourhoods of the four chords. Its actual exponent-four native section has invertible derivative, is Fredholm and surjective, and has index zero.

Revision 37 attaches all-order native asymptotics and `ChordDecayAcceptance` to every actual ordinary height strip under the same local roundness condition. One positive admissible weight interval is chosen before the perturbed datum; the spectral end realizations are genuine, and decay is not an input hypothesis. This closes the ordinary height-tail attachment.

The height-specific frozen-region argument is also completed. For each fixed height, one positive symmetric four-ball radius works for every compatible structure with that Hamiltonian and lies inside the existing disc-free radius. A confined strip has zero energy by the compact simultaneous-Darboux confinement theorem. Hence every nonstationary strip has an open-strip point outside the union. Neither exponential decay nor a supplied class-area-zero identity is required for this exclusion.

[Stationary charts](JainFirst/Pairwise/TrineHeightStationaryLocal.lean) · [Ordinary decay](JainFirst/Pairwise/TrineHeightDecay.lean) · [Native decay acceptance](JainFirst/Pairwise/TrineHeightDecayAcceptance.lean) · [Fixed neighbourhood exit](JainFirst/Pairwise/TrineHeightFrozen.lean).

The remaining selection work is to attach the compact-window/Baire/tail separation for the four companion solutions, the allowed interior-time variations, actual universal surjectivity and relative Sard–Smale, while preserving both symmetries and the fixed round values. This must provide ordinary regularity for all relevant nonstationary strips, together with the actual native chart and quotient coverage used by the count.

`StageCounts.rigid` counts every native isolated translation orbit. Full regular quotient charts identify this carrier with index-one strips: at a nonstationary solution the free translation direction reduces the dimension by one. A selected finite collection of index-one solutions is not sufficient unless it is proved to exhaust the isolated carrier.

## 2. Attach the actual relative index and intrinsic grading

The [actual relative index theorem](JainFirst/Pairwise/TrineSpatialIndexHeightNativePair.lean) gives the Fredholm-index difference for any two actual height strips with the same ordered ends, on a common positive interval of weights. The difference is the native signed determinant Maslov value, and the difference of the physical energies is π times that integer. The tangent-pairing signs at the four height chords are known. Attach the mod-two intersection grading used in the vertex matrix; the separate proper-stage and fixed-boundary cobordism index comparisons are not established by this same-ended theorem.

The new symmetry proof removes a different obligation. Native reversal induces a homeomorphism of the translation quotient and hence a bijection of all isolated orbits. The literal factor swap is the composition of the reversals for $\rho$ and $P\rho$. Its two longitudinal reflections cancel. Once the regular isolated/index-one identification is available, both maps transport the rigid fibres without a separate construction of symmetry-induced weighted Sobolev source and target isomorphisms.

Intrinsic parity remains necessary for the current argument. The ungraded permutation and reversal matrix relations, even together with $D^2=0$, allow a nonzero matrix of the form $P(1+R)$. This abstract weighted-fibre countermodel also accommodates the actual nontrivial coefficient involution: for $t=Y/X$, one has $\sigma(t)=t+1$, and a free pair of unit weights $t,t+1$ has total one. Since $\sigma(X)=X$, multiplying all weights by $X$ gives singleton weights $X$ and free-pair weights $Y,Z$, with $Y+Z=X$. The resulting matrix $X(P+PR)$ is still nonzero and square-zero, and all weights have positive formal degree. Thus freeness of the combined reversal alone does not force the extra cross-circle matching to vanish. The countermodel concerns these algebraic inputs; it makes no assertion that its fibres arise from holomorphic strips. The actual grading supplies the needed geometric exclusion.

[Orientation signs](JainFirst/Pairwise/TrineHeightOrientation.lean) · [Isolated reversal](JainFirst/Native/StripReversalIsolated.lean) · [Height symmetries](JainFirst/Pairwise/TrineHeightIsolatedSymmetries.lean) · [Index stability](JainFirst/Native/StripAnalysis/StripJetCompactPotentialIndex.lean).

## 3. Realize the fixed round minimal-disc charts and quotient

The existing exhaustive classification covers every parametrized Maslov-two triangle disc by a rotated cyclic Möbius model. It supplies regular weak charts, weak implicit branches, the physical weak equation, boundary bootstrap and local uniqueness. The torus discs are explicit coordinate hemispheres. Only these minimal discs, their products with constant factors, and their Hamiltonian transports are required.

The endpoint can choose a marked representative. The existing collision/mark normalization puts the collision at zero and the boundary mark at one, reducing the native analytic construction to normalized affine trine representatives. Target rotations and the fixed cyclic coordinate permutations carry the resulting model. There is no need to prove a general Möbius-composition theorem on completed Sobolev sources merely to choose this representative.

Revision 37 supplies the missing linear completion and slice analysis for that model. Every weak kernel field has a global smooth representative, obtained from the scalar polynomial classification and inverse holomorphic shear, and therefore belongs to the literal native raw-jet completion. The native kernel has real dimension five. The two actual source fields are the disc derivative applied to $1-z^2$ and $i(1-z)^2$, with the correct trine scale $1/\sqrt3$. They fix the boundary mark and give a bounded center-contact slice of codimension two. Source recovery preserves the actual equation and marked evaluation; the sliced kernel has dimension three and evaluation on it is bijective.

The reverse-completion argument uses polynomial right-solutions, ordinary polynomial $L^p$ density, closedness of the native image and inclusion of the entire weak kernel. It applies for finite exponent $q>2$. Thus the native readout is onto the whole weak boundary space of the affine model. The actual Cartesian residual on the original native source and target is surjective and Fredholm of index five. Its restriction to the bounded marked source slice is surjective and Fredholm of index three, and satisfies `SingleEvaluationAcceptance`.

[Weak classification](JainFirst/PaperFaithful/Pearl2/RegTrineParamModels.lean) · [Native kernel](JainFirst/Native/CompactDiscTrineKernel.lean) · [Native slice](JainFirst/Native/CompactDiscTrineSlice.lean) · [Polynomial completion](JainFirst/Native/CompactDiscPolynomialCompletion.lean) · [Actual residual regularity](JainFirst/Native/CompactDiscTrineRegularity.lean).

The actual classwise quotient topology is now attached independently for the fixed round product structure. For each exact diagonal Maslov-two class, `triangleClassEvaluationHomeomorph` identifies the existing one-marked native quotient with the trine by its literal evaluation `DiscModuli.eval 0`. Its inverse is the quotient class of a continuously rotated reference disc, chosen using the existing $\mathrm{SO}(3)$ coordinates. Joint map-and-mark evaluation and the exhaustive classification supply the two inverse laws and continuity. No continuous choice of Möbius normalization is used. [Actual quotient evaluation](JainFirst/Native/TrineDiscEvaluationHomeomorph.lean).

The remaining geometric work is the actual smooth nonlinear native tubular realization and physical derivative/frame identification, the local regular chart and one-marked evaluation in the physical tangent space, and their compatibility with the proved quotient homeomorphism for gluing. The linear `SingleEvaluationAcceptance` statement does not itself construct `DiscEndpointAcceptance`: the latter requires $C^\infty$ tube data and pointwise identities at all relevant base points, whereas the existing weak charts expose $C^1$ regularity. Carry the resulting charts through products and the prescribed Hamiltonian transports.

A concrete next construction is to transport the existing weak $C^1$ chart through the proved native/weak equivalence, then upgrade its explicit defining-map flattening to the required smooth order. The existing finite-dimensional formula is
\[
g(z,v)=v+R(z)\bigl(m(b(z)+v)-m(b(z))-Dm(b(z))v\bigr),
\]
where $m$ defines the boundary submanifold and $R(z)$ is a right inverse of its derivative along the reference map $b$. It has identity fibre derivative at zero; a uniform finite-dimensional inverse supplies the tube, and its derivative supplies the frame. The smooth Sobolev composition and all-base physical residual identities still have to be proved. This is a proposed attachment using the explicit chart already present, not a completed native endpoint. [Boundary flattening](JainFirst/DiscSobolevBoundaryChart.lean).

General boundary-compatible smoothing, a general homogeneous bundle-multiplier theorem, arbitrary varying-disc transversality and a general source-composition theory are not additional requirements of this route.

## 4. Construct low-dimensional compactifications and collars

For fixed ends, the relative index–area formula makes energy constant at each index. There are finitely many end pairs, so this gives the finite bounds needed for the unfiltered ordinary counts. It does not assert an energy bound below $2\pi$.

At regular ordinary data, every nonstationary strip component has index at least one, because translation gives a nonzero kernel vector. A stationary component has index zero. Discs contribute at least two index units and spheres at least four. Thus index-one quotients are compact without bubbling or breaking. In index two, the only disc face is a Maslov-two disc on a stationary strip. Its one-marked evaluation is the submersion furnished by the fixed round disc chart. Broken strips match the discrete chord set. These are the incidence constraints needed in the active low-dimensional construction.

The actual compactification must retain ordered principal levels, source parameters, complete energies, complete labelled classes, component indices and contractions of unstable constant components. Existing first-bubble extraction, small-energy and no-neck results provide substantial inputs. The stationary-strip/disc nodal gluing, broken-strip gluing, right inverses, corrections, uniqueness, smooth collars and collar coverage must still be constructed.

Actual continuous sewing along an entire common Hamiltonian chord already adds the labelled classes and multiplies the graph weights. The graph-stage labelled retractions are constructed. Latest main also derives the required physical cut controls from inverse-Hamiltonian-flow slice-width estimates on connected necks and ordered growing body comparisons. The middle chord is recovered from the actual limiting end and body comparison. It remains to derive those width and growing-window hypotheses for every designated compactified end and to construct the collars. The cut-control theorem is not a compactification or gluing theorem.

[Boundary interface](JainFirst/NativeInterface/V2/Boundary.lean) · [First bubble](JainFirst/HamiltonianFirstBubble.lean) · [No neck](JainFirst/HamiltonianStripNoNeck.lean) · [Physical cut controls](JainFirst/Floer/HamiltonianBreakPhysicalCuts.lean) · [Graph breaking weights](JainFirst/Pairwise/NativeGraphBreakRetracts.lean).

## 5. Attach the integral symmetry weights and complete finite counts

The actual finite round triangle potential vanishes for inverse circulation weights, including its version over a commutative characteristic-two ring. The universal domain

$$\mathcal R=\mathbb F_2[X,Y,(XY(X+Y))^{-1}]$$

and its involution and finite-sum specializations are already constructed. The remaining coefficient work is to attach the integral label characters, their actual symmetry covariance and one universal unit endpoint gauge to the complete isolated carrier.

The geometric class transformations are now proved. The source-square mapping cone has injective boundary in degree two; exchanging the two longitudinal ends negates the signed square class, including the full end chords. Naturality gives $[r_\rho u]=-\rho_*[u]$. This identity descends to the native translation quotient and every isolated orbit. Double reversal gives the literal $P_*[u]$ class action.

Supply the actual degree-character transformations and common integral closed-class comparison. They must produce a unit-valued reversal scalar and the scalar followed by the coefficient involution for the factor swap over $\mathcal R$. A field-valued endpoint gauge, or an identity after a potentially noninjective specialization, does not supply the universal adapter.

The existing free-involution cancellation and semilinear matrix algebra then apply. The actual complete finite matrix shape and curved-square identity remain geometric consequences of the regular compactification and gluing above. For split vertex data, index additivity singles out one nonstationary factor; the stationary inverse handles the inactive factors. Attach the existing native insertion and unit weight comparison to these unrestricted counts and use the same matrices in every graph-stage identity.

[Signed source reflection](JainFirst/Floer/SignedSquareReflection.lean) · [Actual class action](JainFirst/Native/StripReversalClass.lean) · [Universal ring](JainFirst/Pairwise/UniversalTrineCoefficients.lean) · [Scalar cancellation](JainFirst/Pairwise/InvolutiveScalarCounts.lean) · [Semilinear cancellation](JainFirst/Pairwise/SemilinearVertexCancellation.lean) · [Native insertion](JainFirst/Pairwise/GraphNativeInsertion.lean).

## 6. Complete the weighted edge comparison and continuation

The actual smooth proper Lagrangian trace, its polar completion, incoming homology and relative-$H_2$ surjection are constructed. Latest main computes the actual determinant winding on all four incoming hemispheres and proves

$$\omega=\pi\mu,\qquad \operatorname{im}\mu=2\mathbb Z.$$

Its geometric half-Maslov character is an additive integer homomorphism, and an actual smooth trace-boundary hemisphere realizes Maslov index two. This smooth representative is not asserted holomorphic for arbitrary later Floer data. The old incoming-winding normalization obligation is closed.

The new companion defines the unit-valued character $\zeta^{\mu/2}$ on the whole relative group. Its incoming torus restriction is $\zeta$ raised to the sum of all four integral hemisphere coordinates. Hemispheres have coefficient $\zeta$ and ambient factor spheres coefficient $\zeta^2$. The exact area image $2\pi\mathbb Z$ follows from the same character. A separately constructed area exponent is unnecessary.

The restrictions on both actual sphere ends now agree with their prescribed characters. Each is the normalized integral sphere degree evaluated at `q = ζ²`. This uses the actual Hamiltonian pair isomorphism for the completed outgoing sphere, including its caps and poles. Simultaneous compact-stage transversality, native final-frame carrier transport and its endpoint weight gauge are also available; instantiate them on the actual three end embeddings.

[Geometric monotonicity](JainFirst/Pairwise/NativeCylindricalTraceMonotonicity.lean) · [Trace coefficients](JainFirst/Pairwise/NativeCylindricalTraceCharacters.lean) · [Sphere-end identification](JainFirst/Pairwise/SphereEndHamiltonianIdentification.lean) · [Sphere-end character restrictions](JainFirst/Pairwise/NativeCylindricalTraceSphereCoefficient.lean) · [Actual strip transport](JainFirst/Pairwise/HamiltonianImageStripCarriers.lean) · [Weight transport](JainFirst/Pairwise/HamiltonianImageStripWeights.lean).

Realize the two planar test curves, their regular split end data and the diagonal end-fibre identifications. Prove the weighted cross-block identity, continuation maps and inverse homotopies on the actual compactified moduli. Attach the ordinary end estimates to genuine `ContinuationStrip` and inverse-homotopy families. Revision 37 proves ordinary height-strip decay; it does not silently identify that carrier with continuation solutions.

The planar common-window and long-neck collar estimates are available. The continuation energy identity uses continuous end limits and a supplied geometric area limit, not the new height exponential estimate. Diagonal square-zero uses the compact end complexes. Cross-block and continuation/homotopy disc bubbles are excluded by principal indices, so a separate disc potential on the noncompact trace is not required.

[Planar confinement](JainFirst/Pairwise/NativeContinuationConfinement.lean) · [Planar fibre rigidity](JainFirst/Pairwise/NativePlanarRigidity.lean) · [Continuation energy](JainFirst/Floer/ContinuationEnergy.lean) · [Collar area](JainFirst/Floer/ContinuationPlanarCollar.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean).

## Blueprint scope

The revision-37 active diagram has exactly 227 prerequisites of the full-proof node and 484 arrows. The 212 other catalogue records are preserved separately. The four newly archived prerequisites are symmetry-specific weighted operator conjugacy, the independent trace area-exponent construction, compact-family interpolation coercivity and the balanced-to-height interpolation gap. Ordinary height decay and class-area zero are also removed from frozen-region exit, and exponential height decay is removed from the continuation energy identity.

All 439 catalogue records and the unchanged original snapshot remain accounted for. Status counts are not estimates of the proportion of work completed. The active closure retains the genuine nonlinear, compactification, gluing and coefficient obligations described above.
