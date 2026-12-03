# Remaining formalization of the pairwise proof

Revision 41 proves the exact native first-height energy–degree identity, complete base-product Laurent assembly, and actual topological translation-quotient charts. It retains the existing generic circulation and the same integer Laurent field. The latest upstream additions through `64febc1`, the published upper-disc package `8139a49`, controlled-complement package `514d52a`, and published conditional lower retained-main class package `fa9bafb` are retained with their stated scope.

**The unconditional Lean theorem remains open.** The endpoint `JainFirst.Pairwise.jainFirstConjecture_of_genericLaurentCountWitnesses` takes `GenericLaurentCountWitnessConstruction`. The graph induction and multigraph reductions are proved; the remaining task is to construct its six geometric witness fields consistently.

[Current endpoint](JainFirst/Pairwise/GenericLaurentEndpoint.lean) · [Paper](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) · [Active blueprint](blueprint/index.html).

## 1. Select the symmetric regular vertex datum and attach its analytic quotient

The first-sphere height has four actual nondegenerate full chords. Stationary native sections are regular, ordinary height strips have all-order exponential tails, and finite energy with local exactness forces a nonstationary strip to leave the frozen neighbourhoods. The actual first-height nonlinear derivative has the prescribed absolute parity `0,1,1,0` on one interval of weights chosen after fixing the compatible datum but before every chord pair and strip, including stationary strips.

The remaining genericity argument must attach separating interior points for the four companion solutions, the allowed localized variations, actual universal surjectivity and relative Sard–Smale, preserving both symmetries and fixed round values. Minimal-disc charts are not a prerequisite for selecting these strip data; they are used later in bubbling and gluing.

Revision 41 constructs a phase from the actual continuous translation action at every nonstationary native strip. `exists_actualStripPhaseQuotientChart_atEveryOrbit` gives an open chart on the entire original quotient, and the local version works inside any prescribed native open neighbourhood. No phase or coverage certificate is supplied. This closes the topological phase/nearby-orbit step.

The phase is only asserted continuous in the map parameter. It must still be identified with the zero set of the actual completed Sobolev section and a smooth translation slice. With actual regularity and the nonzero translation vector, that identification must show that **every** isolated native orbit is an index-one strip. An index-filtered or selected collection is insufficient. This analytic bridge is needed for the local parity restriction and compactification; the product transfer no longer needs it separately.

[Actual phase quotient](JainFirst/Native/StripActualPhaseQuotient.lean) · [First-height parity](JainFirst/Pairwise/TrineHeightParityAcceptance.lean) · [Frozen neighbourhood exit](JainFirst/Pairwise/TrineHeightFrozen.lean).

## 2. Prove bounded-energy finiteness and the local compactified square

The canonical native integer evaluation now computes area on every closed labelled class. For any prescribed first-height datum with `0 < ε < π`, the entire native fixed-ended quotient satisfies

```text
E(q) = 2π ℓ(q) + C_xy.
```

This is a proved identity for the actual chosen degree, not an assumed estimate or a new grading. It needs no symmetry, regularity, index or total-finiteness premise. Nonnegative energy proves that the degrees are bounded below. `nativeHeightIsolatedDegree_support` then needs only finiteness of the complete isolated carrier in every bounded-energy window to obtain finite degree fibres.

That finiteness remains a geometric obligation. Ambient compactness alone does not establish it: isolated points can accumulate at a nonisolated point or at a boundary stratum. Complete regular quotient coverage and the low-dimensional compactified boundary analysis must apply to the same full carrier.

The complete symmetry operations are already proved. Actual antipodal reversal freely pairs the entire paired-end fibre and cancels its Laurent count. Actual factor swap gives the complete semilinear identity. The remaining local square-zero identity must come from the finite index-two boundary, actual minimal-disc terms, collars and gluing. Combine the actual parity/shape, fixed-end semilinear unit relations and the ordinary square for this same complete count. The checked four-generator algebra then forces every local coefficient to vanish.

[Exact area and degree](JainFirst/Pairwise/NativeVertexDegreeArea.lean) · [Actual height support](JainFirst/Pairwise/NativeHeightDegreeSupport.lean) · [Complete reversal](JainFirst/Pairwise/NativeHeightCompletedReversal.lean) · [Complete swap](JainFirst/Pairwise/NativeHeightLaurentSwap.lean).

## 3. Use the completed base-product construction

There is no remaining geometric product-carrier identification task. The existing `narySplitInactiveRigidEquiv` already classifies the entire actual isolated product carrier. Revision 41 attaches that result to the complete Laurent families.

The finite sector index records the active vertex, equality of the inactive ends, and openness of their fixed stationary points. These conditions depend only on the vertex and endpoints. Each sector contributes its whole active-factor fibre or nothing; no subset of moving strips is selected.

`nativeBaseLaurentCounts` constructs the actual complete `LaurentStageCounts G ∅` from split data, finite local chord types and local support. It derives the support of the actual graph degree. `nativeBaseLaurentCounts_matrix_zero` transfers complete local vanishing to the canonical graph matrix. The base square is then algebraic.

Thus the base stage needs no separate graph-scale energy estimate, bounded-energy compactification, product regularity/index-one argument, stationary-isolation theorem or end-order transpose. All remaining analytic count work for the base is confined to the vertex problem in Sections 1–2. The generic circulation, completed edge units `f_e T⁻¹` and single field `K((T))` are unchanged.

[Complete native product](JainFirst/Pairwise/GraphNativeLaurentCount.lean) · [Finite summable families](JainFirst/Pairwise/FiniteLaurentFamilies.lean) · [Completed insertion](JainFirst/Pairwise/GraphCompletedInsertion.lean).

## 4. Finish the required disc endpoints and compactification/gluing

The standalone fixed-round trine `DiscEndpointAcceptance` is fully proved upstream for every finite `q > 2` and every actual point. It uses one physical off-shell chart, actual native quotient, fixed/sliced indices `5/3`, and lifted kernel evaluation. These are no longer open obligations.

For a moving trine with one constant equator, upstream now supplies the literal product raw-jet domain and tube, the actual constant-equator native operator and its Fredholm/surjectivity calculation, direct-sum transport, and `exists_roundTrineDiscEquatorNativeMarkedChart`. The final update also proves the actual equator inverse-vertical frame and its two-sided round tangent norm bounds, the literal product tangent frame, and the Fredholm/onto direct-sum identity on the actual marked restriction. `exists_roundTrineDiscEquatorNativeMarkedChart` uses the exact native sliced product zero set and the same trine chart, with normalized mark one and full closed-disc physical readback. The old product zero-source mismatch is closed.

The full product `DiscEndpointAcceptance` still requires these proved frame, norm and sliced-operator pieces to be attached to one common native tube with the physical CR identity, exact moved boundary tangents, source-automorphism raw jets, and lifted evaluation on the same sliced kernel. Moving hemisphere endpoints, further required factors, prescribed Hamiltonian transports and global pair selection also remain. None of these is supplied by a quotient homeomorphism alone.

Complete low-dimensional compactification still needs the required boundary-bubble/end-profile extraction, local index restrictions on all broken/bubbled strata, limiting principal-class identification and gluing collars. Both lower- and upper-first-disc excision are already proved on the actual selected subsequences: the entire signed strip class is the explicit filled-complement class plus the positive true extracted disc class, and arbitrary commutative unit-monomial weights multiply exactly, including the Laurent factor. The upper proof uses the genuine half-turn with both full end chords reversed; its integral reversal-chain corrections cancel on same-ended class differences.

For every prescribed positive distance tolerance and normalized neck threshold, the lower seam and filled complement can be chosen together with that exact full class split, with fixed cut radii beyond the threshold before the eventual strip index. The same seam stays uniformly within the tolerance of the original strip, and the same complement does so on the entire closed rectangle exterior. The whole end chords, opposite boundary trace and protected inner core are retained. The radii and witnesses may depend on the tolerance and threshold.

The lower retained-main class implication is proved. It takes actual `u_n` and `v` for the same strip data and full Hamiltonian chord paths, convergence of the rescaled maps to the true lower holomorphic disc `d`, a finite boundary-node limit, and exact matching of that node with `v`. It also assumes uniform convergence to `v` on the compactified square away from the node, including both full tails, and explicit rectangular-annular image control near the node. After choosing the neck threshold, the large-radius theorem gives the same controlled complement. The proof makes it uniformly close to `v` and constructs a label-preserving homotopy fixing both whole end chords. It yields the eventual identity `u_n.class = v.class +` the positive actual lower-disc label class. Neither the desired class identity nor class convergence is an input.

The upper retained-main class implication is also proved under the corresponding explicit geometric controls at the original upper boundary. The genuine holomorphic half-turn preserves the physical disc orientation, reverses both full chord paths, and transports the actual node, compact-square away and rectangular-neck hypotheses to the lower theorem. The signed reversal-chain terms cancel between the two same-ended actual strips, giving the positive original upper disc class. This result has passed fresh source-aware strict replay and its exhaustive standard-axiom audit.

Keep `capped-weights` Partial. Derive the compact-square away-node/full-tail convergence, rectangular-neck image controls and exact node matching on the actual extracted subsequences. The complex-body plus uniform-tail bridge remains an ignored draft, rather than a checked way to discharge the square-convergence hypothesis. Extend the retained-main argument to multiple-bubble, combined breaking/bubbling and moving-data branches. Attach the chosen coefficient end formulas and full compactification/gluing collars on those same subsequences. The filled complement is a continuous comparison map; the proof constructs its homotopy to the actual main strip, not a Floer equation for the filled map. Derive the square and continuation identities coefficient by coefficient from the complete compactified boundaries.

[Standalone trine endpoint](JainFirst/Floer/RoundTrineDiscEndpointAcceptance.lean) · [Literal marked product](JainFirst/Floer/RoundDiscProductTrineEquatorNativeMarked.lean) · [Lower first-disc weights](JainFirst/Pairwise/NativeGraphBoundaryDiscSplitWeights.lean).

The published [upper-disc package](https://github.com/gexahedron/unit-vector-flows-lean/commit/8139a492e33b397974be057dc487f69ef78372b1) consists of the [physical half-turn](JainFirst/Floer/StripHalfTurn.lean), [signed class correction](JainFirst/Floer/SignedSquareHalfTurn.lean), [global upper class](JainFirst/Floer/NativeStripUpperBoundaryScaleGlobalDiscClass.lean), [actual first-disc witness](JainFirst/Floer/NativePhysicalUpperDiscClassWitness.lean), [upper monomial split](JainFirst/Pairwise/NativeGraphUpperBoundaryDiscSplitWeights.lean) and [exhaustive audit](JainFirst/Pairwise/NativeGraphUpperBoundaryDiscSplitWeightsAudit.lean). The published [controlled-complement package](https://github.com/gexahedron/unit-vector-flows-lean/commit/514d52a913719ea798233ea7be713c3569b3ba82) supplies the [same-witness lower metric theorem](JainFirst/Floer/NativeStripBoundaryScaleControlledComplement.lean) and [its audit](JainFirst/Floer/NativeStripBoundaryScaleControlledComplementAudit.lean). The published [conditional lower main-class package](https://github.com/gexahedron/unit-vector-flows-lean/commit/fa9bafb) proves [large-radius control](JainFirst/Floer/NativeStripBoundaryScaleControlledComplementLargeRadius.lean) and the [conditional actual main-class theorem](JainFirst/Floer/NativeStripBoundaryDiscMainComponent.lean), with [large-radius](JainFirst/Floer/NativeStripBoundaryScaleControlledComplementLargeRadiusAudit.lean) and [main-class](JainFirst/Floer/NativeStripBoundaryDiscMainComponentAudit.lean) exhaustive audits.

## 5. Finish proper-stage support and the cylindrical comparison

The actual simultaneous-image selection is now instantiated for every ordinary compact graph stage and the literal selected outgoing sphere. One height Hamiltonian gives nondegenerate endpoint equations on their actual smooth parametrizations and finite chord carriers, including the full outgoing support and unchanged factors. The prescribed end complex structures are retained, and the same full Hamiltonian flow gives the actual outgoing strip and complete isolated-orbit final-frame transports. Any required end Lagrangian/nondegenerate-pair/spectral package and continuation between independently chosen stage data remain separate. This does not assert finiteness of a whole rigid-strip carrier.

Proper graph stages already have actual compatible-core nonlinear sections, Fredholm derivatives, nonzero weighted translation kernels and linear index-minus-one slices on their stated common weight interval. Their full native topological quotient charts now follow from the general phase construction. Actual smooth analytic quotient attachment, regularity and local gluing index balance remain necessary. The same-ended native complex frames and geometric relative Maslov loop are now constructed; an operator-index comparison is a separate assertion.

The degree/area attachment is now complete for the native first-height vertex problem, and base graph support follows by product assembly. The remaining support work concerns proper stages, transported labels and continuation families, including nonconstant chords or the exact Hamiltonian change to an intersection picture. For cylindrical comparisons use the fixed-boundary curvature estimate and bounded planar collar correction; the lower ambient cylinder is a coefficient label, not a Lagrangian.

The latest zero-H cylindrical package constructs the genuine nonlinear weighted section, exact Fréchet derivative, physical nonzero translation kernel and normalized bounded slice without supplied decay, frame or first-jet bounds. Its hypotheses include smooth Lagrangian embeddings, transverse actual ends and distinct planar end values in the literal plane × spheres target. It permits time-dependent structures. Its positive rate is chosen **after the selected strip**, before the smaller weights; it is not a family-uniform rate theorem.

For that setting, pointwise all-order decay, actual frame derivative control and the physical weighted translation field are no longer gaps. Fredholmness and surjectivity of that same cylindrical derivative, family estimates where needed, smooth analytic quotient identification, compactness, inverse-homotopy tails and gluing remain. Do not infer generic regularity or a whole-family bound from a selected-strip certificate.

The independent-data continuation development already provides exact ends, bounded curvature costs, finite compact-core Hamiltonian variations and the actual parameter sections on their stated physical budget. Its boundary rescaling results do not yet establish derivative convergence at a real-axis normalization. Finish the complete Laurent chain maps and inverse homotopy, the actual triangular two-ended complex and its block identifications. These supply each `replaceEdge` field; the two-block algebra is already checked over the Laurent field.

[Actual cylindrical kernel](JainFirst/Pairwise/CobordismFixedBoundaryActualKernelCertificate.lean) · [Relative native Maslov loop](JainFirst/Pairwise/MixedStageRelativeNativeMaslovLoop.lean) · [Continuation class/area](JainFirst/Pairwise/HamiltonianImageContinuationClassArea.lean).

## 6. Assemble the same six witness fields

Use one consistent family of actual complete stage matrices to construct:

1. `stage`: actual data, finite chords, the actual exponent map and Laurent support;
2. `square`: the complete differential squares to zero;
3. `baseNonempty`: the base generator type is nonempty;
4. `baseZero`: the complete base differential is zero;
5. `replaceEdge`: every proper insertion has the required two-ended comparison;
6. `finalHamiltonian`: the final disjoint-pair condition.

At the base, use the proved product constructor and local zero counts; no independent graph-scale compactification is needed for its zero matrix or square. The proper-stage and continuation identities remain necessary elsewhere. The active blueprint has 209 nodes and 446 arrows, exactly the full-proof prerequisite closure. Its 234 archived records and full 443-record catalogue preserve the other formalizations. All six fields remain to be assembled consistently; node counts are not estimates of mathematical work remaining.
