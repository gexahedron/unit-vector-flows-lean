# Independent continuation and topology referee

**Accept the repaired route, with the exact native-chart wording refinement in the JSON.** The latest vertex continuation proposal has already incorporated the four substantive corrections raised during this review. All actual full-family applications remain Open. No canonical files were changed and no Lean compilation was performed.

## Full continuation and parameter scopes

`ContinuationCore.lean:30,75` permits genuine source-length dependence and moving tracks. The ordinary `StripData` embedding at `:44` is a special case. It is correct to move ordinary S/P compactness behind an explicit endpoint-identification/compactification action, and to retain separate actual central continuation extraction and gluing. End-window equality is supporting evidence for a limiting component, not its extraction or compactification.

The corrected Fredholm action names the state derivative at fixed admissible parameter b. This is necessary because `HamiltonianImageContinuationUniversal.lean:53` treats Fredholm state L separately from perturbation derivative B and proves onto L.coprod B. The actual state-index action now covers every required K_b/H_tau,c member, so the parameter-index application does not borrow a formula for only the selected fixed K. Splitting parameter Fredholmness from its index formula is precise. The direct geometric-index arrow into parameter-Fredholmness can now be removed; parameter-index still needs it.

The explicit H_tau,c candidate family and single selector c* fix witness drift. Finite faces keep original K/identity data; infinite-neck compositions are matched buildings of those same pieces, not a finite continuation datum equal to an algebraic composition. After selection every estimate and collar refers to the same H_tau=H_tau,c*.

One refinement remains in the saved proposal snapshot: `continuation-analysis--native-local-zeros` should identify the family of pairs (b,u) with the joint section zero set **preserving b and the literal physical map**, rather than merely assert pointwise fixed-b homeomorphisms. Parameter charts and global selection need that joint correspondence. The JSON gives an exact replacement; it needs no new node.

## Uniform analytic energy correction

The edge_b repair is correct. `ContinuationEnds.lean:156` gives exactly

`energy = geometric area + end(Hplus,input) − end(Hminus,output) − integral(curvature)`.

The new action bounds the combined scalar correction for the actual selected K/H_tau at every required neck length. `ContinuationFamilies.lean:48,80` assumes compact parameter and target sets and one common cylindrical support radius, so it cannot alone cover unbounded round-trip necks. `HamiltonianImageContinuationRoundTrip.lean:150` gives the genuine all-R>1 bound ≤2B for its literal unperturbed interpolation under a global endpoint Hamiltonian gap. `HamiltonianImageContinuationPerturbCurvature.lean:52` identifies the extra finite perturbation curvature. Neither identifies the chosen regular family or supplies its required neck-uniform perturbation control. Keep the actual attachment Open; no additional duplicate curvature task is needed.

## Low-dimensional bubble route and chain maps

The final continuation override now retains trace Maslov evenness. This is required: `CrossBlock/Mass/BubbleCostUpper.lean:87` uses that evenness explicitly before deriving upper-label 2π periods. Monotonicity alone gives no integral factor two.

The chosen no-bubble route now covers fixed K of index at most one and selected H_tau of total expected dimension at most one, with their respective state and state-plus-geometric-parameter operators. Negative-index exclusion uses the corresponding regularity and no compactification premise; it can therefore feed fixed-K index-zero compactness and index-one compactification without a circular justification. This supports full_discs' preservation-only removal of unnecessary continuation first-disc weight tasks. It does not justify deleting ordinary critical first-disc witness fields used for class excision.

Separate full fixed-K index-one compactification and actual continuation gluing are needed for its chain-map identity. Rigid finite counts only construct a finite matrix. Their proposed additions are necessary and distinct from homotopy parameter gluing. The latter remains an actual continuation-specific collar action; no ordinary autonomous collar is promoted into it.

## Topology pruning

The proposed exterior-contractibility prune is valid **because the node is unnecessary**, not because correctly split exterior pieces fail to be contractible. `PlaneHandleExteriorTopology.lean:189,290` proves longitude/signed-piece contractibility; `:296,320` makes the unsplit meridian a disjoint signed union.

The chosen incoming homology proof uses `traceEquatorExteriorSectionEquiv` (`PlaneHandleOverlapProducts.lean:177`) and its explicit real-product deformation (`:148`), as invoked by `PlaneHandleIncomingHomology.lean:77–82`. Local contractibility at `:63–68` belongs to the separate retained local patch. Keep the direct longitude-product/section inputs; keep signed meridian product for the overlap map (`NativeCylindricalTraceHomologyCover.lean:164`); use the actual embedded lift (`PlaneHandleIncomingLiftHomology.lean:99,103`). These replacements preserve the exact maps and remove no needed hypothesis.

The JSON records sixteen source anchors, current proposal hashes, accepted amendments and the remaining exact wording/minimality edits. This is a source referee, not a fresh proof or evidence acceptance.
