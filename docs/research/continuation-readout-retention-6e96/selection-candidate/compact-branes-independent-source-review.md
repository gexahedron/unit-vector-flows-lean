# Independent source review: compact named-brane readout retention

**SOURCE/API/MATHEMATICS REVIEW: PASS. UNCOMPILED; NO KERNEL ACCEPTANCE.**

## Exact source binding

Reviewed candidate:
[NativeSelectedContinuationRegularityReadoutBranes.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/4b2cb6680c76af5f5339f8ae7c7fc306d844c5c0/docs/research/continuation-readout-retention-6e96/selection-candidate/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutBranes.lean).

- Candidate commit: `4b2cb6680c76af5f5339f8ae7c7fc306d844c5c0`.
- Candidate SHA-256: `ebb5bbf702c0f750f195c42aad005a5ec84bfd60929906e8631fa006937f2a0b`; 190 lines.
- Original production API revision: `12c328d9fde7d002071c04dbacc8672493899ad8`.
- Original source: `JainFirst/Pairwise/NativeSelectedContinuationRegularityBranes.lean`.
- Original SHA-256: `6b3d2326c35b99b446a2a444ab8b0e95aac94f69d10290386cc0ae27caa972e7`.
- Stronger compact constructor and chart-property APIs: the frozen research sources at `feb57f942cde3a9e2825a4074706e3d4eaa96a40`, identical to their reviewed source bytes at `4cdfecc4448a6d5a30b767b5b721bef5b0369f7c`.
- Compact constructor SHA-256: `a548f373dc90208b3f71d56d8b736dc2a13b56cb4133fe523c4b2d1846c1ea78`.
- Chart-property source SHA-256: `b3d080a90137f217a65d20aa3653fd7323d0886a7748267071166ef59d199b55`.
- Geometry source SHA-256: `96bf677a5c3d8b59cbdf6219caba769300e261fdd8169c73a74b5236eb1328f0`.

The candidate and original files were independently re-read from immutable
GitHub sources. Their hashes match the published manifests. This review used
source reads and mechanical text comparison only; Lean was not invoked.

## Complete original-contract comparison

Both complete theorem blocks were compared, including their proof bodies.
After removing only the intended same-chart geometry addition and renaming the
stronger producer/predicate back to the original names, each block is identical
to its original modulo whitespace.

For the constructor, the only added conclusion is
`Nonempty (ChartReadoutGeometry incl C)`, conjoined under the existing
existential binder for C. The proof replaces the original compact producer with
its geometry-retaining counterpart; every subsequent proof line is unchanged.

For the residual theorem, `NativeRegularAt` becomes
`NativeRegularAtWithChart` with
`Property C := Nonempty (ChartReadoutGeometry incl C)`.
The residual producer receives that property and invokes the strengthened
constructor. Removing precisely that argument and predicate strengthening
recovers the original statement and proof.

Consequently all original premises and quantifier order are preserved:

- Both named branes, their boundaryless models, smooth carrier structures, and Lagrangian embedding proofs.
- The same continuation family, support equalities, whole positive and negative Hamiltonian chord paths, and centre parameter.
- The same actual centre solution and its equation, endpoint, boundary, smoothness, and finite-energy data.
- The original weight, both spectral gaps and spectral realizations, the centre end jets, and the all-parameter/all-native-solution end-jet premise.
- In the residual statement, every native solution of each full original endpoint fibre, with no energy, index, local-cover, or regular-member restriction.

No new assumption about a bounded frame transition, coordinate derivative,
surjectivity, selected chart, or selected parameter is introduced.

## Named-brane and support casts

The proof performs exactly the original support substitutions. It forms the
same smooth embeddings j0 and j1 and proves the same embedding-brane and range
identities. The new input and output chord records retain their literal
`.val` paths; only membership proofs are transported.

The centre solution u' has exactly u.map, u.atInput, u.atOutput, u.smooth,
u.equation, and u.finiteEnergy. Its two side-membership proofs are transported
along the same range equalities. The reverse transport v' used for hAllEnd
likewise keeps every queried native map and its analytical data unchanged.

After the stronger compact producer returns, the original
`dsimp only [input', output', u']` and
`rw [hLowRange, hHighRange, hLowBrane, hHighBrane]`
act on the whole existential proposition. They transport the chart and its
dependent geometry certificate together. The proof never extracts a weaker
chart and then chooses an unrelated geometry witness.

The inclusion is exactly the sphere-product inclusion for D used by the frozen
compact geometry constructor. Feature, ambient space, fibre, and Jet agree
definitionally with that constructor's types. The conclusion remains indexed
by the same original family, weight, branes, and full endpoint paths.

## Implicit instances and the added local finite-dimensionality proof

The original local normed-space and proper-space constructions are retained
under distinct local names. The one additional instance proves
`FiniteDimensional ℝ Feature` from the existing finite product and
`ContinuousLinearMap.finiteDimensional` for Fibre →L[ℝ] Ambient.
The frozen compact constructor already uses this same proof pattern.

This is a local derived instance, not a theorem premise. The source still has
only the original D and Fintype D assumptions at that level. It supplies the
finite-dimensional feature instance required by ChartReadoutGeometry; the
original ProperSpace Jet proof remains intact.

The public import chain exposes the geometry structure, the strengthened
compact producer, the property-preserving residual theorem, and the existing
section/support APIs. No concrete missing declaration, implicit-type mismatch,
or additional-hypothesis blocker was found during this source/API review.
Elaboration of the candidate remains untested.

## Same C and x through Sard selection

The strengthened constructor supplies geometry before the Sard/Baire argument.
The frozen local theorem
`RetainedNativeChart.exists_localRegularParameters_withChartProperty`
takes one C and one hProperty : Property C. Its regularity witness is explicitly

`⟨C, hProperty, q.1, ...⟩`.

Thus the chart certificate and actual off-centre state q.1 share the very same
C binder. The property is retained alongside state-domain membership,
core membership, physical map equality, section zero, Fredholmness, the
original index comparison, and surjectivity of the actual state derivative.

The global and residual property theorems propagate that same local witness
over the full original native carrier. This adapter invokes those theorems
directly with the geometry property. It does not merely pair an old
NativeRegularAt witness with a second existential chart.

At a resulting solution, the retained core and map equality allow
ChartReadoutGeometry.atNativeSolution to use the end-jet theorem for that same
represented native solution. This is the relevant bridge to the regional
readout and actual off-centre derivative results; a centre-only physical bound
is not substituted.

## Scope of the result and next integration step

This adapter addresses the named-brane transport step and the full-carrier
residual regularity step. It does not enrich an arbitrary previously fixed
weak NativeRegularAt witness, and it makes no parameter choice itself.

The ordinary, compact physical/final, incoming, and selected-compact family
wrappers must next strengthen their predicates while preserving their original
spectral, end-jet, and endpoint-finiteness derivations. The moving branch is a
separate coordinated task. The final paper-family predicate should combine the
nine strengthened cases before its one existing common-parameter selection.
The stored families, selected end members, weight, and prescribed open set or
ball remain fixed. An already selected weak parameter is not reselected.

Every stronger family predicate should expose a forgetful theorem applying
`NativeRegularAtWithChart.toNativeRegularAt` at the same chart/state and same
parameter. This preserves compatibility with the original weaker consumers.

No production source, workflow, contribution manifest, paper, or blueprint
status was changed for this review. No compiler, fresh gate, axiom audit, or
completed sliced-inverse theorem is claimed.
