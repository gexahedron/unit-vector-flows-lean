# Provenance

- Author: `/root/build_basis`.
- Date: 2026-12-10 (Europe/Berlin).
- Origin: the author's immediately preceding final report to the coordinating agent, preserved verbatim below.
- Task: read-only upstream/source-reuse audit against the current Open proof obligations; no builds, source edits, model consultations or subagents.
- Review state: source-read candidate report; no mathematical or compiler acceptance is asserted.
- This provenance header was added solely at the coordinating agent's request. The report body is unchanged.

---

I found **no inspected external theorem that closes a current native geometric action with all its adapters already available**. The strongest small candidate is the countable-chart-cover action. Fredholm/index and topological assembly already have suitable generic implementations in the project; their remaining work is native attachment.

The audited baseline remains **779 nodes: 615 Formalized, 155 Open, 9 Conditional**. I began at `e161c90c283986c398715aced85a2e2f69f77dda` and finished with main at `b8a70fa9593ce6608692b0c32701b776537c02a9`; the inspected statements, reports, implementations and package pins were unchanged between those commits.

1. **Best candidate: make countable coverage an automatic corollary of the native chart producer.**

   Target: `continuation-analysis--parameter-chart-cover`.

   At the current mathlib pin `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ContinuousMap.instSecondCountableTopology`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean#L86) requires a locally compact, second-countable source and a second-countable target. [`TopologicalSpace.countable_cover_nhds`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Lindelof.lean#L582) extracts a countable subcover from a neighborhood at every point of a Lindelöf space.

   The project already applies precisely this pattern in [`nativeCarrier_secondCountable` and `exists_dense_nativeRegularParameters`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e161c90c283986c398715aced85a2e2f69f77dda/JainFirst/Pairwise/NativeSelectedContinuationRegularityGlobal.lean#L57).

   The relative-family adapters are:

   - Use the subtype of the **original** carrier `(τ, c, u.map)`, with `τ > 0`, inside the product of the real line, the two retained Hilbert parameter spaces and `C(ChordInterval × ChordInterval, Target)`.
   - Obtain second countability by products and subtypes; the compact square supplies the continuous-map instance.
   - Combine the required stages and ordered complete chord pairs using their existing finite carriers.
   - Apply the subcover theorem to the native images of the joint zero charts, retaining each selected chart’s literal map, `τ` and `c`.
   - Leave `τ = 0` to its existing relative boundary-chart obligation.

   **Decisive gate:** the output of `parameter-sections` must give neighborhoods open in this native carrier, with the stated joint zero homeomorphisms. A correspondence of sets alone is insufficient. The existing fixed-ended moving-chart theorem does produce open native neighborhoods, but it does not itself construct the joint geometric-parameter charts.

   Import/version cost is zero. This is worth a small exact-contract proof next; it supplies no new compactness, regularity or section construction and earns no Open-count reduction yet.

2. **Fredholm/nonlinear primitives: reuse the existing geometric-parameter recipes, rather than port another package.**

   The pinned TauCeti commit `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` proves:

   - [`IsFredholm.coprod_of_finiteDimensional`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Fredholm/Stabilization.lean#L56): adding an arbitrary finite-dimensional parameter column preserves Fredholmness.
   - [`index_coprod`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Fredholm/Parametric.lean#L593): with finite-dimensional state kernel and cokernel, the index increases by the parameter dimension. No independence or nonzero-column condition is needed.

   More significantly, the project already has [`moving_geometric_hasFDerivAt`, `moving_geometricDerivative_isFredholm` and `moving_geometricDerivative_index`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e161c90c283986c398715aced85a2e2f69f77dda/JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean#L266). These keep the actual moving tube and frame inside the derivative and freeze the original pair of Hilbert perturbations before adjoining the real neck direction.

   Therefore no external operator theory is missing for the formal implications behind `parameter-fredholm` and `parameter-index`. The unclosed adapters are the actual joint coefficient/readback witnesses and Fredholmness of the **identical frozen native state block**. The source explicitly retains those hypotheses and does not supply the separate cylindrical/Maslov identification. Using an ordinary zero-H operator instead would invalidate the attachment.

   These are source-reuse/deduplication targets for review, not two newly solved geometric actions.

3. **Topological compactification is reusable; a generic quotient shortcut is not.**

   Pinned TauCeti already provides [`exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean#L801). Its inputs are half-open neighborhood models at the designated boundary and open one-dimensional models elsewhere. It constructs a topological half-line atlas with exactly that boundary.

   The project’s [`FaceCollars.exists_compactification`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e161c90c283986c398715aced85a2e2f69f77dda/JainFirst/Unconditional/Gluing/CollarAssembly.lean#L466) already adds compactness, Hausdorffness and the exact convergence relation from finite faces, native collars, local real charts, convergence identities, uniqueness and subsequential compactness. This avoids developing a stronger smooth compactification or an all-arity acceptance bundle.

   It does **not** eliminate the actual homotopy collars, their coverage, finite face carriers or native convergence identities. Those remain the inputs needed for `parameter-boundary-topology`.

   Conversely, TauCeti’s [`instIsManifoldQuotient`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/Instances/Quotient.lean#L227) concerns free **properly discontinuous** actions and a locally homeomorphic orbit projection. Ordinary strip translation is an ℝ-action with positive-dimensional orbits. Its projection is not locally injective before phase slicing. This theorem cannot remove the native phase/quotient work.

   Boundary parity is also insufficient by itself for the weighted boundary identity: two endpoints with unequal units can have even cardinality and nonzero weighted sum. The retained character must give matching endpoint weights, with the original multiplicities.

4. **Newer upstream APIs do not presently justify a dependency upgrade.**

   The inspected TauCeti head was `de90b9f049eeed48e9df3e674da3180b10db207b`, using [Lean 4.37.0-rc1](https://github.com/TauCetiProject/TauCeti/blob/de90b9f049eeed48e9df3e674da3180b10db207b/lean-toolchain) and mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. Inspected mathlib head `b6cd884fa5bf31ef7722f90dc5d10135ab64e6d5` uses [Lean 4.37.0-rc2](https://github.com/leanprover-community/mathlib4/blob/b6cd884fa5bf31ef7722f90dc5d10135ab64e6d5/lean-toolchain).

   New TauCeti [`Boundary/LocalModels`](https://github.com/TauCetiProject/TauCeti/blob/de90b9f049eeed48e9df3e674da3180b10db207b/TauCeti/Geometry/Manifold/Boundary/LocalModels.lean#L369) transports a half-open chart into a closure, but requires continuous recording/projection maps, their inverse identity, and eventual coverage of the closure. That coverage hypothesis contains the native geometric issue; it does not establish it.

   PaperLib head `4573418837ba257bb7b870b5536c64527b803642` remains on Lean 4.36 and the target’s mathlib pin. Its [`exists_implicit_function_continuousOn`](https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Analysis/Calculus/ParametricImplicit.lean#L107) permits an arbitrary topological parameter, but requires a fixed Banach source, continuous partial derivative, an exact base zero and an invertible state derivative there. Weighted source trivializations, phase constraints and the quantitative correction bounds still need their native adapters.

   Its [`exists_uniform_implicit_function`](https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Analysis/Calculus/UniformImplicit.lean#L436) additionally assumes an exact base zero for every index and does not assert continuity across that arbitrary index type. It cannot simply be applied to nonzero pregluing defects as a coherent neck-family theorem. The project already has stronger relevant slice-continuity recipes.

5. **Algebraic end counts cannot replace the missing geometric count identity.**

   I reread the actual implementation at `t4v1/damian_formalizare`, commit `545ebb1a7d4c55299b1f59787a7ff0d4d703af27`. [`transfer_chainMap`](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean#L712) assumes `ChainMapPairs`; [`transfer_homotopy`](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean#L805) assumes `ChainHomotopyPairs`. Those premises are the finite boundary-count equalities sought here. The source explicitly says the geometric compactification/gluing theorems have no Lean statement.

   It uses Lean 4.34.1. Porting the finite algebra would add version/interface work while retaining the decisive geometric premise. The project’s existing one-sided operator-retract route is already weaker than importing a full homology-invariance package.

**Recommendation:** prioritize the countable-cover corollary’s exact native-neighborhood contract. Then audit whether the existing geometric-parameter recipes can close their two downstream actions without adding an attachment obligation elsewhere. Preserve every current weighted section, frame, selected datum, full chord path and boundary multiplicity. This audit supports no immediate status promotion or claimed numerical saving.

No files, builds, caches, copies, commits, pushes, external messages or model consultations were used or created.
