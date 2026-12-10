# Independent algebra-wrapper referee report

## Provenance and scope

- Referee: internal source-audit agent `/root/simplification_referee_next`.
- Date: 2026-12-10.
- Audited checkout: `/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean`.
- Audited source commit: `b8a70fa9593ce6608692b0c32701b776537c02a9`.
- Inputs: the exact current original records in `blueprint/milestones.json`, their listed Lean sources, and the same selected-height source package.
- Method: independent mathematical reasoning, read-only source inspection, and a separately written in-memory dependency-substitution/cycle check. No author checker scripts reused.
- No builds, build copies, external-model consultations, additional agents, commits, pushes or canonical-file edits were performed. Only this own report is written.
- This is a source/logical reduction assessment, not fresh compiler acceptance and not acceptance of any still-Open geometric producer.

**Verdict: all four proposed cuts are ESTABLISHED as derived algebraic wrappers, provided the explicit rewiring and same-witness readbacks below are retained.** None supplies a new curved boundary identity. The surviving `vertex-zero` action must remain conditional on the actual local-height curved identity after its square-zero wrapper is removed.

## 1. `pair-square` — ESTABLISHED

### Exact original contract

Statement: “For the same selected family P and its prescribed conserved unit circulation f in the chosen characteristic-two field, every canonical native stage differential squares to zero.”

Assumptions: “At the endpoint f is exactly GenericCirculation.circulation G hb in its fixed generic coefficient field. More general field statements must retain the actual compatible unit-weight/potential hypotheses, not arbitrary edge units.”

Its two inputs are `pair-square--curved-identity` and `pair-square--same-family-potential-cancellation`.

### Independent reconstruction

For the unchanged canonical full native stage matrix M_s of the unchanged selected P, curved-identity supplies

`M_s * M_s = (m0_lower + m0_upper) • 1`.

The other input supplies `m0_lower + m0_upper = 0` for exactly that P, those original branes and that circulation, so the right side is zero. Applying the unchanged matrix-to-linear-map construction gives the square-zero equation of `StageCounts.differentialOver`.

This is the actual full-matrix assertion, not an arbitrary abstract differential. `FiniteStageCountEndpoint.lean:32–37` defines `matrixOver` by summing the original exponent weights over the whole `IsolatedStrip` type and defines `differentialOver` from that matrix.

The potential cancellation is explicitly universal in the existing member P, not an existential replacement member. `GraphOrdinaryDiscPotential.lean:34–37` fixes G, incidence enumeration, graph height, F, aL and P together; `boundaryPotentials_generic_cancel:98–107` specializes the actual original `discPotential` evaluations to `GenericCirculation.circulation G hb`. It covers every stage, including the protected empty stage, and every pair of actual boundary evaluation points. The `boundaryStructure_eq_round:44–46` readback retains P itself.

If a curved-identity implementation uses its actual final-time frame presentation, the same source also has `finalFrameBoundaryPotentials_generic_cancel:201`; its exact native brane transport must be used. The wrapper does not authorize replacing an original potential by a formally similar untransported expression.

### Rewire and cost

Replace the `pair-square` dependency in `target` and `cylindrical-comparison` by:

- `pair-square--curved-identity`;
- `pair-square--same-family-potential-cancellation`.

The two original prerequisites survive literally. Curved-identity stays Open; cancellation keeps its existing acceptance.

Adapter cost: substitution of the scalar cancellation into the matrix identity, followed by the standard same-matrix-to-linear-map multiplication readback. There is no new coefficient specialization, source selection, analytic estimate, compactification, or threshold.

## 2. `pair-square--local-height-zero` — ESTABLISHED

### Exact original contract

Statement: “The native four-chord matrix of the same selected height datum S with the compatible inverse incident circulation units has square zero.”

Assumptions: “At the graph endpoint λᵢ = f(incidentᵢ)⁻¹ for the same generic circulation f. The local curved identity itself is valid before imposing potential cancellation; this zero-square claim needs the compatible coefficient hypothesis.”

Its original dependencies include the Open local-height-curvature action and the existing actual-boundary/potential/calibration dependencies listed below.

### Independent reconstruction

Keep `S = F.data aL` exactly. For a fixed graph vertex v define, in the same graph coefficient field,

`f_v i := f (φ v i).val.1`, and `lambda_v i := (f_v i)⁻¹`.

`GenericGraphCirculation.circulation_vertex:90–95` gives the required sum of the three f_v values equal to zero.

`NativeHeightTrineBoundaryPotentials.lean:109–115` proves that both actual original boundary potentials vanish for these inverse units, for every F and its supplied aL. `selectedBoundaryPotentials_inverse_cancel:134–141` states their cancellation directly. Its frozen structures are exactly `(F.data aL).complexStructure.freezeSmooth 0/1`; its original native determinant maps are `trineNativeBoundaryMaslov`. The branes at both sides use the same ambient background: `boundaryBackground_eq_original:69–73` and `boundaryBranes_evaluate:77–82` give the precise readback. Neither F nor aL is reselected, and no partial hemisphere count replaces a complete fibre.

Apply the retained Open `pair-square--local-height-curvature` to this same finite four-chord matrix and substitute the two zero potentials. This produces the exact hSquare consumed downstream. It does not prove that curved identity.

### Rewire and conditional status

The direct consumer is `vertex-zero`. Replace its local-height-zero input by the full original prerequisite set:

- `pair-square--local-height-curvature`;
- `varying-vertex-data--round-time-boundary`;
- `trine-potential`;
- `torus-potential`;
- `weights--characteristic-two`;
- `weights--cubic-sum`;
- `native-hemisphere-weight-calibration`;
- `round-disc-counts--native-height-torus-transport`.

These retain all original inputs without inventing a producer or accepting a count theorem with hSquare hidden.

Also replace `vertex-zero.conditionalOn`’s reference to the removed local-height-zero node. The surviving condition should be the actual curved identity `pair-square--local-height-curvature`, for the same retained S, whole finite native matrix, coefficient units and original boundary potentials. Its evidence should explain that the accepted potential cancellation then supplies hSquare. **Keep vertex-zero Conditional.**

Adapter cost: the explicit original potential/brane readback and scalar-zero substitution. There is no new gluing, selection, scale restriction or geometric theorem.

## 3. `vertex-model` — ESTABLISHED

### Exact original contract

Statement: “The actual native four-chord matrix of the selected symmetric height datum S is zero for the prescribed inverse incident generic-circulation units.”

Assumptions: “Use the same S, complete finite native carriers and original coefficients. Instantiate σ in that same generic field; σ(λᵢ)=λswap(i) follows from the actual incident-value equalities and preservation of inverse. Other graph-edge values need not be fixed.”

The record currently depends on `varying-vertex-data`, `vertex-zero`, characteristic two, the local field automorphism, and its three prescribed incident-value equalities.

### Same selected datum and whole-carrier hypotheses

`NativeHeightFiniteVertex.lean:216–231` is universal in the supplied actual datum D, prescribed-height proof hH, antipodal covariance hρ, factor-swap covariance hP, the full original Fintype of every `IsolatedStrip` fibre, the opposite-degree assertion hParity, the coefficient field, lambda, σ and hσ. Its hSquare is explicitly for that exact matrix.

Use D := the retained `F.data aL`, hH := `F.height aL`, hρ := `F.antipode aL`, and hP := `F.swap aL`. The selected package retains the actual hParity and whole-carrier finiteness: `TrineKleinHilbertHeightSourceGluing.lean:59–84` quantifies over all ordered full native chord pairs, retains hDegree at lines70–73, and retains the conditional cancellation in every characteristic-two field at lines75–84.

Do not call an `exists_trineKleinHilbertHeight_...` selector again to get a new F/aL with an attractive property. The generic `nativeHeightFiniteMatrix_eq_zero` / `nativeHeightFinite_count_eq_zero:236–251` statements specialize to the existing witnesses. The latter covers arbitrary original native chords by the explicit four-chord equivalence; it is not restricted to an enumerated subcarrier.

### Same-field inverse-unit covariance

`GenericGraphCirculation.exists_vertex_involution:113–120` supplies σ as an automorphism of the exact same `Coeff E` containing the original f, together with all three incident-value equalities. `NativeVertexSwapDegrees.lean:34` defines `trineSwapIndex = Equiv.swap 1 2`.

For each i, use inverse preservation:

`σ((f_v i)⁻¹) = (σ(f_v i))⁻¹ = (f_v (trineSwapIndex i))⁻¹`.

At the Units level, apply `Units.ext` and the ring-equivalence inverse identity; split the three Fin 3 cases if needed. This proves precisely the hσ demanded by the source theorem, with no change of field and no requirement that unrelated graph-edge values be fixed. One σ is chosen for the vertex and used for all its matrix entries; do not choose it anew per entry.

The matrix vanishes either by the universal matrix theorem at the same hSquare or by evaluating the existing `vertex-zero` full-fibre conclusion at the four literal chords. This is a specialization of the already represented conditional result.

### Rewire and cost

Replace `vertex-model` in its sole consumer `joint--base-zero` by its original prerequisites:

- `varying-vertex-data`;
- `vertex-zero`;
- `weights--characteristic-two`;
- `weights--local-involution`;
- `weights--fixed-first`;
- `weights--swap-other-two`.

If joint--base-zero is removed in the same change, expand this substitution into target. Every original prerequisite must remain reachable.

Adapter cost: three inverse-unit equalities in the unchanged field, and matrix-entry/full-fibre specialization using the unchanged datum and Fintype. hSquare is still paid by the surviving local curved-identity producer plus accepted potentials. No new native symmetry, regularity, finiteness or coefficient-normalization theorem is needed.

## 4. `joint--base-zero` — ESTABLISHED

### Exact original contract

Statement: “The complete native count matrix at the empty stage of P is zero over the chosen generic circulation field.”

Assumptions: “Use the same P, full isolated-strip fibres and original quotient weights as every other count field.”

This is the canonical native stage count, not an arbitrary StageCounts with an independently assigned exponent.

### Exact same-P product and coefficient transfer

Set the local family `D v := F.data aL` for every vertex, and the global datum to `P.data ∅` without replacing it. The same family's field P.base is sufficient:

- `OrdinaryStage/BaseStage.lean:47–49` proves the literal Hamiltonian-sum premise hH, with additive constant zero.
- `BaseStage:53–56` proves the literal blockwise complex-structure premise hJ.

These are precisely the inputs of `GraphNativeFiniteCount.nativeBaseCounts_matrixOver_zero:55–76`. That theorem works over any chosen field. Its only zero-count premise is

`∀ v a b, ∑ q : IsolatedStrip a b, nativeModuliWeight (fun i => (f (φ v i).val.1)⁻¹) q.val = 0`.

Use the same-field full local conclusions from vertex-zero, specialized as above, to provide this hz for **every** original ordered pair of local native chords. The theorem has no baseZero premise, no hSquare premise, no extra stationary-isolation premise, and no independent product-regularity premise. Its proof uses the actual isolated-fibre homeomorphism, full-sum transport and the already established original graph-weight insertion identity; it preserves tagged full carriers and multiplicities.

`GraphNativeCount.lean:74–87` constructs nativeBaseCounts with datum literally equal to its supplied P and exponent literally `stageIsolatedExponent G φ`. `NativeGraphModuli.lean:75–89` constructs canonicalStageCounts with the identical datum and exponent. Thus the product count is not a new coefficient system or a restricted matrix.

### Arbitrary canonical enumeration readback

The canonical stage builder may have independently supplied Fintype instances on the same full chord and isolated-strip types. That is not a new finiteness obligation. Fintype on a fixed type is subsingleton; replace the instances using their unique equality, or prove equality entrywise by equality of the complete finite sums. The datum remains `P.data ∅` on both sides, so no change of matrix basis or chord endpoint is necessary.

This readback must be recorded explicitly: the theorem supplies zero of nativeBaseCounts, and the target needs zero of the previously supplied canonical stage count. It would be invalid for an arbitrary StageCounts with arbitrary exponent; `canonical-stage-count` supplies the exact exponent attachment required here.

### Rewire and cost

Replace joint--base-zero in its sole consumer target by:

- `ordinary-stage-data`;
- `canonical-stage-count`;
- `product-model--local-zero-transfer`;
- `vertex-zero`;
- `joint--base-hamiltonian`;
- `joint--base-complex-structure`;
- `weights--characteristic-two`;
- `weights--cubic-sum`;
- `weights--local-involution`;
- `weights--fixed-first`;
- `weights--swap-other-two`.

Varying-vertex-data remains reachable through the exact base Hamiltonian/structure actions and vertex-zero's selected data. The old vertex-model input is deliberately expanded, not discarded unpaid.

Adapter cost: instantiate the existing product theorem at the same family member, supply the already derived full local hz, and identify the same-datum canonical finite sums. No new count, product decomposition, compactification, selection, analytic threshold or coefficient field is constructed.

## Combined graph and acceptance checks

I independently expanded these four substitutions in memory. All resulting dependency ids resolve and the graph is acyclic. The resulting inputs of target are:

`final-route`, `ordinary-stage-data`, `ordinary-stage-data--chord-finiteness`, `strip-compactness`, `canonical-stage-count`, `pair-square--curved-identity`, `pair-square--same-family-potential-cancellation`, `joint--base-nonempty`, `product-model--local-zero-transfer`, `vertex-zero`, `joint--base-hamiltonian`, `joint--base-complex-structure`, `weights--characteristic-two`, `weights--cubic-sum`, `weights--local-involution`, `weights--fixed-first`, `weights--swap-other-two`, `joint--edge-comparison`, `joint--final-hamiltonian`.

Retain the exact selected P/F/aL, complete native quotient weights and matrix orientations throughout. Preserve the removed original records and all source/evidence references outside the active graph. Any existing FiniteCountWitness square/baseZero fields are still required; their algebraic construction is now performed at their consumers from these surviving producers, not postulated.

Existing source guard audits name the matrix-zero and product-transfer theorems (`NativeHeightFiniteVertexAudit.lean:15–17`, `GenericFiniteEndpointAudit.lean:19–21`). This report does not promote those guards to a new exhaustive audit or assert any fresh compilation. The reductions are justified by the exact source implications and original contracts; the two curved geometric identities and other existing Open producer obligations remain unpaid until actually proved.
