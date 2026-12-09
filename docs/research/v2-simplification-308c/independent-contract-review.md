# Independent contract and mathematical review

Reviewer: independent `formal_reuse` agent. Date: 9 December 2026.

Baseline reviewed: `3367d65f2473ad7ed8255f26ec801dfd400715b0`.
Scope: the additive proof-reduction modules, their relationship to the original native-count endpoint, and the revised manuscript. This review does not modify the manuscript, peer Lean sources, blueprint statements or action statuses.

## Current acceptance boundary

**Mathematical/source-contract review of all six implementation modules: pass.** The new implications preserve the original ordinary stage counts and their full native carriers. They do not prove existence of the native geometric count witnesses. The auxiliary comparison certificate explicitly retains the extra operators and four one-sided retracts needed when cylindrical end data are selected independently.

**Compiler/axiom evidence: pending independent examination of final source-bound receipts.** Reading a Lean proof is not a compiler receipt. The source review below does not promote an Open geometric construction or assert a completed formal proof of Jain's conjecture.

**Manuscript review: pending final manuscript handoff.** Its eventual verdict will distinguish the main intersection/flow conclusion from any stronger cohomology claim requiring additional square-zero results.

## 1. Original native-count contract

The original `StageCounts G s` retains an actual `StripData`, the entire `HamiltonianChord datum G.vertexConstraint (edgeStage s)` carrier with its finiteness instance, every complete `IsolatedStrip x y` carrier with its finiteness instance, and the integral exponent map on those actual strips. The matrix reader is a finite sum over that complete carrier. It is not a finite subcarrier, abstract graph matrix or supplied desired zero count.

Both `RawFiniteCountWitness` and `RetractedFiniteCountWitness` retain that exact `StageCounts` field at every stage. Their base carrier is `(stage ∅).Gen`; their `baseZero` concerns the matrix read from `(stage ∅)` using the supplied circulation; their terminal Hamiltonian condition concerns the datum of the same `stage Finset.univ`. No separate base or final witness is selected inside the endpoint proof.

The generic construction predicates continue to use `GenericCirculation.circulation G hb`, with the same finite loopless cubic graph quantifiers and `Nonempty E` hypothesis. The final conjecture theorem uses the original cubic reduction and handles the empty-edge case separately. The one-variable coefficient simplification discussed in the manuscript is not asserted to have been connected to this unchanged generic-field endpoint by these modules.

## 2. Reviewed implementation modules

### `RawStripExactness`

The existing property `TwoBlockAcyclicity.Acyclic d` is the inclusion `ker d ⊆ range d`; its definition contains no square-zero assertion. The new lower-, upper- and total-space lemmas correctly use only

\[
 d_Ua+ad_W=0.
\]

For a dW-kernel vector w this makes a(w) a dU-kernel vector. A dU-primitive gives a total kernel vector, whose total primitive projects to a primitive of w. In the opposite direction, a total primitive of `(u,0)` has a dW-kernel second component; a dW-primitive z lets one correct the first component by subtracting a(z). This is sufficient without subtracting a whole total boundary whose closure would demand D²=0.

`EdgeComparison.torus_acyclic_of_cross` combines these lemmas with the existing `ChainRetract.acyclic`. The latter also has no square hypothesis. The proof uses two intertwining identities and the one homotopy `Id = pi + dh + hd` in the required direction.

### `RawFiniteStageCountEndpoint`

`RawFiniteCountWitness` removes the all-stage `square` field and retains every other native input of `FiniteCountWitness`. Its base contradiction uses the constant-one vector on the nonempty original generator carrier. Its stage induction invokes the new square-free edge implication. The terminal argument uses emptiness of the entire actual final chord carrier under the unchanged final-Hamiltonian condition.

`FiniteCountWitness.toRawFiniteCountWitness` forgets only `square`. `RawFiniteCountWitness.withSquare` reinstates the original interface on exactly the same data when the missing square statements are supplied. Neither conversion alters carriers, coefficients, datum, exponents or edge maps.

### `RawGenericFiniteEndpoint`

The final theorem is conditional on `RawGenericFiniteCountWitnessConstruction`. It does not construct that proposition. The bridge from the older construction is a literal forgetful conversion. The graph reduction, field and graph circulation are unchanged.

### `RetractedEdgeComparison`

This addresses the actual independently selected Q-end data, avoiding an unnecessary demand to turn the native Q-triangle into a strict triangle on independently selected P-end spaces. In the sphere-upper case, its four supplied retracts have the correct directions:

| Field | Type | Consequence for `E(d) := ker d ⊆ range d` |
|---|---|---|
| `sphereIncoming` | `ChainRetract dU s` | `E(s) → E(dU)` |
| `sphereOutgoing` | `ChainRetract dO s` | `E(s) → E(dO)` |
| `cylinder` | `ChainRetract (triangular dU a dW) dO` | `E(dO) → E(triangular dU a dW)` |
| `torusIncoming` | `ChainRetract t dW` | `E(dW) → E(t)` |

The cross identity and the first three implications give E(dW), and the fourth gives E(t). The sphere-lower constructor exchanges the two positions of the triangular operator and uses the correct upper-space lemma. `ChainRetract.refl` and the embedding of the old strict `EdgeComparison` use the identity maps and zero homotopy; this is a special case, not a purported strictification theorem.

The certificate's auxiliary spaces and operators are algebraic parameters. The module states honestly that a geometric application must instantiate them by the actual selected incoming/outgoing native counts and instantiate the maps and homotopies by the original finite weighted continuation counts. It does not assert such provenance merely by naming the fields.

### `RetractedFiniteStageCountEndpoint`

This endpoint retains the same native ordinary-stage contract and replaces the strict edge certificate by the preceding auxiliary one. It proves the same geometric intersection implication. Its generic theorem is again conditional on existence of the complete witness, including the four actual retracts at each replacement.

The distinction is essential: a pair of intertwining maps by itself cannot transfer the primitive property. The new certificate includes exactly the needed one-sided homotopies. No additional unproved strictification is hidden in the endpoint statement.

### `OneDiagonalVertexCancellation`

The original generator order is `(M₊, m₊, M₋, m₋)` with input columns. After the same-circle entries vanish, the `(0,0)` entry of D² is `s₄s₂`. The factor swap sends the maximum-to-maximum coefficient s₂ to s₄ semilinearly. Antipodal reversal sends s₂ to s₃ and s₄ to s₁, up to endpoint units. These are precisely the explicit hypotheses in the new theorem.

Over an integral domain, `s₂s₄=0` together with `s₄=b·σ(s₂)`, a unit b and injective σ forces both s₂ and s₄ to vanish. The two reversal unit relations then give s₃=s₁=0. The complete matrix is therefore zero. The proof does not assume the full matrix square-zero identity.

The local geometric diagonal boundary identity, the original same-circle cancellation and matrix shape, and the three coefficient relations must still be attached to the same actual finite native count. This module constructs none of those geometric objects. It narrows the needed local index-two compactification to the selected M₊-to-M₊ fibre; it does not eliminate local disc gluing.

## 3. Analytic independence from ordinary stage squares

The actual native `selected_incoming_offDiagonalIdentity` theorem was inspected at the baseline source. It takes the retained member regularity and its actual cross-block compactification and proves the literal off-diagonal matrix identity. No ordinary square, disc potential or ordinary disc-collar premise occurs. Its once-selected final theorem supplies both inputs on the same retained member.

The existing ordinary whole isolated-fibre finiteness and continuation endpoint compactness use the rigid index-one strata. They do not depend on the ordinary index-two compactifications with disc faces. The intended fixed-continuation intertwiner uses state index one; the intended one-parameter homotopy uses fixed state index zero. Their bubble remainders have negative expected dimension. The actual relative class, index and regularity attachments remain necessary and largely Open; ordinary-stage disc gluing is not needed to glue configurations which have been excluded.

Both moving-cylinder and compact independent-data round trips remain in the analytic contract. Compact round-trip data and curvature estimates exist in `NativeRelativeContinuationCompact`, `NativeRelativeContinuationCompactRelative`, `NativeRelativeContinuationSectionCompact` and their curvature files. A counted compact round-trip homotopy is not inferred from that data-level existence.

The proposed reduction removes the need to establish all ordinary-stage square-zero and curved boundary identities for the main graph implication. The ordinary index-two disc-collar branch can be restricted to the local trine fibre needed by the one-diagonal calculation. The following still remain at the full required scope: ordinary finite rigid carriers, all endpoint regularity, Maslov/area and bubble positivity, continuation extraction and class/energy conservation, actual moving-boundary index attachments, cross-block broken-strip compactification, continuation collars and counted one-sided retracts.

## 4. Audit and build evidence to be recorded

The contribution manifest lists six implementation roots and `V2ProofReductionAudit` as the audit root. Its origin scan examines declarations from every owned implementation module, including generated/private declarations, and rejects recursive axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

The final evidence review must additionally check the presence and declaration kinds of the required public heads, exact source hashes, strict warning settings, the six fresh implementation elaborations and the audit elaboration. A successful dependency cache restore alone does not establish those checks.

This section will be updated only after the actual source-bound build and audit records are available.

## 5. Final manuscript review

Pending stable manuscript handoff. Required checks are:

* all ordinary/global objects used before square-zero are called strip-count operators, and the primitive property is defined explicitly;
* the independent compact endpoint comparisons retain the appropriate one-sided retracts, as well as the moving-cylinder one;
* the local one-diagonal identity uses the same chosen native datum, carrier, weights and symmetry relations;
* the universal localization is specialized only before inverting arbitrary nonzero polynomials; fraction-field descent does not assert a generally nonexistent map from the whole fraction field to every specialized coefficient field;
* the main intersection/flow argument does not infer nonzero cohomology without the extra square-zero theorem;
* any nondisplaceability statement transports the primitive property to the actual Hamiltonian image and uses emptiness of its actual chord carrier;
* no Open analytic construction is presented as completed Lean formalization.
