# Independent contract and mathematical review

Reviewer: independent `formal_reuse` agent. Date: 9 December 2026.

Baseline reviewed: `3367d65f2473ad7ed8255f26ec801dfd400715b0`.
Scope: the additive proof-reduction modules, their relationship to the original native-count endpoint, and the revised manuscript. This review does not modify the manuscript, peer Lean sources, blueprint statements or action statuses.

## Current acceptance boundary

**Mathematical/source-contract review of all eight implementation modules: pass.** The new implications preserve the original ordinary stage counts and their full native carriers. They do not prove existence of the native geometric count witnesses. The auxiliary comparison certificate explicitly retains the extra operators and four one-sided retracts needed when cylindrical end data are selected independently. The final two modules also construct the actual graph circulation in the one-variable rational function field and connect that circulation to the conditional native-count endpoint.

**Compiler/axiom evidence: pending independent examination of final source-bound receipts.** Reading a Lean proof is not a compiler receipt. The source review below does not promote an Open geometric construction or assert a completed formal proof of Jain's conjecture.

**Manuscript mathematical/scope review: pass** for SHA256 `387b015c4528682a4d1fe6ff971907e8432ec27c01fe2713d4ae070904a5f310`. The main intersection and flow conclusions use the explicitly defined primitive property. The text does not infer nonzero cohomology for arbitrary operators without square-zero. This source review does not certify the PDF build.

## 1. Original native-count contract

The original `StageCounts G s` retains an actual `StripData`, the entire `HamiltonianChord datum G.vertexConstraint (edgeStage s)` carrier with its finiteness instance, every complete `IsolatedStrip x y` carrier with its finiteness instance, and the integral exponent map on those actual strips. The matrix reader is a finite sum over that complete carrier. It is not a finite subcarrier, abstract graph matrix or supplied desired zero count.

Both `RawFiniteCountWitness` and `RetractedFiniteCountWitness` retain that exact `StageCounts` field at every stage. Their base carrier is `(stage ∅).Gen`; their `baseZero` concerns the matrix read from `(stage ∅)` using the supplied circulation; their terminal Hamiltonian condition concerns the datum of the same `stage Finset.univ`. No separate base or final witness is selected inside the endpoint proof.

The generic construction predicates continue to use `GenericCirculation.circulation G hb`, with the same finite loopless cubic graph quantifiers and `Nonempty E` hypothesis. The additional rational construction predicate uses `RationalCirculation.circulation G hb`, which is now constructed from the graph in this contribution. Both final conjecture theorems use the original cubic reduction and handle the empty-edge case separately. The rational endpoint remains conditional on constructing the actual native finite counts and retracted comparisons for that circulation; no scalar-change theorem for Floer homology is assumed.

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

### `RationalGraphCirculation`

The coefficient vectors are the existing `GenericCirculation.binaryCirculation G hb`, obtained by choice from the proved graph theorem `G.exists_circulation_at_edge`. That theorem constructs a circulation over any ring using a path avoiding the chosen edge; its value on that edge is one and its divergence is zero. Consequently the new adapter assumes no abstract table of already-conserved graph weights.

`indexedBinary` reindexes both the vector index and edge index with the same `Fintype.equivFin E`. `PolynomialCirculation.rationalEncoded` uses distinct exponents indexed by this finite ordinal. The coefficient at the chosen edge's exponent is one, so the resulting polynomial, and its image in `RatFunc (ZMod 2)`, are nonzero. `Units.mk0` therefore gives actual unit values on every edge.

The private additive polynomial encoding transports the original divergence equation. `circulation_conserved` proves the literal graph divergence equation, and `circulation_vertex` converts it to the incident triple sum using the original incidence convention and characteristic two. There is no invocation of `exists_vertex_involution` or of an automorphism of the rational function field. The geometric universal local calculation remains the separate source of vertex cancellation after specialization.

### `RationalRetractedFiniteEndpoint`

`RationalRetractedFiniteCountWitnessConstruction` names the remaining construction for the actual preceding circulation, with the original finite loopless cubic graph quantifiers. Its endpoint theorem uses the original `jainFirst_of_small`, cubic reduction and `sphereIntersection_iff`. In the nonempty-edge case it applies the supplied `RetractedFiniteCountWitness.intersection`; in the empty-edge case it supplies the vacuous flow.

The conclusion is a conditional theorem about Jain's conjecture. The hypothesis still contains the original complete native stage counts, base zero count and all actual retracted edge comparisons. Neither the generic nor the rational endpoint is a construction of those data.

## 3. Analytic independence from ordinary stage squares

The actual native `selected_incoming_offDiagonalIdentity` theorem was inspected at the baseline source. It takes the retained member regularity and its actual cross-block compactification and proves the literal off-diagonal matrix identity. No ordinary square, disc potential or ordinary disc-collar premise occurs. Its once-selected final theorem supplies both inputs on the same retained member.

The existing ordinary whole isolated-fibre finiteness and continuation endpoint compactness use the rigid index-one strata. They do not depend on the ordinary index-two compactifications with disc faces. The intended fixed-continuation intertwiner uses state index one; the intended one-parameter homotopy uses fixed state index zero. Their bubble remainders have negative expected dimension. The actual relative class, index and regularity attachments remain necessary and largely Open; ordinary-stage disc gluing is not needed to glue configurations which have been excluded.

Both moving-cylinder and compact independent-data round trips remain in the analytic contract. Compact round-trip data and curvature estimates exist in `NativeRelativeContinuationCompact`, `NativeRelativeContinuationCompactRelative`, `NativeRelativeContinuationSectionCompact` and their curvature files. A counted compact round-trip homotopy is not inferred from that data-level existence.

The proposed reduction removes the need to establish all ordinary-stage square-zero and curved boundary identities for the main graph implication. The ordinary index-two disc-collar branch can be restricted to the local trine fibre needed by the one-diagonal calculation. The following still remain at the full required scope: ordinary finite rigid carriers, all endpoint regularity, Maslov/area and bubble positivity, continuation extraction and class/energy conservation, actual moving-boundary index attachments, cross-block broken-strip compactification, continuation collars and counted one-sided retracts.

## 4. Audit and build evidence

The contribution manifest lists eight implementation roots and `V2ProofReductionAudit` as the audit root. Its origin scan examines declarations from every owned implementation module, including generated/private declarations, and rejects recursive axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

The audit additionally requires direct public and `import all` imports of each owner. Its explicit inventory contains 36 public heads: 23 theorems, 10 definitions and 3 inductives. It rejects duplicates and checks each head's public export, non-private name, exact originating module and actual declaration kind. It therefore cannot replace the main implications by unchecked opaque/axiom declarations while preserving the apparent audit inventory.

**Compiler evidence remains pending.** The final evidence review must check exact source hashes, strict warning settings, all eight fresh implementation elaborations and the audit elaboration. A successful dependency cache restore alone does not establish those checks. This section will be updated after the actual source-bound build and audit records are available.

The following source hashes identify the reviewed snapshots, independently of any later compiler claim:

| Source under `JainFirst/Pairwise/` | SHA256 |
|---|---|
| `RawStripExactness.lean` | `c7be99646baf624a155cdfe64d4bd95847db3167b16b80a671a8bc88091a9e51` |
| `RawFiniteStageCountEndpoint.lean` | `8c76ce02715d869232be24b7644efcc0f46dfe2c8ce9ceb3a4f20ea326da9663` |
| `RawGenericFiniteEndpoint.lean` | `be5720586a28af53fd9e40a2ce278dd06bb1e13e31b0f9a96296b1c501452f4d` |
| `RetractedEdgeComparison.lean` | `a6267e24181cae9dde99a3d579d43afd6ec438a76a2522c0ad34dca8e1602c91` |
| `RetractedFiniteStageCountEndpoint.lean` | `ae5becdf28e9aed6b4c85a442ea43da68e00004a7bf101b35dd75ecb6f0d9b3a` |
| `OneDiagonalVertexCancellation.lean` | `68b2801675f5e29706c3e08fee82a1dce9125077311930a4303022d5686f9bc1` |
| `RationalGraphCirculation.lean` | `23010795de0585346a355eba22f2ca8bfce76c350e2a8d5712af7b90ce2341a8` |
| `RationalRetractedFiniteEndpoint.lean` | `0f565eee5f9331a34f7b8b1f1bb83d132f6f41eda668133a3acee55dbf9c829b` |
| `V2ProofReductionAudit.lean` | `49cac7a9ca25c10779f21006285aa263f83e295f2d721c21a47d2a96ed88c974` |

The contribution manifest snapshot has SHA256 `cc618bcc905150bdd7c9b971a87fb0661f9fb621590142572eba055c2fc637d5`. Its acceptance field explicitly says compiler evidence is pending; updating that administrative field after a successful run does not alter the reviewed theorem sources.

## 5. Final manuscript review

The revised source explicitly defines strip-count operators and `ker d ⊆ im d`, then proves the elementary transport lemma using only intertwining maps and the displayed one-sided homotopy. The triangular argument proves the needed implication in both orders of the negative ends, directly on primitives. Its calculation never treats `im d` as a subspace of `ker d` without an additional square-zero statement.

The compact fixed-boundary comparisons and the moving-boundary comparison are both retained. Independent endpoint data are compared by their compact maps and one-sided homotopies, and Hamiltonian transport is stated for either boundary. The proof does not identify independently selected P and Q count matrices by fiat. It retains the outgoing Hamiltonian image of the sphere-type end as well. This matches the extra four-retract interface now present in Lean.

The continuation index budget is sufficient for the stated reduction: the intertwiner boundary has state index one, so a Maslov-two bubble leaves index minus one; the homotopy boundary has state index zero and one parameter, so a bubble leaves expected dimension minus one. For the ordinary cross-block index-two boundary, the exterior generators lie in distinct end fibres. A bubbled limit would have nonpositive total retained-strip index, while the actual matched chain must contain a nonstationary regular level of positive index. These arguments remove disc boundary faces in these particular moduli; they do not dispense with bubble extraction, positive area, index additivity or regularity.

The local diagonal is consistently the M₊-to-M₊ fibre. Its disc case retains a matched principal chain of total index zero; regularity and the translation vector make every level stationary. Contracting redundant stationary levels leaves one Maslov-two disc on a boundary of the stationary chord. The original boundary structures and point constraints are retained, and local disc gluing remains explicitly invoked. The resulting single scalar identity gives `s₄s₂=0`. The maximum swap gives `s₄=βσ(s₂)`, and antipodal reversal gives the two minimum coefficients. Those exact relations force the full local matrix to vanish over the integral domain.

The universal coefficient argument uses the localization `F₂[a,b,a⁻¹,b⁻¹,(a+b)⁻¹]`, whose only inverted factors remain nonzero under the intended triple evaluation. All geometry and complete finite strip sets are chosen before evaluating coefficients. The finite sum identity therefore specializes directly. The manuscript makes no invalid claim that the entire fraction field specializes to every target field. If a Lean analytic interface requires field coefficients, the existing injective map to the fraction field can instead be used to prove vanishing there and descend the same finite matrix before specialization; this is an implementation option, not an additional paper hypothesis.

The final argument starts from a zero operator on a nonzero product module and therefore a failure of the primitive property. Edge replacement transfers that failure forward. A hypothetical disjoint Hamiltonian image has zero unperturbed chord module; the retained Hamiltonian and compact comparisons transfer its primitive property back to the terminal stage, giving the contradiction. This proves precisely the stated intersection and Hamiltonian nondisplaceability implications without using an unestablished Floer homology quotient.

Three wording clarifications requested by this review were incorporated: continuation identities are called intertwining identities; symmetry maps carry full chord paths to transformed paths; and the local diagonal bubble argument explicitly handles a matched principal chain before disc gluing. The checked manuscript SHA256 is recorded above. The source does not claim the Open analytic constructions are completed Lean theorems.

### Primary-reference spot checks

* [Robbin–Salamon, *The spectral flow and the Maslov index*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/robbsala1.pdf), Remark 7.45, printed page 31: the mod-two index is described by the oriented relative intersection sign. This supports the paper's grading citation.
* [Khovanov–Seidel, *Quivers and Floer cohomology*](https://arxiv.org/pdf/math/0006056), proof of Lemma 5.14, printed page 55: the symplectic symmetry identifies the linearized kernels and cokernels. The revised manuscript gives its own signed conjugacy identity for antipodal reversal; it does not present the exact-case lemma as a theorem about this nonexact pair.
* [Biran–Cornea, *Lagrangian cobordism. I*](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf), Lemma 4.4.1, printed pages 312–314, gives the test-curve projection geometry and triangular structure. Their full Floer statement has uniform-monotonicity hypotheses. The revised paper uses that geometry and proves the smaller raw-operator implication with its own relative weights. Remark 7.1.1, printed page 336, describes finite coefficients and specialization under the null fundamental-group-image hypothesis, which the simply connected ambient products satisfy.

## 6. Safe dependency alignment and remaining construction boundary

The active target should cite the rational retracted conditional endpoint and its actual construction predicate. The stage-square prerequisite is no longer needed. Removing the target-to-`pair-square` and `cylindrical-comparison`-to-`pair-square` edges mechanically disconnects six old records in the reviewed graph: `pair-square`, its curved-identity and same-family-potential-cancellation children, `antidiagonal-maslov`, `edge-curvature`, and `edge-curvature--no-index-two`. If archived, their full original records and statuses should be retained; this arithmetic alone does not justify deleting Maslov or bubble-positivity facts still used by a different native consumer.

The cylinder and joint edge-comparison contracts should expose the actual selected auxiliary Q operators, the cross relation and four concrete one-sided retracts. Their native counts, weights, compact endpoint transports and moving homotopy remain construction obligations. The new algebraic conditional endpoint is not evidence that these producers are complete.

Index-two ordinary-stage disc applications may be narrowed to the selected local S problem and its one diagonal. Shared finiteness, index, extraction and continuation helpers must retain their independently required scope. In particular, a proved theorem whose native contract covers only proper ordinary stages cannot be silently relabelled as a proof for S. Conversely, an already proved broader theorem may supply the narrower application when the actual local instance lies in its domain. Open actions should remain Open until the required original carrier and selected datum are constructed; narrowing a statement is not a new proof receipt.

The reduction is consequently substantial but conditional at a precise place: it avoids every ordinary-stage full square and their disc-gluing applications, all global graph-field automorphisms, and strictification of independently selected endpoint operators. It still needs the actual local M₊ diagonal compactification with minimal-disc gluing, native finite weighted counts, ordinary and continuation regularity and compactness, cross-block broken-strip collars, and counted one-sided compact/moving retractions on the same selected data.
