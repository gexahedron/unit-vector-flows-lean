# Original graph-disc marked charts and actual sliced regularity

Date: 4 December 2026. Manuscript: R45, §5, `lem:round-disc-regularity`.

This contribution constructs the actual marked nonlinear zero-slice charts on the original vertex and mixed-stage graph branes. Every original Maslov-two evaluation-fibre point has a mark-one representative and one enriched physical section carrying its original conformal quotient chart, actual source reparametrization directions, and onto Fredholm marked derivative of intrinsic index `dim(L)`.

Exactly four existing actions move from Open to Formalized:

| Action | Exact result |
| --- | --- |
| `round-minimal-disc-charts--remaining-marked-quotients` | The nonlinear zero slice charts the original full-class one-marked conformal quotient, with physical map agreement on the entire closed disc. |
| `round-minimal-disc-charts--remaining-sliced-operators` | The derivative of the same nonlinear residual restricted to that same marked slice is Fredholm. |
| `round-minimal-disc-charts--remaining-sliced-index` | That actual marked derivative has index equal to the intrinsic dimension of the original brane. |
| `round-minimal-disc-charts--remaining-slice-onto` | That same actual marked derivative is surjective. |

The full round-disc endpoint, intrinsic evaluation rank, and Hamiltonian-image endpoints remain Open. The full Jain theorem remains conditional on its outstanding geometric constructions.

## Original objects and the same selected data

The public consumers are:

- [`exists_graphVertexNativeFibreMarkedSection_intrinsic`](../../JainFirst/Floer/GraphDiscMarkedIntrinsic.lean).
- [`exists_graphStageNativeFibreMarkedSection_intrinsic`](../../JainFirst/Floer/GraphDiscMarkedIntrinsic.lean).
- [`GraphDiscNativeMarkedSection.marked_regular`](../../JainFirst/Floer/GraphDiscMarkedIntrinsic.lean).

For finite real `q > 2`, the first two theorems quantify over the original `MaslovTwoEvaluationFiber`, using the actual `mixedStageDiscMaslov`, original integral relative class, prescribed boundary point, and original quotient point. They choose a representative with boundary mark one and construct a `GraphDiscNativeMarkedSection` on that representative. They do not require a separate regularity, marked-chart, or weak-recovery premise.

This is existence of one enriched physical section at each original quotient fibre point. It is not a theorem attaching new data to every independently chosen old analytic section or every fixed parametrized representative. Inside the selected record, the representative, completion, tube, physical map and frame, nonlinear residual, derivative, source normalization, and nonlinear zero chart are retained together.

The [`GraphDiscNativeMarkedSection`](../../JainFirst/Floer/GraphDiscNativeMarkedSection.lean) record contains an open partial homeomorphism from the exact zero set of the residual on `normalization.slice.ker` to the original `DiscModuli J 1 B`. Its source is precisely the retained open tube neighborhood. Its value at zero is the supplied original quotient point. Every chart value has a mark-one holomorphic representative whose map agrees with the same physical section on all of `closedDisc`.

## The main constructions

### Constant factors

The constant-disc analysis identifies the kernel of the actual completed CR operator with the original constant totally real tangent plane. The raw identity includes the value and both first-derivative slots. Thus these are actual constant tangent jets in the original source completion.

Appending the actual marked trace to the residual gives an invertible derivative. The Banach inverse function theorem and the explicitly available constant solutions then show that every sufficiently small completed nonlinear zero is exactly the corresponding constant raw jet. This supplies a chart into the original boundary support without assuming a separate nonlinear weak-recovery theorem.

The construction is instantiated for constant trines, antidiagonals, canonical equators, and pairs of equators. Binary products retain the original factor maps and residuals. The same canonical constant equator also has a genuine intrinsic marked evaluation derivative; this is supporting progress toward the separate evaluation-rank action.

Key sources: [constant section record](../../JainFirst/Floer/GraphConstantDiscMarkedSection.lean), [constant construction](../../JainFirst/Floer/GraphConstantDiscMarkedConstruction.lean), [round factors](../../JainFirst/Floer/GraphConstantDiscMarkedRound.lean), [paired constants](../../JainFirst/Floer/GraphConstantDiscMarkedPair.lean), and [equator evaluation](../../JainFirst/Floer/GraphConstantDiscMarkedEquatorEvaluation.lean).

### Actual source automorphisms

The marked slice removes the two source automorphism directions that fix the retained boundary mark. The construction proves the physical raw-jet identities for the fields `1-z²` and `i(1-z)²`; it does not merely select two abstract kernel vectors. The value and both first-derivative slots agree almost everywhere with the physical frame applied to the differential of the original map in these directions.

Finite products, binary products, target transport, and original dart regrouping carry these exact identities along with the same nonlinear section and its normalization. Inactive constant factors contribute zero physical velocities.

Key sources: [physical orbit record](../../JainFirst/Floer/GraphDiscPhysicalOrbit.lean), [finite-product transport](../../JainFirst/Floer/GraphDiscPhysicalOrbitPiSection.lean), and [original regrouping](../../JainFirst/Floer/GraphDiscPhysicalOrbitRegroupSection.lean).

### Active hemispheres and original quotients

For an active hemisphere, the literal native half-Cayley trace is onto on the true sliced kernel. The sliced index is one, so residual plus trace has an invertible derivative. Its local inverse gives a chart on the actual completed nonlinear zero set.

The explicit smooth native return solves the same residual, has the same trace, and lies in the same retained tube. Local inverse uniqueness identifies every small completed zero with this smooth native return in the original source, before reading back its physical map. Pairing with the canonical constant equator gives the actual active edge. Both original darts and both hemispheres are covered; the right-active construction preserves the original physical dart order, and the upper hemisphere uses its correct reciprocal phase.

The vertex and stage assembly then choose each factor once. A common-radius neighborhood lies inside every selected factor neighborhood. Products and literal graph regrouping carry the nonlinear zero charts to the original conformal quotient while preserving the original full class. The original classwise evaluation homeomorphisms prove that every original fibre point is covered. For the fully replaced stage, the original Maslov-two fibre is empty, so the universal statement is vacuous there.

Key sources: [active return](../../JainFirst/Floer/GraphStageDiscActiveMarkedReturn.lean), [active edge constructor](../../JainFirst/Floer/GraphStageDiscActiveMarkedConstruction.lean), [vertex coverage](../../JainFirst/Floer/GraphVertexDiscNativeMarkedCoverage.lean), and [stage coverage](../../JainFirst/Floer/GraphStageDiscNativeMarkedCoverage.lean).

### The actual marked derivative

The final theorem applies to the identical residual and the identical retained slice that charts the original quotient. If the full index is `n+2`, the marked derivative is Fredholm, has index `n`, and is onto. The two removed directions are retained physical source-kernel directions, so restricting the domain does not lose any target image.

The intrinsic consumers identify `n` as `3 * card(V) = dim(L_V)` for the vertex brane and `2 * card(E) = dim(L_s)` for each stage brane. These dimensions refer to the model spaces of the same original graph branes.

## Correspondence with the paper

The reviewed §5 lemma asserts regularity and marked evaluation submersion for products of triangle Lagrangians, equators and antidiagonals, describes the constant-disc kernel, and transports these conclusions under Hamiltonian images with the transported complex structure.

The new constant-kernel and actual marked-chart/sliced-regularity constructions match those geometric objects and clauses. The Lean route supplies explicit completed-source local analysis and product assembly; it is not a line-by-line formalization of the homogeneous regularity theorem cited by the paper. Independent source and scope review found no discrepancy requiring a manuscript correction in this contribution. The manuscript is unchanged.

The separate evaluation claim is not inferred from the topological quotient homeomorphism. The new finite-product intrinsic evaluation theorem still requires intrinsic factor hypotheses. The canonical constant equator supplies one such hypothesis, but generic constant trines and antidiagonals still need their smooth intrinsic support/branes chart bridge on these same selected sections. The broader original-graph endpoint also retains its boundary-frame/state-derivative compatibility and complete Hamiltonian transport obligations.

## Verification and independent review

- **57 additive Lean sources** passed strict local checking with warnings treated as errors.
- The exhaustive [audit](../../JainFirst/Floer/GraphDiscMarkedAudit.lean) covers **56 actual implementation module origins**, **1425 declarations**, including **825 private declarations**, and **262 explicitly required exported heads**.
- Recursive axiom dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`. No new axiom, `sorry`, or admitted proof is used.
- Every final source receipt matches its exact source, direct imports, pinned configuration, log, and five generated artifacts.
- Four source-bound review records cover independent constant-factor, product/source-orbit, active-edge, whole-graph, manuscript, and action-scope review. The implementation authors did not provide the sole review of their own mathematical sources.
- The recorded reachable project dependency frontier has **1082 inherited or replayed modules**, with **17 unchanged ancestor strict replays**. Inherited artifact origins have matching source bytes.

This is not a fresh whole-project or external-dependency rebuild. The inherited frontier and all earlier contributors retain their documented verification boundaries. Exact receipts, logs, the exhaustive axiom inventory, dependency provenance, and independent reviews are linked by the [machine-readable integration evidence](graph-disc-marked.json).

## Integration and remaining work

The contribution incorporates upstream main through `25fd0c3d2800b6ed341b1e7b58f2147bf1f09c8a`, including the concurrent fixed-index-energy and stage-regular-member work. Relative to that main, all pre-existing Lean sources, other workers' claims, manuscript bytes, dependency pins, and frozen graph/layout inputs are preserved. No action or arrow is added or removed. The blueprint has 557 actions and 1184 arrows; the four promotions give 425 Formalized, 128 Open, and 4 Conditional actions. These counts describe the action catalogue, not a percentage of the proof completed.

The next direct paper-near obligation in this lane is intrinsic boundary evaluation on the same constructed graph sections. Complete the constant trine/antidiagonal intrinsic evaluation bridge and the graph-brane regrouping derivative, then attach those results together with the remaining physical frame clauses to the complete endpoint. Hamiltonian images, actual disc-face gluing, collars, and the final finite-count witness retain their separate obligations. Existing analytic and geometric work in parallel lanes remains intact.

The [blueprint postflight](graph-disc-marked.blueprint-postflight.json) records the successful actual frozen rebuild and exact four-status transition, including preserved statements, assumptions, dependencies, other-worker coordination rows, existing Lean sources, and protected source/layout hashes.

Before publication, the [latest-main integration check](graph-disc-marked.latest-main-integration.json) also retained upstream `c7e6691`, including the new incoming planar tube and centre mixed-jet formalizations. These two additions leave all 57 verified contribution sources, their dependency frontier, and the blueprint transition unchanged.
