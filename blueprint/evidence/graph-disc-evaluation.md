# Original graph-disc intrinsic marked evaluation

Date: 5 December 2026. Manuscript: R45, §5, `lem:round-disc-regularity`.

This contribution constructs the literal local intrinsic boundary-evaluation derivative and proves its surjectivity on the actual marked sliced CR kernel for every original native Maslov-two evaluation-fibre point of the vertex and mixed-stage graph branes. The representative, full integral class, original conformal quotient point, physical section, nonlinear residual, source normalization and evaluation are retained together.

Exactly one existing action moves from Open to Formalized:

| Action | Exact result |
| --- | --- |
| `round-minimal-disc-charts--remaining-evaluation-rank` | The derivative of the literal intrinsic boundary evaluation is onto on the kernel of the same selected section's actual marked sliced CR derivative. |

The complete graph-product endpoint, required physical endpoint regroupings and Hamiltonian-image endpoints remain Open. This packet does not complete the whole round-disc regularity lemma or the unconditional Jain theorem.

## The final original-fibre theorems

The public consumers are [`exists_graphVertexNativeFibreEvaluatedSection_intrinsic`](../../JainFirst/Floer/GraphDiscNativeEvaluationIntrinsic.lean) and [`exists_graphStageNativeFibreEvaluatedSection_intrinsic`](../../JainFirst/Floer/GraphDiscNativeEvaluationIntrinsic.lean).

For a finite graph with its original cubic incidence enumeration and finite Sobolev exponent `q > 2`, each theorem quantifies over the original `MaslovTwoEvaluationFiber`, with its actual `mixedStageDiscMaslov`, prescribed original boundary point, full integral relative class and original marked conformal quotient point. It constructs a mark-one representative of that same quotient point and one enriched `GraphDiscNativeMarkedSection`.

The section retains its actual completed source, open neighbourhood, nonlinear physical map, physical frame, nonlinear CR residual, full derivative, normalization, physical source-orbit vectors and original marked zero chart. Its full index is the intrinsic dimension of the original brane plus two. The existing `GraphDiscNativeMarkedSection.marked_regular` theorem applies to this exact section, giving the actual sliced derivative's Fredholmness, index equal to the intrinsic brane dimension, and surjectivity.

The new result supplies intrinsic evaluation on that same sliced source. If `A` denotes the actual sliced CR derivative and `E` the literal evaluation in the original brane chart, it proves

\[
\forall v\in E_L,\quad \exists x,\quad A x=0\quad\text{and}\quad DE(0)x=v,
\]

where `E_L` is the model space of the original brane atlas. These are coupled existence theorems. They do not assert that any independently chosen earlier section automatically has the retained coordinate formulas.

## Literal evaluation and its actual derivative

[`GraphDiscNativeEvaluation`](../../JainFirst/Floer/GraphDiscNativeEvaluation.lean) records an open neighbourhood of zero, a centre in the original intrinsic boundary carrier, a boundary lift and the exact identity

\[
E(x)=\operatorname{extChartAt}_{L,p}(z(x))-
       \operatorname{extChartAt}_{L,p}(p),\qquad
\operatorname{embedding}(z(x))=\operatorname{map}(x,1).
\]

The lift lies in the source of that original chart. The record contains `HasFDerivAt` for this actual evaluation function and kernel surjectivity for its derivative. Its public `derivative_eq_fderiv` and `kernel_fderiv_onto` readouts identify the stored derivative with the genuine Fréchet derivative.

The public `GraphDiscNativeMarkedSection.intrinsicEvaluation_zeroChart` theorem identifies this intrinsic lift with the actual `DiscModuli.eval` on the retained nonlinear zero chart. It uses that chart's physical representative and fixed mark one. Thus the literal chart-coordinate evaluation, the quotient evaluation, and the selected section agree on their common local domain.

Differentiability at the chart centre and rank come from the retained analytic formulas and derivative proofs. They are not deduced solely from the quotient chart's topological homeomorphism, and the commutation theorem does not assert a new global smooth structure on the quotient.

## Constant factors

The strengthened constant construction retains the actual smooth adapted chart, the actual linear coordinate equivalence, the brane-flattening and horizontal-plane identities, and the map and frame formulas of one selected marked section. This repairs the information loss that prevented the earlier generic constant section record from supporting a literal intrinsic evaluation differential.

The general intrinsic lift theorem starts with the original smooth embedding and a finite-dimensional physical boundary readout. The readout is onto on the actual constant CR kernel. Differentiating the embedding/chart identity then produces the derivative in the original brane's `extChartAt` coordinates. The concrete constructors supply the smooth embedding, totally real plane and kernel facts internally for constant trines and antidiagonals.

The equator and paired-equator constructions retain their canonical physical sections. The pair uses the actual `Circle × Circle` carrier and product intrinsic chart. Every constant used by the whole-graph constructors therefore carries evaluation on the same section used by its marked quotient chart.

Key sources: [retained coordinates](../../JainFirst/Floer/GraphConstantDiscIntrinsicCoordinates.lean), [construction](../../JainFirst/Floer/GraphConstantDiscIntrinsicConstruction.lean), [intrinsic derivative](../../JainFirst/Floer/GraphConstantDiscIntrinsicEvaluation.lean), [round factors](../../JainFirst/Floer/GraphConstantDiscIntrinsicRound.lean), and [equator pairs](../../JainFirst/Floer/GraphConstantDiscIntrinsicEquatorPair.lean).

## Active factors, products and original graph carriers

The active trine construction keeps the original off-shell chart and its actual native lifted evaluation. It attaches that evaluation before the same section is packaged with its original marked quotient chart.

For hemispheres, the literal real boundary readout contains the Cayley factor `1/2`. A prescribed scalar tangent value is realized by choosing a preimage at twice that value in the actual normalized scalar CR kernel. The outer hemisphere uses the actual reciprocal target rotation: the boundary circle is inverted and the real Cayley coordinate changes sign. Both hemisphere branches are therefore proved using the same physical maps, normalization and native residual already retained by the graph section.

Pair assembly preserves the physical dart order. In the right-active case the constant factor stays first; the source equivalence and target `Lp` equivalence are exactly those used by the retained pair operator. Open restrictions preserve the map, frame, residual, derivative and normalization while restricting the original marked quotient chart along the same domain.

Finite products combine actual factor derivatives and their kernel preimages. Vertex assembly then uses the literal original incidence regrouping and the original vertex-brane model and embedding.

The mixed-stage construction has the actual carrier

\[
\operatorname{NativeStageCarrier}(s)
=\bigl(s\to S^2\bigr)\times
  \bigl(\operatorname{StageEquatorDart}(s)\to S^1\bigr).
\]

Its sphere coordinates are the antidiagonal factors and its circle coordinates are the unreplaced darts. Auxiliary zero-filled arrays serve only to assemble coordinate functions and their derivatives. Surjectivity is proved directly onto the original stage model by choosing simultaneous factor kernel preimages. No surjectivity onto a larger auxiliary target is assumed.

The final coverage theorems retain the original full integral classes and original conformal quotient points. Every active trine, both hemispheres, both active dart positions and all inactive constant factor types are covered. The fully replaced stage is handled by the established emptiness of its original Maslov-two fibre.

Key sources: [hemisphere evaluation](../../JainFirst/Floer/GraphActiveHemisphereIntrinsicEvaluation.lean), [active pairs](../../JainFirst/Floer/GraphStageDiscIntrinsicEvaluationProduct.lean), [vertex assembly](../../JainFirst/Floer/GraphVertexDiscIntrinsicEvaluationAssembly.lean), [stage factor evaluation](../../JainFirst/Floer/GraphStageDiscIntrinsicEvaluationAssemblyFactors.lean), and [stage assembly](../../JainFirst/Floer/GraphStageDiscIntrinsicEvaluationAssembly.lean).

## Supporting physical endpoint progress

[`GraphDiscPhysicalGeometry`](../../JainFirst/Floer/GraphDiscPhysicalGeometry.lean) identifies the three physical clauses still needed beyond the retained section and evaluation data:

1. The frame plane recognizes the original `BraneData.TangentAt` predicate at every represented boundary state.
2. The physical map's derivative along a represented state line is given by the inverse of the same frame applied to the original raw-jet value.
3. One positive constant gives uniform two-sided frame bounds in the original tangent norm throughout the retained neighbourhood and closed disc.

For retained constant coordinates, the new helpers prove all three after an open restriction. Boundary tangency uses the actual smooth brane embedding. State variation differentiates the exact inverse adapted-chart formula and uses the original continuous raw-jet readout. Uniform bounds use a compact finite-dimensional chart image and the original smooth ambient inclusion's tangent-norm identity. No compactness of the infinite-dimensional completed source is asserted.

The norm-preserving ambient inclusion and smooth embedding remain explicit hypotheses of the general physical helper. The whole-graph evaluated-section constructors do not yet assemble this certificate on all their selected factors. A later endpoint construction must retain each constant coordinate certificate, or attach its physical certificate before discarding that factor metadata. The restriction helper already supplies a common ambient open neighbourhood for the local sliced evaluation and the same physical section.

These helpers support the existing Open endpoint action; they do not create new blueprint actions or close the complete endpoint prematurely.

## Correspondence with the manuscript

The reviewed R45 §5 lemma asserts regularity and boundary evaluation submersion for products of triangle Lagrangians, equators and antidiagonals, describes the constant-disc kernel, and transports these conclusions to Hamiltonian images using the transported complex structure.

The new construction matches the local intrinsic evaluation-rank clause on those actual graph-product objects. It supplies explicit completed-source derivatives, kernel preimages and original-carrier assembly. This is an explicit local analytic route to the paper's geometric conclusion, rather than a line-by-line formalization of its cited homogeneous regularity argument.

Independent review found no mismatch in this scoped argument requiring a manuscript correction. The manuscript is unchanged. The full `DiscEndpointChart` assembly and the actual remaining Hamiltonian transports are still separate obligations; this packet alone does not establish a globally declared smooth submersion structure on the entire `DiscModuli` space.

## Verification and integration

All **31 additive Lean sources** passed strict local checking with `-DwarningAsError=true`. Receipts bind each source, dependency configuration, direct imported source and artifact, compiler output and log to exact SHA-256 hashes. The exhaustive audit covers **30 implementation origins**, **626 declarations**, **370 private declarations**, and **66 explicitly required public heads**. Every recursive axiom belongs to the standard set `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or project axiom is admitted.

Independent source and scope reviews cover every additive source at its final bytes. The actual inherited project import frontier contains **1133 sources**, all replayed unchanged. Those ancestor checks are distinguished from the 31 strict new-source checks. The exact pinned dependency cache was restored where needed; this is not claimed as a fresh whole-project or external-dependency source rebuild.

The integration baseline is [`4f3e55b5f2bc`](https://github.com/gexahedron/unit-vector-flows-lean/commit/4f3e55b5f2bccaefb69aeabbebee05494e2d9435).

The exact source receipts, logs, exhaustive actual-origin axiom inventory, dependency frontier and independent reviews are linked by the [machine-readable evidence](graph-disc-evaluation.json). The [blueprint postflight](graph-disc-evaluation.blueprint-postflight.json) checks the actual frozen rebuild and exact one-status transition.

All pre-existing Lean sources, dependency pins, the manuscript, frozen graph/layout inputs and other contributors' coordination rows are preserved relative to the integrated main revision. No action or arrow is added or removed by this contribution. The actual graph has 558 actions and 1189 arrows. These counts describe the action catalogue and are not a measure of what percentage of the conjecture has been proved. The parallel selected-stage nonlinear remainder and fixed-boundary retained-section contributions are retained in the integration baseline.

The next direct obligation is to assemble the three physical clauses over these same selected constant and active factors and carry them through the literal vertex/stage regrouping derivatives. The remaining actual Hamiltonian-image endpoints then use the prescribed transported boundary data. Native recovery, gluing, collars and the final finite-count witness retain their separate requirements and parallel work lanes.
