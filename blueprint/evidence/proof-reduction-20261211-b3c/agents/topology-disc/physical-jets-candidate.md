# TD2: physical disc jets from same-C value convergence in a fixed graph target

**UNDER REVIEW.** Baseline 5540b7a7cd6707adc3952da36af914702e7d9579. This supplements TD1; it supersedes the earlier report's negative search conclusion for physical jets after finding the stronger accepted ContinuationJets C0-gradient primitives. No source was changed or compiled.

Candidate: retire collar-coverage--disc-physical-jets, forwarding its four original prerequisites to its sole original consumer collar-coverage--disc-coverage (and onward to target if TD1 is adopted):

- face-pregluing--disc-centre-residual
- face-pregluing--disc-equation-continuity
- face-pregluing--disc-slice-inverse
- nonlinear-estimates

Proposed count: one fewer Open, zero replacement mathematical actions. This proposal is an explicit application of the existing normalized plane/half-plane contradiction theorems plus their existing all-jet readback theorem on the actual original graph. It does NOT assert that the fixed-tail semilinear theorem applies to a disc, nor does it assume the needed gradient bound or disc jets. A fresh full native Lean wrapper is not claimed. A referee should specifically decide whether the complete localized applications below leave a substantive mathematical adapter; if so, charge that adapter and give TD2 zero net credit.

## Same selected maps and their C0 limits

Fix one original local-S face, its original node, marked disc, physical epsilon and ONE retained C. The already reviewed same-source correction construction gives ||C_epsilon|| <= 2 M ||F_epsilon(0)||. The original finite fixed-node centre-residual bound gives ||C_epsilon||->0 as epsilon->0. Every constant and norm is the original measured one.

RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound (MeasuredValueControl.lean:62) gives ||physicalValue C_epsilon|| <= B ||C_epsilon||->0. The actual uniform physical-fibre difference bound (CompletedTrineFaceWAmbientBiLipschitzLiteral.lean:52), or its projection from the original UniformFrames packet, gives

  sup_z dist(g_epsilon(z),preglue_epsilon(z)) <= L B ||C_epsilon|| -> 0

on the complete closed strip. Eventual containment in its fixed fibre ball follows from the same value bound, so this application uses no derivative of C and no scale-uniform native/conformal source-norm equivalence. The native map g_epsilon is exactly the same regional-zero recovery: the accepted same-regional-zero regularity and finite-energy results make it a smooth actual original S-strip on the complete closed strip, with both original boundary labels. Nothing here chooses a new solution.

The explicit original preglue has the required two C0 limits:

1. On a compact closed-strip set away from the node, the ALREADY PROVED NativeDiscFacePreglueConvergence.fibrePreglue_tendstoUniformlyOn (line158) gives uniform convergence of this same preglue to the original stationary full-chord strip for any positive scale net tending to zero. Its exact hypothesis is a positive lower bound on ||sideCoordinate|| over the region; compactness away from the unique node supplies that lower bound. Its physicalMap_tendstoUniformlyOn precursor is line124, and discCoordinate_norm_sub_one_le is line42 with explicit bound2*epsilon/r. Outside the insertion region the same preglue is exactly the chord strip.
2. On any compact K in the closed upper half-plane, epsilon*sup_K||z||<=1/8 eventually. trineFibrePreglue_rescaled_core (NativeDiscFacePreglueTrineFibre.lean:145) gives EXACTLY the same marked Cayley disc after the original inverse flow, at rescaledPoint(side,node,epsilon,z). The physical time coordinate tends uniformly to sideTime. The original smooth flow and compact marked-disc image therefore remove that flow by uniform continuity and give the same physical representative d(mark*standardCayley z). Upper-side rescaling is the original node-epsilon*Re(z), 1-epsilon*Im(z), not a newly changed sign.

The global displacement bound passes to either reading, so the SAME actual g_epsilon has these same local uniform value limits. This proves values only; every jet below is obtained from the actual equation.

## Put the rescaling into the source, keeping one fixed equation

Let S be the ORIGINAL selected strip datum. Put

  J_S := continuationPhysicalGraphACS hf (ContinuationData.ofStripData S)

on M_G = R2 x M. Its source-projection is standard complex (physicalGraph_horizontal) and its vertical part is tamed by the original form (physicalGraph_vertical_tame), in FixedPhysicalGraphEnergy.lean:31,39. The graph of any original S-strip solves this fixed J_S equation. This is the literal graph algebra in EndpointEquation.lean:53-95 (set its exact autonomous datum equal to S), or directly the same physicalGraphEndomorphism_apply identity plus the native S residual equation. There is no varying equation or target representative hidden in this step.

For disc reading and a fixed H>0 define, after a finite original prefix so epsilon_m H<1,

  A_m(z) = node + epsilon_m H z             (lower side),
  A_m(z) = node + i - epsilon_m H z         (upper side),
  W_m(z) = (A_m(z), g_epsilon_m(A_m(z))).

Regard W_m as a map on the entire unit closed strip. A_m maps that strip into the original closed physical strip and is complex affine with nonzero real derivative (positive or negative). Thus W_m is globally smooth on this auxiliary closed strip and solves the SAME fixed J_S equation in its interior. Both statements follow by composition with A_m and the original actual S-strip equation; no parameter derivative or rescaled coefficient convergence is a premise.

The C0 limit is

  W_0(z) = (node + i*side, d(mark*standardCayley(H z))).

It is locally uniform on the entire auxiliary strip, by the already established original physical C0 reading. The bottom auxiliary boundary maps to the actual ORIGINAL side graph label

  Lambda_side = horizontalLine(sideTime) x L_side.

The top auxiliary boundary is artificial and is NOT asserted Lagrangian. We will not use it.

For any given compact original half-plane K choose H>2*(1+max Im(K)); then K/H has imaginary part <1/2. Choose a bounded open auxiliary window V containing K/H with closure contained in {Im<3/4}. Every point of the top auxiliary boundary is outside V. All applications below retain that exclusion.

## Existing local geometry on the actual compact graph image

CompactValues.lean:54, exists_compact_target_of_locallyUniformlyOn, confines the entire sequence and its limit on the compact closure of the chosen source window to ONE compact subset K_G of the ORIGINAL graph target. It does not impose global compactness or completeness of the graph target.

CompactGraphTame.lean:55, exists_tame_open_neighborhood_of_confined_graph, supplies C_b>0 and a fixed open U containing K_G on which J_S is tamed by

  Omega_G = C_b ds wedge dt + omega_M.

This form is nondegenerate. GraphProductLabels.lean:23, graphProductLabel_isLagrangian, makes the ACTUAL Lambda_side a Lagrangian embedding for that exact form. graphProductLabel_closed gives closed image, because the original brane is the compact embedded original trine brane. OpenGraphLabels.lean:43 and :65 restrict this exact label to U as a Lagrangian embedding with closed relative range. No alternative boundary or all-target global tame form is assumed.

Use the original product isometric immersion id_R2 x trineSpatialInclusion into a finite-dimensional ambient space. These are exactly the geometric hypotheses of C0GradientNormalized and C0SmoothOpen. The projection P=Prod.snd is the original physical readout, not a separately selected representative.

## Derive the missing gradient bound; do not assume it

Fix a compact Q in closedStrip intersect V. Suppose the actual embedded derivatives of W_m were not uniformly bounded on Q. NativeStripC0GradientCompact.nativeC0_compact_uniform_bound_of_no_diverging_diagonal supplies the usual bad subsequence and source diagonal z_j->z_0 in Q with derivatives tending to infinity. Each fixed-map derivative is continuous on Q, so finite prefixes cause no problem.

Apply the ALREADY EXISTING exists_normalized_strip_scales to these literal embedded derivatives. It gives centers c_j->z_0, positive normalized scales eta_j->0, radii R_j->infinity with eta_j R_j->0, normalized center derivative1, and bound2 on the shrinking source balls. These are the exact inputs of C0GradientNormalized's two accepted contradictions.

The existing exists_strip_rescaling_trichotomy has three cases, as displayed in C0Gradient.lean:47-91. Because z_0 lies in Q and V has Im<3/4, the upper-distance case is IMPOSSIBLE: 1-Im(c_j) has a positive limit while eta_j->0, so (1-Im(c_j))/eta_j->infinity and cannot tend to a finite b. Equivalently, the existing im_eq_one_of_finite_upper_distance used in C0GradientNormalized forces Im(z_0)=1 in that branch, immediately contradicting Im(z_0)<3/4. Thus the proof needs only these two exact existing theorem applications:

- both boundary distances tend to infinity: C0GradientNormalized.lean:46, not_normalized_plane_of_locallyUniformly, applied to this fixed J_S graph, local original compact image and local C0 limit;
- lower distance tends to a finite nonnegative b: C0GradientNormalized.lean:101, not_normalized_halfPlane_of_locallyUniformly, applied to the SAME graph restricted to U, original Lambda_side restricted to U, and upper:=false because the auxiliary source boundary is always its LOWER edge. This is independent of the original physical side: the original upper side is already encoded in Lambda_side and the minus sign of A_m. Its only boundary premise is the actual lower graph trace. It has NO second-boundary premise.

For the open-target restriction use exactly the pointwise lift/readback argument already displayed in C0GradientOpen.lean:96-224: the lift equals the original map on a relative neighborhood of every point in the shrinking normalized windows because K_G subset U. Hence its ambient derivative is literally the same derivative, including the normalization and bound2. No new estimate is asserted by this lift.

Each contradiction says that a normalized nonconstant plane/half-plane limit forced by derivative blow-up must equal the constant value W_0(z_0), by the ORIGINAL locally uniform convergence on shrinking windows. Consequently the bad diagonal cannot exist. The accepted compact-source diagonal lemma therefore gives the required gradient bound on every compact Q subset closedStrip intersect V. This is a finite application of already proved normalization, trichotomy and exclusion heads; the artificial upper trace is never introduced as a hypothesis.

## All orders on the same closed-half-plane reading

Apply C0SmoothOpen.lean:73, open_graph_window_smooth_readback_eventually, to this fixed J_S, Omega_G, U, P=Prod.snd, the actual W_m and W_0, and the same bounded open V. Its lower boundary label is Lambda_side; choose the same legitimate label as its unused second label. The upper trace premise is vacuous because V intersect {Im=1} is empty. The local equations are the exact original fixed graph equation. Compact confinement and C0 are already proved, and the first-gradient premise is the CONCLUSION of the preceding paragraph.

The theorem concludes all original physical within-chart jets of P(W_m) on compact closed-strip windows in V, on the FULL sequence. On V, complexStrip and the closed upper half-plane agree locally, because Im<3/4. Thus their within derivatives are equal by germ restriction. Undo the FIXED auxiliary scale H by the ordinary iterated chain rule for a fixed complex affine isomorphism (or the existing moving-composition theorem used in DiscVertexMapClauses/Core.lean:97; the fixed map is its constant family). This gives all spatial chart derivatives of

  z -> g_epsilon_m(rescaledPoint(side,node,epsilon_m,z))

on the ORIGINAL compact K of the closed upper half-plane, with the ORIGINAL physical epsilon_m and the SAME marked disc d(mark*standardCayley z). H is only an auxiliary source-chart width and disappears from the conclusion. No subsequence, changed epsilon, replacement disc, or gradient premise survives.

## Root component away from the original node

The same local argument applies to the original graph G_m(z)=(z,g_epsilon_m(z)), with the C0 limit (z,stationary_chord(z)) on the relative open closed-strip complement of the node. To check a potential bad diagonal at a point z_0 away from the node, use a small FIXED complex-affine source chart:

- at the physical lower boundary, z=a+r*w with r>0 so the image of the unit source window avoids the original node;
- at the physical upper boundary, z=a+i-r*w, again holomorphic, with auxiliary lower boundary mapping to the original upper side;
- in the physical interior, z=z_0+r*(w-i/2), with r small enough that the whole unit source window stays in the original interior and avoids the node.

These reparametrized graph maps are smooth on the entire auxiliary strip, and solve the same fixed J_S equation. For either boundary chart only the real auxiliary lower boundary is used, and the artificial top branch is excluded exactly as above by choosing the smaller V. In the interior chart all normalized limits are planes because the limit source point has positive distance from both auxiliary boundaries; labels are unused. CompactValues, CompactGraphTame, the same accepted no-blowup primitives and C0SmoothOpen provide all jets on each local patch. Undo the fixed affine source chart. For any requested compact node-free set, finitely many of these patches cover it and the finite union of the local eventual uniform bounds gives the desired uniform convergence of every fixed derivative order. This includes boundary portions away from the node.

Again, all limiting maps and full chord data are exactly the originals; only temporary source charts are used to apply the existing local theorem.

## Witness and obligation accounting

The construction proves the ENTIRE original disc-physical-jets statement: root stationary-strip and rescaled marked-disc C-infinity convergence on all compact smooth loci including closed-half-plane boundary, same C, same epsilon, original signs, original node and mark. It proves spatial derivatives only, as demanded; no parameter derivative or injectivity is claimed. The independent full signed class-addition input remains separate and unchanged wherever raw FullConverges is consumed.

No new source-normalization, geometric inverse, compactness extraction, target geometry, physical equation or boundary theorem is a premise. The original equation and smoothness are the already accepted same-regional-zero conclusions; C0 smallness is the explicit same-C value/displacement application; the missing gradient is derived by the two existing normalized contradictions; the full all-jet result is the existing local readback theorem. Auxiliary tame neighborhoods and fixed source charts are exactly the local choices already allowed by these accepted theorem statements and do not alter any selected original witness.

If adopted alone, expected count is 659 nodes, 608 Formalized and 51 Open. TD1+TD2 would give 658 nodes,608 Formalized,50 Open, with inverse, normalization and proper ray still Open. Forward all four original needs, and preserve the complete original evidence and signed-class premise at the surviving consumers. Do not count the existing source-only #270 proper-ray implementation as a new reduction.

## Referee checklist

1. Verify the original corrected map has only C0 displacement asserted before the graph argument, and that actual PDE/smoothness comes from the same regional zero.
2. Verify A_m is holomorphic affine for BOTH physical side signs and maps the entire auxiliary strip into the original strip after one finite prefix.
3. Verify the C0 limit comes from the ORIGINAL physical scale and marked representative by the exact preglue rescaled-core formula and inverse flow.
4. Check upper-distance exclusion rather than an invented top-boundary trace.
5. Check every gradient-bound premise in C0SmoothOpen is discharged by the existing plane/one-sided half-plane contradictions, with compact source and the actual local tame graph geometry.
6. Check fixed auxiliary H and source charts disappear by exact composition/germ identities; no original epsilon or disc is reselected.
7. Charge an adapter if any item still requires an unproved substantive theorem. This document proposes zero new actions only because it supplies the complete existing-theorem application proof, not because a similar theorem ought to exist.

## Existing analytic-core evidence identity

The accepted generic library is documented in docs/validation/continuation-physical-jets-115850/README.md and analytic-core-review.md. The checkpoint accepted eleven implementation roots and its exhaustive actual-origin audit, while explicitly leaving the final all-nine-paper application Open. Current source SHA256 values of ALL twelve entries, including Audit, exactly match committed-source-binding.json at source5f252a80e043151e65c44afa1cc88d4a0f67c203. The independent all-entry comparison is physical-jets-core-binding-check.json. TD2 applies this accepted generic core, and does not infer a disc theorem from the later all-nine continuation application.
