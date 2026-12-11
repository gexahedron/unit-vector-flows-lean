# Composition collars without fixed-parameter invertibility

Review base: 74df9e63a064544001f77276fa7ed9d31d4d10c4.

The Open action continuation-homotopies--composition-recovered-index asks for invertibility of the fixed-tau state derivative at every recovered composition strip. Its sole consumer, composition-coverage, needs membership in the index-zero parametric moduli space and an open collar curve. Those conclusions have a weaker route through already required inputs.

## Actual index zero from the original class identity

Retain the same raw recoveries g_(b,tau), original full chords, weight delta, section and chosen c*. The retained capped-weights--continuation-parameter-class-addition states genuine original labelled class equality for these raw maps, before collars:

    [g_(b,tau)] = [u1] + [u2]

for sufficiently large original tau. This is stronger than equality after evaluating the coefficient character. The still Open parameter-chain-index-identity applies to the actual original retained operators on this exact matched chain. Both component indices are zero, so

    ind(g_(b,tau)) - 0 - 0 = mu([g_(b,tau)] - [u1] - [u2]) = 0.

No analytic index-convergence theorem, change of completion or substitute operator is used. Retain the same correction family and restrict only its parameter tail. Add these two already active inputs directly to composition-coverage; add no producer.

## Open embedding from real coordinates along the full native curve

The curve is tau |-> (tau,g_(b,tau)) in the FULL original parameterized native solution carrier. Original native continuity remains Open and supplies continuity. Literal projection to tau proves injectivity. At each point of this curve, the original jointly open native charts, the selected surjectivity of the SAME state-plus-neck derivative, and its index = state-index + 1 give a real coordinate. These are exactly the jointly open chart and regularity inputs already required by the original homotopy construction.

Apply the accepted JainFirst.Analysis.NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates. Its hypotheses require real charts only at points of this curve's image, not at every point of the ambient solution carrier. It yields an open embedding into the full native carrier.

Codrestrict to the original index-zero subtype using the membership just proved and IsOpenMap.subtype_mk. The accepted ContinuationLocalFullness/Curve.lean theorem indexOneRay_isOpenEmbedding uses precisely this generic codrestriction. No global openness or local-constancy theorem for the index-zero predicate is asserted.

This avoids the unjustified inference that a real chart on the full carrier automatically restricts to a chart on every index stratum. For the unrelated fixed-K compactification, local real charts on the entire index-one fibre would still need that separate original-native adapter. That compactification action stays Open.

## Preserve the remaining coverage work

Actual composition coverage, original topology, all approaching-sequence closeness, original source coordinates, reverse equation readback, value uniqueness, and every producer of the charts, residuals and corrections remain required. The retired derivative-invertibility statement is archived as a stronger unused assertion; it is not declared proved. Replace its old prerequisite by all original prerequisites recursively, then add the two class/index inputs above.

The source reviewer and independent original-contract reviewer checked the exact full-carrier theorem and the codrestriction proof at the pinned base. Neither claims a new specialized Lean wrapper or completed native chart realization. Exactly one unnecessarily strong Open obligation leaves the active proof, with no new obligation and no promotion.
