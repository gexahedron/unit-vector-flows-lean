# Independent compiler-delta review: boundary chart readback

Source: OriginalNativeBoundaryNeckWholeMark.lean.
Before: 20dfc015381d3d17255c47e4aae25e90843201f2.
After: 8c8a770cc6dac5a75e461c2478db6cebb093e7c0.

The complete blobs were fetched and compared. The only source addition
is the line
change ψ.symm (ψ (u z)) ∈ Vmark at hh
immediately before the unchanged inverse-chart rewrite.

At this point hCoord hz places ψ(u z) in Kc. The hypothesis hKcV is
MapsTo ψ.symm Kc Vmark, so hh already has precisely the displayed
membership after unfolding MapsTo. The new change exposes this
definitional expression; hSource hz is still the actual chart-source
membership needed by ψ.left_inv. The ensuing equality recovers u z
inside the original requested neighborhood.

No hypothesis, analytic estimate, compact confinement, anchor,
quantifier, source map or conclusion changes. Every public declaration
type, all imports/options, the remaining proof bodies and all guards
are byte-identical. This is a faithful representation repair for the
reported live92ddb line98 diagnostic.

Independent source review passes. This binds the exact delta and live
diagnosis only; repaired strict compilation and full terminal raw
evidence remain to be supplied by the normal build workflow.
