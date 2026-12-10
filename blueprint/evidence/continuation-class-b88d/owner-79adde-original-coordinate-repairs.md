# Owner compiler repair: two original-coordinate readbacks

Exact executed source: 79adde2fe4bbdadd24f9740727ba53059d3b297a; tree a167f1644d3eb252c5a082817d39a6b29545ecd6.
Hosted run 48652570764, job 149531620063, attempt 1; terminal failure.
Complete primary diagnostic packet: 6c379aa9c575a5ef24aa4ca25af4d9b2fe6ff395.
Complete raw SHA256: f9bb8f0833481edc249eeb0c64f560bd37eaa0d065ab74ffc27337534c323bbc.
The packet has exactly two primary type mismatches, their two guard cascades, and zero warning lines. No fresh acceptance is claimed.

## Exact source changes

1. OriginalMixedNarrowProbeLimit.lean:
   old 22df5d1f84b1e21176750829f7e166f7a5e90327;
   new 1f6c65fbc38985d3ce2d65345da34bba51e1f10d.
   Insert one explicit change before the existing hε₀ simpa:
   `change Tendsto (fun n ↦ |P.scale inner (ξ n)|) atTop (𝓝 0)`.
   Px is literally P.refineOriginal ξ hξ; its scale is the same original scale at ξ n. This exposes the expected original-coordinate readback already present in the compiler's inferred source type. The existing anchor limit, selector and proof are unchanged.

2. OriginalDiscParentInteriorJunction.lean:
   old 6a39a509fdd9445778a8a329c7a1c2fa72ab16da;
   new 185a477446128fda15b8e2d36f1b2858ebb34f53.
   After the existing hWLast' rewrite, explicitly change the RadialBelow/composition goal to Tendsto of the same literal ratio with denominator (zParent.im/4)*|P.scale outer (orig (τ n))|. Keep the existing hh from hRatios.2.2.div_const and the same div_div/mul_comm normalization. Remove Function.comp_apply from this final simp list because the explicit goal has already exposed composition. No new radius, clock, inequality or convergence premise is added.

## Preservation checks

- firstExactSingleInsertion: true
- secondExactBlock: true
- allPublicStatementsUnchanged: true
- allGuardBytesUnchanged: true

These are definitional elaboration repairs for the two exact observed diagnostics. The source remains uncompiled after these edits. Root owns independent review and promotion.
